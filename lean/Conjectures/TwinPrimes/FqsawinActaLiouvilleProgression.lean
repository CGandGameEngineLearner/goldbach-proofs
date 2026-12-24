import Conjectures.Goldbach.DswStepGammaProgression.Finish
-- SPDX-License-Identifier: Apache-2.0

/-!
We obtain a Liouville bound with C = 12 √q and k = 2.
The zero-mark case of the Goldbach gamma estimate treats square divisors
of root degree at most (N-m)/2. For the tail we slice by one auxiliary
modulus and prove an elementary interpolation bound for a family H²J
with prescribed values at deg H + deg J distinct points.
-/

/-!
Fix a squarefree level with h+d distinct roots. We count distinct monic H
of degree h that can occur in H²J, for monic J of degree d, when the values
of H²J at these roots are prescribed. All interpolation takes place in
one field, which may be an algebraic closure.

Let weights annihilate every product of at most h+2d evaluations of H.
We prove that they annihilate all evaluation products. In passing to one
higher length we place factors at the specified roots, at most two at
each root. Once d+1 roots occur twice, use the prescribed values to
interpolate the weighted sum of the J and read off its leading coefficient.
-/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace LiouvilleProgression

structure Slice (ι K : Type*) [Field K] where
  h : ℕ
  d : ℕ
  roots : Finset K
  size : roots.card = h + d
  H : ι → K[X]
  J : ι → K[X]
  first : ∀ i, (H i).Monic ∧ (H i).natDegree = h
  last : ∀ i, (J i).Monic ∧ (J i).natDegree = d
  fixed : ∀ x ∈ roots, ∃ z, ∀ i, (H i).eval x ^ 2 * (J i).eval x = z
  inj : Function.Injective H

namespace Slice
variable {ι K : Type*} [Field K] [Fintype ι]

lemma interpolate_zero {P : ι → K[X]} {n : ℕ} {S : Finset K}
    (hp : ∀ i, (P i).Monic ∧ (P i).natDegree = n) (w : ι → K)
    (hs : n < S.card ∨ n ≤ S.card ∧ ∑ i, w i = 0)
    (hz : ∀ x ∈ S, ∑ i, w i * (P i).eval x = 0) :
    (∑ i, w i = 0) ∧ ∀ x, ∑ i, w i * (P i).eval x = 0 := by
  let L := ∑ i, C (w i) * P i
  have hc : L.coeff n = ∑ i, w i := by
    unfold L
    rw [finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, ← (hp i).2, (hp i).1.coeff_natDegree, mul_one]
  have he (x : K) : L.eval x = ∑ i, w i * (P i).eval x := by
    simp only [L, eval_finsetSum, eval_mul, eval_C]
  have hL : L = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero S ?_ fun x hx => (he x).trans (hz x hx)
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    by_cases h : m = n
    · subst m
      exact hc.trans ((hs.resolve_left (not_lt.mpr hm)).2)
    have hl : n < m := by omega
    unfold L
    rw [finsetSum_coeff]
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hp i).2.trans_lt hl), mul_zero]
  rw [← hc,hL,coeff_zero]
  exact ⟨rfl, fun x => (he x).symm.trans (by rw [hL,eval_zero])⟩

variable (R : Slice ι K)

def values (l : Multiset K) (i : ι) : K := (l.map fun x => (R.H i).eval x).prod

omit [Fintype ι] in
lemma values_cons (x : K) (l : Multiset K) (i : ι) :
    R.values (x ::ₘ l) i = (R.H i).eval x * R.values l i := by
  simp [values]

omit [Fintype ι] in
lemma values_add (l l' : Multiset K) (i : ι) :
    R.values (l+l') i = R.values l i * R.values l' i := by
  simp [values]

def vanish (w : ι → K) (L : ℕ) : Prop :=
  ∀ l : Multiset K, l.card ≤ L → ∑ i, w i * R.values l i = 0

variable {R} {w : ι → K} {L : ℕ} {T U : Finset K}

lemma paired (hm : R.vanish w L) (ht : T ⊆ R.roots) (hu : U ⊆ T)
    (hd : R.d < U.card) (l : Multiset K) (hl : T.card+U.card+l.card = L+1) :
    ∑ i, w i * R.values (T.val + U.val + l) i = 0 := by
  refine (interpolate_zero R.last (fun i => w i * R.values (T.val+U.val+l) i)
    (.inl hd) ?_).1
  intro x hx
  obtain ⟨z,hz⟩ := R.fixed x (ht (hu hx))
  let b := (T.erase x).val + (U.erase x).val + l
  have hb : b.card ≤ L := by
    simp only [b,Multiset.card_add,← card_def,card_erase_of_mem (hu hx),card_erase_of_mem hx]
    omega
  have e : T.val+U.val+l = x ::ₘ x ::ₘ b := by
    unfold b
    have e₁ : x ::ₘ (T.erase x).val = T.val := by
      rw [← insert_val_of_notMem (notMem_erase _ _),insert_erase (hu hx)]
    have e₂ : x ::ₘ (U.erase x).val = U.val := by
      rw [← insert_val_of_notMem (notMem_erase _ _),insert_erase hx]
    rw [← e₁,← e₂,Multiset.cons_add,Multiset.add_cons,Multiset.cons_add,Multiset.cons_add]
  calc
    _ = (∑ i, w i * R.values b i) * z := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [e,values_cons,values_cons,← hz i]
      ring
    _ = 0 := by rw [hm b hb,zero_mul]

lemma place (hm : R.vanish w L) (hL : R.h+2*R.d ≤ L)
    (l : Multiset K) (ht : T ⊆ R.roots) (hu : U ⊆ T)
    (hl : T.card+U.card+l.card = L+1) :
    ∑ i, w i * R.values (T.val + U.val + l) i = 0 := by
  induction l using Multiset.induction_on generalizing T U with
  | empty =>
    have hs := card_le_card ht
    rw [R.size] at hs
    rw [Multiset.card_zero] at hl
    exact paired hm ht hu (by omega) _ hl
  | @cons x l ih =>
    by_cases hd : R.d < U.card
    · exact paired hm ht hu hd _ hl
    have hl' := hl
    rw [Multiset.card_cons] at hl'
    let b := T.val + U.val + l
    have hb : b.card ≤ L := by
      simp only [b,Multiset.card_add,← card_def]
      omega
    have hr : R.h ≤ (R.roots \ U).card := by
      rw [card_sdiff_of_subset (hu.trans ht), R.size]
      omega
    have hsub (y : K) (hy : y ∈ R.roots \ U) :
        ∑ i, w i * R.values b i * (R.H i).eval y = 0 := by
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      have hv : ∀ i, w i * R.values b i * (R.H i).eval y =
          w i * R.values (y ::ₘ b) i := by
        intro i
        rw [values_cons,mul_comm ((R.H i).eval y),mul_assoc]
      simp_rw [hv]
      by_cases h : y ∈ T
      · have he : T.val + (insert y U).val + l = y ::ₘ b := by
          rw [insert_val_of_notMem hn,Multiset.add_cons,Multiset.cons_add]
        rw [← he]
        refine ih ht (insert_subset h hu) ?_
        rw [card_insert_of_notMem hn]
        omega
      have he : (insert y T).val + U.val + l = y ::ₘ b := by
        rw [insert_val_of_notMem h,Multiset.cons_add,Multiset.cons_add]
      rw [← he]
      refine ih (insert_subset hy ht) (hu.trans (subset_insert _ _)) ?_
      rw [card_insert_of_notMem h]
      omega
    have hh := (interpolate_zero R.first (fun i => w i * R.values b i)
      (.inr ⟨hr,hm b hb⟩) hsub).2 x
    rw [Multiset.add_cons]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
    rw [values_cons,mul_comm ((R.H i).eval x),← mul_assoc]

lemma every_length (h : R.vanish w (R.h+2*R.d)) (l : Multiset K) :
    ∑ i, w i * R.values l i = 0 := by
  have hb (k : ℕ) : R.vanish w (R.h+2*R.d+k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro l hl
      by_cases hs : l.card ≤ R.h+2*R.d+k
      · exact ih l hs
      have hh := place (T := ∅) (U := ∅) ih (by omega) l (empty_subset _) (empty_subset _)
        (by simp only [card_empty]; omega)
      simpa only [empty_val,zero_add] using hh
  exact hb l.card l (by omega)

end Slice
end LiouvilleProgression
end

/-! A symmetric power supplies the initial moments. Once we have all moments,
subtracting a value at an unwanted index eliminates that index. -/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace LiouvilleProgression.Slice
variable {ι K : Type*} [Field K] [Fintype ι] (R : Slice ι K)

def packet (b : Multiset (Fin (R.h+1))) (i : ι) : K :=
  (b.map fun j => (R.H i).coeff j.val).prod

def row (i : ι) (s : Sym (Fin (R.h+1)) (R.h+2*R.d)) : K :=
  R.packet s.val i

variable {R} {w : ι → K}

lemma padded (hw : ∑ i, w i • R.row i = 0) (b : Multiset (Fin (R.h+1)))
    (hb : b.card ≤ R.h+2*R.d) : ∑ i, w i * R.packet b i = 0 := by
  let a := Fin.last R.h
  let t := R.h+2*R.d-b.card
  let s : Sym (Fin (R.h+1)) (R.h+2*R.d) :=
    Sym.mk (b + Multiset.replicate t a)
      (by rw [Multiset.card_add,Multiset.card_replicate]; unfold t; omega)
  have hv (i : ι) : R.row i s = R.packet b i := by
    have he : (R.H i).coeff a.val = 1 := by
      change (R.H i).coeff R.h = _
      rw [← (R.first i).2,(R.first i).1.coeff_natDegree]
    simp only [row,packet,s,Multiset.map_add,Multiset.prod_add,
      Multiset.map_replicate,Multiset.prod_replicate,he,one_pow,mul_one]
  have h := congrFun hw s
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv,Pi.zero_apply] using h

lemma expand (hw : ∑ i, w i • R.row i = 0) (l : Multiset K)
    (b : Multiset (Fin (R.h+1))) (hl : l.card + b.card ≤ R.h+2*R.d) :
    ∑ i, w i * R.packet b i * R.values l i = 0 := by
  induction l using Multiset.induction_on generalizing b with
  | empty =>
    simpa only [values,Multiset.map_zero,Multiset.prod_zero,mul_one] using
      padded hw b (by simpa only [Multiset.card_zero, zero_add] using hl)
  | @cons x l ih =>
    have he (i : ι) : (R.H i).eval x =
        ∑ j : Fin (R.h+1), (R.H i).coeff j.val * x^j.val := by
      rw [eval_eq_sum_range' (n := R.h+1) ((R.first i).2.trans_lt (Nat.lt_succ_self _)) x]
      exact (Fin.sum_univ_eq_sum_range (fun j => (R.H i).coeff j * x^j) (R.h+1)).symm
    calc
      _ = ∑ j : Fin (R.h+1), (∑ i, w i * R.packet (j ::ₘ b) i * R.values l i) * x^j.val := by
        simp_rw [values_cons,he,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
        simp only [packet,Multiset.map_cons,Multiset.prod_cons]
        ring
      _ = 0 := by
        refine sum_eq_zero fun j _ => ?_
        rw [ih (j ::ₘ b),zero_mul]
        rw [Multiset.card_cons] at hl ⊢
        omega

lemma start (hw : ∑ i, w i • R.row i = 0) : R.vanish w (R.h+2*R.d) := by
  intro l hl
  simpa only [packet,Multiset.map_zero,Multiset.prod_zero,mul_one] using
    expand hw l 0 (by simpa only [Multiset.card_zero,add_zero] using hl)

lemma remove (hm : ∀ l : Multiset K, ∑ i, w i * R.values l i = 0)
    (x a : K) (l : Multiset K) :
    ∑ i, (w i * ((R.H i).eval x - a)) * R.values l i = 0 := by
  calc
    _ = (∑ i, w i * R.values (x ::ₘ l) i) - (∑ i, w i * R.values l i) * a := by
      rw [sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [values_cons]
      ring
    _ = 0 := by rw [hm,hm,zero_mul,sub_zero]

lemma isolate [Infinite K] (i : ι) (S : Finset ι) (hi : i ∉ S)
    (hs : ∀ j, j ≠ i → j ∉ S → w j = 0)
    (hm : ∀ l : Multiset K, ∑ j, w j * R.values l j = 0) : w i = 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have h := hm 0
    rw [sum_eq_single i] at h
    · simpa [values] using h
    · intro j _ hji
      rw [hs j hji (notMem_empty _),zero_mul]
    · simp
  | @insert j S hj ih =>
    obtain ⟨hne,hi'⟩ := (not_or.mp (mt mem_insert.mpr hi))
    have hdiff : ∃ x : K, (R.H i).eval x ≠ (R.H j).eval x := by
      by_contra! h
      exact hne (R.inj (Polynomial.funext h))
    obtain ⟨x,hx⟩ := hdiff
    have h := ih hi' (w := fun r => w r * ((R.H r).eval x - (R.H j).eval x))
      (by
        intro r hr hr'
        by_cases e : r = j
        · rw [e,sub_self,mul_zero]
        rw [hs r hr (mt mem_insert.mp (not_or.mpr ⟨e,hr'⟩)),zero_mul])
      (remove hm x ((R.H j).eval x))
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx)

theorem count [Infinite K] (R : Slice ι K) :
    Fintype.card ι ≤ (2*(R.h+R.d)).choose R.h := by
  have h : LinearIndependent K R.row := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    exact isolate i (univ.erase i) (notMem_erase _ _)
      (fun _ hne hn => (hn (mem_erase.mpr ⟨hne,mem_univ _⟩)).elim) (every_length (start hw))
  have hc := h.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Sym.card_sym_eq_multichoose,Fintype.card_fin,
    Nat.multichoose_eq,show R.h+1+(R.h+2*R.d)-1=2*(R.h+R.d) by omega,
    Nat.choose_symm_of_eq_add (show 2*(R.h+R.d)=R.h+2*R.d+R.h by omega)] at hc
  exact hc

end LiouvilleProgression.Slice
end

/-! Count exceptional polynomials over the algebraic closure. A square divisor
may be shortened to any desired degree there. If two polynomials H²J have
the same H and agree at all h+d roots, their monic quotients HJ also agree
there. This handles zeros of H among the specified roots. -/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace LiouvilleProgression
variable {K : Type*} [Field K] {h d : ℕ}

def bad (h : ℕ) (y : K[X]) : Prop :=
  ∃ c : K[X], c.Monic ∧ h ≤ c.natDegree ∧ c^2 ∣ y

lemma shorten {E : Type*} [Field E] [IsAlgClosed E] {y : E[X]}
    (hy : y.Monic) (he : y.natDegree = 2*h+d) (hb : bad h y) :
    ∃ H J : E[X], (H.Monic ∧ H.natDegree = h) ∧
      (J.Monic ∧ J.natDegree = d) ∧ H^2*J = y := by
  obtain ⟨c,_,hc,hc'⟩ := hb
  have ht : 0 < (c.roots.powersetCard h).card := by
    rw [Multiset.card_powersetCard, ← (IsAlgClosed.splits c).natDegree_eq_card_roots]
    exact Nat.choose_pos hc
  obtain ⟨s,hs⟩ := Multiset.card_pos_iff_exists_mem.mp ht
  obtain ⟨hs,hsize⟩ := Multiset.mem_powersetCard.mp hs
  let H := (s.map fun x => X - C x).prod
  have hh : H.Monic := monic_multisetProd_X_sub_C s
  have hn : H.natDegree = h := (natDegree_multiset_prod_X_sub_C_eq_card s).trans hsize
  have hd : H ∣ c := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hs)).trans
    (prod_multiset_X_sub_C_dvd c)
  obtain ⟨J,hJ⟩ := (pow_dvd_pow_of_dvd hd 2).trans hc'
  have hj := (hh.pow 2).of_mul_monic_left (hJ ▸ hy)
  rw [hJ,natDegree_mul (pow_ne_zero _ hh.ne_zero) hj.ne_zero,natDegree_pow,hn] at he
  exact ⟨H,J,⟨hh,hn⟩,⟨hj,by omega⟩,hJ.symm⟩

lemma same {H J L : K[X]} (S : Finset K)
    (hh : H.Monic ∧ H.natDegree = h)
    (hj : J.Monic ∧ J.natDegree = d)
    (hl : L.Monic ∧ L.natDegree = d) (hc : S.card = h+d)
    (hv : ∀ x ∈ S, H.eval x ^ 2 * J.eval x = H.eval x ^ 2 * L.eval x) :
    H^2*J = H^2*L := by
  have hx := hh.1.mul hj.1
  have hy := hh.1.mul hl.1
  have dx : (H*J).degree = S.card := by
    rw [degree_eq_natDegree hx.ne_zero,natDegree_mul hh.1.ne_zero hj.1.ne_zero,hh.2,hj.2,hc]
  have dy : (H*L).degree = S.card := by
    rw [degree_eq_natDegree hy.ne_zero,natDegree_mul hh.1.ne_zero hl.1.ne_zero,hh.2,hl.2,hc]
  have e : H*J = H*L := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq S
      ((degree_sub_lt_left (dx.trans dy.symm) hx.ne_zero
        (hx.leadingCoeff.trans hy.leadingCoeff.symm)).trans_eq dx) ?_
    intro x hxs
    rw [eval_mul,eval_mul]
    by_cases hz : H.eval x = 0
    · rw [hz,zero_mul,zero_mul]
    rw [mul_left_cancel₀ (pow_ne_zero 2 hz) (hv x hxs)]
  rw [pow_two,mul_assoc,mul_assoc,e]

lemma fixed_count {ι E : Type*} [Fintype ι] [Field E] [IsAlgClosed E]
    (S : Finset E) (hc : S.card = h+d)
    (Y : ι → E[X]) (hi : Function.Injective Y)
    (hm : ∀ i, (Y i).Monic ∧ (Y i).natDegree = 2*h+d ∧ bad h (Y i))
    (he : ∀ x ∈ S, ∀ i j, (Y i).eval x = (Y j).eval x) :
    Fintype.card ι ≤ (2*(h+d)).choose h := by
  by_cases hs : Nonempty ι
  · choose H J hv using fun i => shorten (hm i).1 (hm i).2.1 (hm i).2.2
    have hr (i : ι) (x : E) :
        (H i).eval x ^ 2 * (J i).eval x = (Y i).eval x := by
      rw [← (hv i).2.2,eval_mul,eval_pow]
    have hin : Function.Injective H := by
      intro i j hij
      apply hi
      rw [← (hv i).2.2, ← (hv j).2.2,hij]
      refine same S (hv j).1 (hv i).2.1 (hv j).2.1 hc ?_
      intro x hx
      simpa only [hij] using ((hr i x).trans (he x hx i j)).trans (hr j x).symm
    exact Slice.count (K := E) ⟨h,d,S,hc,H,J,fun i => (hv i).1,fun i => (hv i).2.1,
      fun x hx => ⟨(Y hs.some).eval x,fun i => (hr i x).trans (he x hx i hs.some)⟩,hin⟩
  exact (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hs)).le.trans (Nat.zero_le _)

theorem slice_count [PerfectField K] (T : Finset K[X]) {G : K[X]}
    (hg : Squarefree G) (he : G.natDegree = h+d)
    (hm : ∀ y ∈ T, y.Monic ∧ y.natDegree = 2*h+d ∧ bad h y)
    (hs : ∀ y ∈ T, ∀ z ∈ T, G ∣ y-z) :
    T.card ≤ (2*(h+d)).choose h := by
  let f := algebraMap K (AlgebraicClosure K)
  have hsep : (G.map f).Separable := (PerfectField.separable_iff_squarefree.mpr hg).map
  let S := (G.map f).roots.toFinset
  have hc : S.card = h+d := by
    rw [show S = (G.map f).roots.toFinset from rfl,
      Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map,he]
  rw [← Fintype.card_coe]
  refine fixed_count S hc (fun y : T => y.val.map f)
    (fun _ _ e => Subtype.ext (Polynomial.map_injective _ f.injective e)) ?_ ?_
  · intro y
    obtain ⟨hy,hn,c,hc,hd,dv⟩ := hm y y.property
    refine ⟨hy.map f, by rw [natDegree_map,hn],c.map f,hc.map f,by rw [natDegree_map]; exact hd,?_⟩
    simpa only [Polynomial.map_pow] using Polynomial.map_dvd f dv
  intro x hx y z
  have h0 := (mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  have dv := Polynomial.map_dvd f (hs y y.property z z.property)
  rw [Polynomial.map_sub] at dv
  have hv := eval_eq_zero_of_dvd_of_eval_eq_zero dv h0
  rwa [eval_sub,sub_eq_zero] at hv

end LiouvilleProgression
end

/-! Obtain a fresh irreducible modulus of degree k when the number of
monic polynomials exceeds a quadratic threshold. We avoid the roots of g
and of all smaller subfield equations in the extension of degree k. -/

noncomputable section
open Polynomial Finset
open scoped Classical
namespace LiouvilleProgression
variable {K : Type*} [Field K] [Finite K]

omit [Finite K] in
lemma escape {E : Type*} [Field E] [Finite E] [Algebra K E] {f : K[X]}
    (hf : f ≠ 0) (hd : f.natDegree < Nat.card E) : ∃ x : E, aeval x f ≠ 0 := by
  let _ := Fintype.ofFinite E
  by_contra! h
  have he : f.map (algebraMap K E) = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero univ
    · rw [degree_eq_natDegree (Polynomial.map_ne_zero hf),natDegree_map,
        card_univ,Fintype.card_eq_nat_card]
      exact WithBot.coe_lt_coe.mpr hd
    intro x _
    rw [eval_map,← aeval_def]
    exact h x
  exact Polynomial.map_ne_zero hf he

lemma threshold {m q k : ℕ} (hq : 1 < q) (ht : (m+k)^2 < q^k) :
    m + k * q^(k/2) < q^k := by
  by_contra! he
  have hp : 0 < q^(k/2) := by positivity
  have hu : q^k ≤ (m+k)*q^(k/2) := he.trans (by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _)
  have hw : q^(k/2) ≤ m+k := by
    apply le_of_mul_le_mul_right _ hp
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : k/2+k/2 ≤ k)).trans hu
  exact ht.not_ge (hu.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ hw))

lemma fresh {g : K[X]} (hg : g ≠ 0) {k : ℕ} (hk : 0 < k)
    (ht : (g.natDegree+k)^2 < Nat.card K ^ k) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = k ∧ Irreducible P ∧ ¬P ∣ g := by
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  let F : ℕ → K[X] := fun i => X^(q^(i+1)) - X
  have hd (i : ℕ) : (F i).natDegree = q^(i+1) :=
    natDegree_X_pow_sub_X (one_lt_pow₀ hq (by omega))
  let f := g * ∏ i ∈ range (k/2), F i
  have hn : f ≠ 0 := by
    refine mul_ne_zero hg (prod_ne_zero_iff.mpr fun i _ h => ?_)
    have hi := hd i
    rw [h,natDegree_zero] at hi
    exact (Nat.ne_of_gt (by positivity : 0 < q^(i+1))) hi.symm
  have hb : f.natDegree < q^k := by
    refine lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add_left (natDegree_prod_le _ _) _)) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) (threshold hq ht)
    calc
      _ ≤ ∑ _i ∈ range (k/2), q^(k/2) := by
        refine sum_le_sum fun i hi => ?_
        rw [hd]
        exact Nat.pow_le_pow_right (by omega) (mem_range.mp hi)
      _ ≤ _ := by
        rw [sum_const_nat (m := q^(k/2)) (fun _ _ => rfl),card_range]
        exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,hp⟩ := CharP.exists K
  let _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  let E := FiniteField.Extension K p k
  have hc : Nat.card E = q^k := FiniteField.natCard_extension K p k
  obtain ⟨x,hx⟩ := escape (E:=E) hn (hb.trans_eq hc.symm)
  have hi := Algebra.IsIntegral.isIntegral (R:=K) x
  have hi' := minpoly.irreducible hi
  have hn' : ¬ minpoly K x ∣ f := fun h =>
    hx (aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval K x))
  refine ⟨minpoly K x,minpoly.monic hi,?_,hi',fun h => hn' (dvd_mul_of_dvd_left h _)⟩
  have hdv : (minpoly K x).natDegree ∣ k := by
    refine hi'.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (minpoly.dvd K x ?_)
    let _ := Fintype.ofFinite E
    have hr : Fintype.card E = Nat.card K ^ k := Fintype.card_eq_nat_card.trans hc
    rw [map_sub,map_pow,aeval_X,← hr,FiniteField.pow_card,sub_self]
  let r := (minpoly K x).natDegree
  have hr : 0 < r := minpoly.natDegree_pos hi
  by_contra he
  have h2 : r*2 ≤ k := by
    obtain ⟨u,hu⟩ := hdv
    have hu' : 2 ≤ u := by
      by_contra! h
      interval_cases u
      · rw [Nat.mul_zero] at hu
        exact hk.ne' hu
      · rw [Nat.mul_one] at hu
        exact he hu.symm
    exact (Nat.mul_le_mul_left r hu').trans_eq hu.symm
  have hdiv : minpoly K x ∣ F (r-1) := by
    unfold F
    rw [Nat.sub_add_cancel hr]
    exact hi'.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  exact hn' (dvd_mul_of_dvd_right
    (hdiv.trans (dvd_prod_of_mem F (mem_range.mpr (by omega)))) _)

end LiouvilleProgression
end

/-! Slice a progression by one extra irreducible modulus. When the necessary
modulus would have small degree the trivial estimate suffices. -/

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg GammaProg.RH
open scoped Classical

namespace LiouvilleProgression
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n m h k : ℕ} {g a : K[X]}

def fibre (n : ℕ) (g a : K[X]) := (mon n).filter fun y => g ∣ y-a

theorem exceptional (hg : g.Monic) (hs : Squarefree g) (hd : g.natDegree = m)
    (hn : n = m+h+k) (hh : h ≤ k) (a : K[X]) :
    ((fibre n g a).filter (bad h)).card ≤
      ((n+1)^2 + (2*(m+k)).choose h) * Fintype.card K ^ k := by
  let q := Fintype.card K
  let T := (fibre n g a).filter (bad h)
  by_cases ht : q^k ≤ (m+k)^2 ∨ k = 0
  · have hu : q^k ≤ (n+1)^2 := by
      rcases ht with ht | rfl
      · exact ht.trans (Nat.pow_le_pow_left (by omega) _)
      rw [pow_zero]
      exact Nat.one_le_pow _ _ (by omega)
    calc
      T.card ≤ (fibre n g a).card := card_filter_le _ _
      _ = q^(h+k) := by
        rw [fibre,card_fiber hg (by omega),hd,show n-m=h+k by omega]
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right Fintype.card_pos hh).trans
          (hu.trans (Nat.le_add_right _ _)))
  obtain ⟨P,hp,he,hi,hne⟩ := fresh hg.ne_zero (k:=k) (by omega)
    (by rw [hd,Nat.card_eq_fintype_card]; exact lt_of_not_ge (not_or.mp ht).1)
  have hc : IsCoprime P g := hi.coprime_iff_not_dvd.mpr hne
  have hx : Squarefree (P*g) := squarefree_mul_iff.mpr ⟨hc.isRelPrime,hi.squarefree,hs⟩
  let f : K[X] → K[X] := fun y => y % P
  have hm : Set.MapsTo f (T : Set K[X]) (low (F:=K) k : Set K[X]) := by
    intro y _
    apply mem_low_iff_degree_lt.mpr
    exact (degree_mod_lt y hp.ne_zero).trans_eq (by rw [degree_eq_natDegree hp.ne_zero,he])
  have hu (b : K[X]) : (T.filter fun y => f y = b).card ≤ (2*(m+k)).choose h := by
    let d := m+k-h
    have hsum : m+k=h+d := by unfold d; omega
    rw [hsum]
    refine slice_count _ hx (by rw [natDegree_mul hp.ne_zero hg.ne_zero,he,hd]; omega) ?_ ?_
    · intro y hy
      simp only [T,fibre,mem_filter,mem_mon_iff] at hy
      exact ⟨hy.1.1.1.1,by rw [hy.1.1.1.2]; omega,hy.1.2⟩
    intro y hy z hz
    simp only [T,fibre,mem_filter,f] at hy hz
    apply hc.mul_dvd
    · rw [← congr_mod P y z,hz.2,← hy.2,congr_mod P y y,sub_self]
      exact dvd_zero _
    have hw := dvd_sub hy.1.1.2 hz.1.1.2
    rwa [sub_sub_sub_cancel_right] at hw
  calc
    T.card = ∑ b ∈ low k, (T.filter fun y => f y = b).card := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _b ∈ low (F:=K) k, (2*(m+k)).choose h := sum_le_sum fun b _ => hu b
    _ ≤ _ := by
      rw [sum_const,card_low,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end LiouvilleProgression
end

/-! Compare the symmetric-power dimension and the two zero-mark coefficients
with the common entropy factor in the Liouville estimate. -/
namespace LiouvilleProgression

lemma step (h d : ℕ) :
    (2*h+2*d+1)*(2*h+2*d+2)*(d+1) ≤
      (h+2*d+1)*(h+2*d+2)*(2*h+d+1) := by
  calc
    _ ≤ (2*h+2*d+1)*(2*h+2*d+2)*(d+1) +
        (4*d^2*h+5*d*h^2+5*d*h+2*h^3+3*h^2+h) := by
      exact Nat.le_add_right _ _
    _ = _ := by ring

lemma dimension (h d : ℕ) :
    (2*h+2*d).choose h ≤ 2^(2*h) * (2*h+d).choose (2*h) := by
  induction d with
  | zero => simpa using Nat.choose_le_two_pow (2*h) h
  | succ d ih =>
    have e := Nat.choose_mul_succ_eq (2*h+2*d) h
    have f := Nat.choose_mul_succ_eq (2*h+2*d+1) h
    have g := Nat.choose_mul_succ_eq (2*h+d) (2*h)
    rw [show 2*h+2*d+1-h=h+2*d+1 by omega] at e
    rw [show 2*h+2*d+1+1-h=h+2*d+2 by omega] at f
    rw [show 2*h+d+1-2*h=d+1 by omega] at g
    let i := 2*h+2*d
    let j := 2*h+d
    let a := h+2*d+1
    let b := h+2*d+2
    rw [show 2*h+2*(d+1)=i+1+1 by unfold i; omega,show 2*h+(d+1)=j+1 by unfold j; omega]
    apply le_of_mul_le_mul_right _ (show 0 < a*b*(d+1) by unfold a b; positivity)
    calc
      _ = ((i+1+1).choose h*b)*a*(d+1) := by ring
      _ = (i+1).choose h*(i+1+1)*a*(d+1) := by rw [← f]
      _ = ((i+1).choose h*a)*(i+1+1)*(d+1) := by ring
      _ = i.choose h*(i+1)*(i+1+1)*(d+1) := by rw [← e]
      _ = i.choose h*((i+1)*(i+2)*(d+1)) := by ring
      _ ≤ (2^(2*h)*j.choose (2*h)) * (a*b*(j+1)) := Nat.mul_le_mul ih (step h d)
      _ = 2^(2*h)*(j.choose (2*h)*(j+1))*(a*b) := by ring
      _ = 2^(2*h)*((j+1).choose (2*h)*(d+1))*(a*b) := by rw [g]
      _ = _ := by ring

def mass (n m : ℕ) := n.choose m * 2^(n-m)

lemma mass_pos {n m : ℕ} (hn : m ≤ n) : 0 < mass n m :=
  Nat.mul_pos (Nat.choose_pos hn) (by positivity)

lemma dimension_le {n m h k : ℕ} (hn : n=m+h+k) (hh : h ≤ k) (hk : k ≤ h+1) :
    (2*(m+k)).choose h ≤ (n+1)*mass n m := by
  have e := dimension h (m+k-h)
  rw [show 2*h+2*(m+k-h)=2*(m+k) by omega,show 2*h+(m+k-h)=n by omega] at e
  have hc : n.choose (2*h) ≤ (n+1)*n.choose m := by
    rw [Nat.choose_symm_of_eq_add (show n=2*h+(n-2*h) by omega)]
    by_cases ht : k=h
    · rw [show n-2*h=m by omega]
      exact Nat.le_mul_of_pos_left _ (by omega)
    rw [show n-2*h=m+1 by omega]
    calc
      _ ≤ n.choose (m+1)*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := Nat.choose_succ_right_eq n m
      _ ≤ n.choose m*(n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _
  refine e.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 2)
    (by omega : 2*h ≤ n-m)) hc).trans_eq ?_)
  unfold mass
  ring

lemma doubled (m t : ℕ) :
    (2*m+t).choose t ≤ 2^t * (m+t).choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, ← add_assoc m t]
    apply le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
    calc
      _ = (2*m+t+1)*(2*m+t).choose t := (Nat.add_one_mul_choose_eq _ _).symm
      _ ≤ (2*(m+t+1))*(2^t*(m+t).choose t) := Nat.mul_le_mul (by omega) ih
      _ = 2^(t+1)*((m+t+1)*(m+t).choose t) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq,mul_assoc]

lemma first_le {n m t : ℕ} (hm : 2 ≤ m) (ht : m+t ≤ n) :
    (m+t+m-2).choose (2*m-2) ≤ mass n m := by
  rw [Nat.choose_symm_of_eq_add (show m+t+m-2=2*m-2+t by omega)]
  refine (Nat.choose_le_choose _ (show m+t+m-2 ≤ 2*m+t by omega)).trans ((doubled m t).trans ?_)
  rw [Nat.choose_symm_of_eq_add (show m+t=t+m by omega),mass,mul_comm (n.choose m)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.choose_le_choose _ ht)

lemma second_le {n m t : ℕ} (hm : 2 ≤ m) (ht : m+t ≤ n) :
    (m+t+m-2).choose (2*m-3) ≤ mass n m * (2*n) := by
  have hf := first_le hm ht
  rw [Nat.choose_symm_of_eq_add (show m+t+m-2=2*m-2+t by omega)] at hf
  rw [Nat.choose_symm_of_eq_add (show m+t+m-2=2*m-3+(t+1) by omega)]
  calc
    _ ≤ (m+t+m-2).choose (t+1)*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = (m+t+m-2).choose t * (m+t+m-2-t) := Nat.choose_succ_right_eq _ _
    _ ≤ _ := Nat.mul_le_mul hf (by omega)

end LiouvilleProgression

noncomputable section
open GammaProg
namespace LiouvilleProgression
variable {n m c h k : ℕ} {q : ℝ}

def unitCost (q : ℝ) (n m : ℕ) :=
  Real.sqrt q * (mass n m : ℝ) * Real.sqrt q ^ (n-m)

lemma cost_nonneg (q : ℝ) (n m : ℕ) : 0 ≤ unitCost q n m := by
  unfold unitCost
  positivity

lemma sqrt_power (hq : 0 ≤ q) (s : ℕ) : Real.sqrt (q^s) = Real.sqrt q^s := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hq]

lemma small_coeff {t : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) (ht : m+t ≤ n) :
    2 * (((m+t+m-2).choose (2*m-2) : ℝ) +
        Real.sqrt q * (m+t+m-2).choose (2*m-3)) ≤
      4 * ((n:ℝ)+1) * (Real.sqrt q * (mass n m : ℝ)) := by
  have hq' := Real.one_le_sqrt.mpr hq
  have ha : ((m+t+m-2).choose (2*m-2) : ℝ) ≤ mass n m := by
    exact_mod_cast first_le hm ht
  have hb : ((m+t+m-2).choose (2*m-3) : ℝ) ≤ (mass n m:ℝ)*(2*n) := by
    exact_mod_cast second_le hm ht
  have ha' := ha.trans (le_mul_of_one_le_left (by positivity) hq')
  have hb' := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg q)
  have hv : 0 ≤ Real.sqrt q * (mass n m:ℝ) := by positivity
  linarith only [ha',hb',hv]

lemma small_cost (hq : 1 ≤ q) (hm : 2 ≤ m) (hc : m+2*c ≤ n) :
    q^c * budget q (n-2*c) m 0 ≤ 4 * ((n:ℝ)+1) * unitCost q n m := by
  let t := n-m-2*c
  have he : n-2*c=m+t := by unfold t; omega
  have hh : 2*c+t=n-m := by unfold t; omega
  have hn : 0 ≤ q := zero_le_one.trans hq
  have hw : q^c * Real.sqrt (q^t) = Real.sqrt q^(n-m) := by
    rw [sqrt_power hn, ← hh, pow_add, pow_mul,Real.sq_sqrt hn]
  rw [budget,he,Nat.add_sub_cancel_left,Nat.choose_zero_right,
    Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one]
  refine le_trans ?_ (le_of_eq (show 4*((n:ℝ)+1)*(Real.sqrt q*(mass n m:ℝ)) *
    (q^c * Real.sqrt (q^t)) = 4*((n:ℝ)+1)*unitCost q n m by
      rw [hw,unitCost]; ring))
  rw [mul_left_comm (q^c)]
  exact mul_le_mul_of_nonneg_right (small_coeff (t:=t) hq hm (by omega)) (by positivity)

lemma large_coeff (hn : n=m+h+k) (hh : h ≤ k) (hk : k ≤ h+1) :
    (n+1)^2 + (2*(m+k)).choose h ≤ 2*(n+1)^2*mass n m := by
  have hm : 1 ≤ mass n m := mass_pos (by omega)
  have h₁ := Nat.le_mul_of_pos_right ((n+1)^2) hm
  have h₂ := dimension_le hn hh hk
  have h₃ := Nat.mul_le_mul_right (mass n m) (show n+1 ≤ (n+1)^2 by
    rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega))
  rw [mul_assoc]
  exact (Nat.add_le_add h₁ (h₂.trans h₃)).trans_eq (two_mul _).symm

lemma large_cost (hq : 1 ≤ q) (hn : n=m+h+k) (hh : h ≤ k) (hk : k ≤ h+1) :
    ((((n+1)^2 + (2*(m+k)).choose h : ℕ) : ℝ) * q^k) ≤
      2*((n:ℝ)+1)^2*unitCost q n m := by
  have hw : q^k ≤ Real.sqrt q * Real.sqrt q^(n-m) := by
    have he : q^k = Real.sqrt q ^ (2*k) := by rw [pow_mul,Real.sq_sqrt (zero_le_one.trans hq)]
    rw [he,← pow_succ']
    exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr hq) (by omega)
  have ha : (((n+1)^2 + (2*(m+k)).choose h : ℕ) : ℝ) ≤
      2*((n:ℝ)+1)^2*(mass n m : ℝ) := by exact_mod_cast large_coeff hn hh hk
  refine (mul_le_mul ha hw (by positivity) (by positivity)).trans_eq ?_
  unfold unitCost
  ring

end LiouvilleProgression
end

/-! Of the square divisors, just one has squarefree complementary factor.
We may truncate at any degree h at an error of at most the indicator
of the exceptional set. -/

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg UniqueFactorizationMonoid
open scoped Classical
namespace LiouvilleProgression

variable {K : Type} [Field K] [DecidableEq K] {A B D E y : K[X]}

lemma existence (hy : y.Monic) :
    ∃ A D : K[X], A.Monic ∧ D.Monic ∧ Squarefree D ∧ A^2*D = y := by
  obtain ⟨a,d,e,h⟩ := exists_sq_mul_squarefree y
  have ha : a ≠ 0 := by
    intro he
    apply hy.ne_zero
    simp [← e,he]
  refine ⟨normalize a,normalize d,monic_normalize ha,monic_normalize h.ne_zero,
    h.squarefree_of_dvd (normalize_associated d).dvd,?_⟩
  have he := congrArg normalize e
  rwa [pow_two,normalize_mul,normalize_mul,← pow_two,hy.normalize_eq_self] at he

lemma uniqueness (ha : A.Monic) (hb : B.Monic) (hd : Squarefree D) (he : Squarefree E)
    (h : A^2*D = B^2*E) : A = B := by
  have hf := congrArg normalizedFactors h
  rw [normalizedFactors_mul (pow_ne_zero _ ha.ne_zero) hd.ne_zero,
    normalizedFactors_mul (pow_ne_zero _ hb.ne_zero) he.ne_zero,
    normalizedFactors_pow, normalizedFactors_pow] at hf
  have hv : normalizedFactors A = normalizedFactors B := by
    apply Multiset.ext.mpr
    intro p
    have hv := congrArg (Multiset.count p) hf
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_nsmul,Multiset.count_nsmul] at hv
    have hd' := Multiset.nodup_iff_count_le_one.mp
      ((squarefree_iff_nodup_normalizedFactors hd.ne_zero).mp hd) p
    have he' := Multiset.nodup_iff_count_le_one.mp
      ((squarefree_iff_nodup_normalizedFactors he.ne_zero).mp he) p
    omega
  have h₁ := prod_normalizedFactors ha.ne_zero
  rw [hv] at h₁
  have h₂ := normalize_eq_normalize_iff_associated.mpr (h₁.symm.trans (prod_normalizedFactors hb.ne_zero))
  rwa [ha.normalize_eq_self,hb.normalize_eq_self] at h₂

def liou (y : K[X]) := (-1 : ℝ) ^ (normalizedFactors y).card

lemma sign (ha : A.Monic) (hd : Squarefree D) : liou (A^2*D) = mu D := by
  rw [liou,normalizedFactors_mul (pow_ne_zero _ ha.ne_zero) hd.ne_zero,
    normalizedFactors_pow, Multiset.card_add,Multiset.card_nsmul,pow_add,pow_mul,
    neg_one_sq,one_pow,one_mul,mu,ite_eq_left hd]
  simp [normalizedFactors]

variable [Fintype K]

def term (c : ℕ) (y : K[X]) : ℝ :=
  ∑ b ∈ (mon c).filter (fun b => b^2 ∣ y), mu (y/b^2)

def trunc (h : ℕ) (y : K[X]) := ∑ c ∈ range (h+1), term c y

lemma term_eq (ha : A.Monic) (hd : Squarefree D) (c : ℕ) :
    term c (A^2*D) = if A.natDegree = c then liou (A^2*D) else 0 := by
  let y := A^2*D
  have hz (b : K[X]) (hb : b ∈ (mon c).filter (fun b => b^2 ∣ y)) (hne : b ≠ A) :
      mu (y/b^2) = 0 := by
    rw [mem_filter,mem_mon_iff] at hb
    obtain ⟨⟨hb,_⟩,E,hE⟩ := hb
    rw [hE,mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne_zero),mu]
    exact ite_eq_right fun he => hne (uniqueness ha hb hd he hE).symm
  unfold term
  split
  · next he =>
    rw [sum_eq_single_of_mem A (mem_filter.mpr
      ⟨mem_mon_iff.mpr ⟨ha,he⟩, dvd_mul_right _ _⟩) hz,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne_zero),sign ha hd]
  next he =>
    refine sum_eq_zero fun b hb => hz b hb ?_
    intro h
    subst b
    exact he (mem_mon_iff.mp (mem_filter.mp hb).1).2

lemma trunc_error (hy : y.Monic) (h : ℕ) :
    |liou y - trunc h y| ≤ if bad h y then 1 else 0 := by
  obtain ⟨A,D,ha,_,hd,rfl⟩ := existence hy
  rw [trunc]
  simp_rw [term_eq ha hd]
  by_cases he : A.natDegree ≤ h
  · rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le he)),sub_self,abs_zero]
    split <;> norm_num
  have hb : bad h (A^2*D) := ⟨A,ha,by omega,dvd_mul_right _ _⟩
  rw [sum_ite_eq,ite_eq_right (show A.natDegree ∉ range (h+1) by rw [mem_range]; omega),
    sub_zero,ite_eq_left hb,liou,abs_pow,abs_neg,abs_one,one_pow]

end LiouvilleProgression
end

/-! For a fixed small square divisor, divide the residue by the square
and use the zero-mark specialization of the Goldbach progression theorem.
The centering term is independent of the original residue. -/

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg GammaProg.RH
open scoped Classical
namespace LiouvilleProgression
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {g a b : K[X]} {c n m h : ℕ}

def bySquare (r : ℕ) (g a z : K[X]) :=
  ∑ y ∈ (mon r).filter (fun y => g ∣ z*y-a), mu y

def bias (r : ℕ) (g z : K[X]) := if IsCoprime z g then mean r 0 g else 0

lemma unmark (y : K[X]) : G 0 y = mu y := by
  rw [G,mon_eq K]
  simp [sum_filter]

lemma bySquare_le (hm : 2 ≤ m) (hn : m ≤ n) (hg : g.Monic) (he : g.natDegree = m)
    (hs : Squarefree g) (ha : IsCoprime a g) (z : K[X]) :
    |bySquare n g a z - bias n g z| ≤ budget (Fintype.card K) n m 0 := by
  by_cases hz : IsCoprime z g
  · obtain ⟨p,q,heq⟩ := hz
    let r := p*a
    have hv : AdjoinRoot.mk g z * AdjoinRoot.mk g r = AdjoinRoot.mk g a := by
      rw [← map_mul]
      apply AdjoinRoot.mk_eq_mk.mpr
      refine ⟨-(q*a),?_⟩
      unfold r
      linear_combination a*heq
    have hr : IsCoprime r g := mk_unit_iff.mp (isUnit_of_dvd_unit
      ⟨AdjoinRoot.mk g z,hv.symm.trans (mul_comm _ _)⟩ (mk_unit_iff.mpr ha))
    have hc : ∀ y : K[X], g ∣ z*y-a ↔ g ∣ y-r := by
      intro y
      rw [← AdjoinRoot.mk_eq_mk,← AdjoinRoot.mk_eq_mk,map_mul,← hv]
      have hu : IsUnit (AdjoinRoot.mk g z) :=
        isUnit_of_dvd_unit ⟨_,hv.symm⟩ (mk_unit_iff.mpr ha)
      exact ⟨hu.mul_left_cancel,congrArg _⟩
    have h := GammaProg.complete_except GammaProg.Small.remaining hm hn (d:=0) (by omega)
      (mem_mon_iff.mpr ⟨hg,he⟩) hs hr
    have hp : bySquare n g a z = prog n 0 g r := by
      rw [bySquare,prog]
      simp_rw [hc,unmark]
    rw [bias,ite_eq_left (mk_unit_iff.mp (isUnit_of_dvd_unit ⟨_,hv.symm⟩ (mk_unit_iff.mpr ha))),hp]
    exact h
  have hnone : ((mon n).filter fun y => g ∣ z*y-a) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro y hy
    have hv := AdjoinRoot.mk_eq_mk.mpr (mem_filter.mp hy).2
    rw [map_mul] at hv
    exact hz (mk_unit_iff.mp (isUnit_of_dvd_unit ⟨_,hv.symm⟩ (mk_unit_iff.mpr ha)))
  rw [bySquare,hnone,sum_empty,bias,ite_eq_right hz,sub_zero,abs_zero,budget]
  positivity

lemma rearrange (hc : 2*c ≤ n) (g a : K[X]) :
    ∑ y ∈ fibre n g a, term c y =
    ∑ b ∈ mon c, bySquare (n-2*c) g a (b^2) := by
  unfold term
  simp_rw [sum_filter (s := mon c)]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb,he⟩ := mem_mon_iff.mp hb
  have hm := hb.pow 2
  have hd : (b^2).natDegree = 2*c := by rw [natDegree_pow,he]
  rw [← sum_filter,bySquare]
  symm
  refine sum_bij (fun t _ => b^2*t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hg⟩ := mem_filter.mp ht
    obtain ⟨ht,hd'⟩ := mem_mon_iff.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_mon_iff.mpr ⟨hm.mul ht,?_⟩,hg⟩,dvd_mul_right _ _⟩
    rw [natDegree_mul hm.ne_zero ht.ne_zero,hd,hd',Nat.add_sub_of_le hc]
  · exact fun _ _ _ _ e => mul_left_cancel₀ hm.ne_zero e
  · intro y hy
    simp only [fibre,mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨⟨hy,hn⟩,hg⟩,t,rfl⟩ := hy
    have ht := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero ht.ne_zero,hd] at hn
    exact ⟨t,mem_filter.mpr ⟨mem_mon_iff.mpr ⟨ht,by omega⟩,hg⟩,rfl⟩
  · intro t _
    rw [mul_div_cancel_left₀ _ hm.ne_zero]

def centre (n c : ℕ) (g : K[X]) := ∑ b ∈ mon c, bias (n-2*c) g (b^2)

lemma one_degree (hm : 2 ≤ m) (hc : m+2*c ≤ n) (hg : g.Monic) (he : g.natDegree = m)
    (hs : Squarefree g) (ha : IsCoprime a g) :
    |(∑ y ∈ fibre n g a, term c y) - centre n c g| ≤
      (Fintype.card K : ℝ)^c * budget (Fintype.card K) (n-2*c) m 0 := by
  rw [rearrange (by omega),centre,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun b _ =>
    bySquare_le hm (by omega) hg he hs ha (b^2))).trans_eq ?_
  rw [nsmul_eq_mul,card_mon,Nat.cast_pow]

end LiouvilleProgression
end

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg GammaProg.RH
open scoped Classical
namespace LiouvilleProgression
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {g a : K[X]} {n m h k : ℕ}

def localSum (n : ℕ) (g a : K[X]) := ∑ y ∈ fibre n g a, liou y
def bulkSum (n : ℕ) (g : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => IsCoprime y g), liou y

lemma residue (hm : 2 ≤ m) (hg : g.Monic) (he : g.natDegree = m) (hs : Squarefree g)
    (hn : n=m+h+k) (hh : h ≤ k) (hk : k ≤ h+1) (ha : IsCoprime a g) :
    |localSum n g a - ∑ c ∈ range (h+1), centre n c g| ≤
      6*((n:ℝ)+1)^2*unitCost (Fintype.card K) n m := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  let T := fibre n g a
  let u := unitCost q n m
  have hu : 0 ≤ u := cost_nonneg _ _ _
  have ht : |localSum n g a - ∑ y ∈ T, trunc h y| ≤ 2*((n:ℝ)+1)^2*u := by
    change |(∑ y ∈ T, liou y) - _| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun y hy => trunc_error
      (mem_mon_iff.mp (mem_filter.mp hy).1).1 h)).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine (Nat.cast_le.mpr (exceptional hg hs he hn hh a)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact large_cost hq hn hh hk
  have hd : |(∑ y ∈ T, trunc h y) - ∑ c ∈ range (h+1), centre n c g| ≤
      4*((n:ℝ)+1)^2*u := by
    unfold trunc
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (4*((n:ℝ)+1)*u) ?_).trans ?_
    · intro c hc
      have hc' := mem_range.mp hc
      exact (one_degree hm (by omega : m+2*c ≤ n) hg he hs ha).trans
        (small_cost hq hm (by omega))
    · rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      have he' : (h:ℝ)+1 ≤ (n:ℝ)+1 := by gcongr; omega
      refine (mul_le_mul_of_nonneg_right he' (by positivity)).trans_eq ?_
      ring
  exact (abs_sub_le _ (∑ y ∈ T, trunc h y) _).trans ((add_le_add ht hd).trans_eq (by
    unfold u q; ring))

-- As in GammaProg.sum_prog, the monic representatives give the unit classes once each.
lemma total_local (hg : g.Monic) (n : ℕ) :
    (∑ a ∈ unitsAt g, localSum n g a) = bulkSum n g := by
  unfold localSum fibre bulkSum
  simp_rw [sum_filter (s := mon n)]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : IsCoprime y g
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (mk_monic_equiv hg).surjective (AdjoinRoot.mk g y)
    change AdjoinRoot.mk g a.val = AdjoinRoot.mk g y at ha
    have hu := mk_unit_iff.mp (ha ▸ mk_unit_iff.mpr h : IsUnit (AdjoinRoot.mk g a.val))
    rw [sum_eq_single_of_mem a.val (show a.val ∈ unitsAt g from mem_filter.mpr ⟨a.property,hu⟩),
      ite_eq_left (AdjoinRoot.mk_eq_mk.mp ha.symm)]
    intro b hb hne
    exact ite_eq_right fun hd => hne (mk_monic_inj hg (mem_filter.mp hb).1 a.property
      ((AdjoinRoot.mk_eq_mk.mpr hd).symm.trans ha.symm))
  rw [ite_eq_right h]
  refine sum_eq_zero fun b hb => ite_eq_right fun hd => h (mk_unit_iff.mp ?_)
  rw [AdjoinRoot.mk_eq_mk.mpr hd]
  exact mk_unit_iff.mpr (mem_filter.mp hb).2

lemma compare_mean (hg : g.Monic) (ha : IsCoprime a g) (b B : ℝ)
    (hu : ∀ r, IsCoprime r g → |localSum n g r - b| ≤ B) :
    |localSum n g a - bulkSum n g / (GammaProg.phi g:ℝ)| ≤ 2*B := by
  have hp : (0:ℝ) < GammaProg.phi g := Nat.cast_pos.mpr (GammaProg.phi_pos hg)
  have hb : |bulkSum n g / (GammaProg.phi g:ℝ) - b| ≤ B := by
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,← total_local hg]
    have h := (abs_sum_le_sum_abs (fun r => localSum n g r - b) (unitsAt g)).trans
      (sum_le_card_nsmul _ _ B (fun r hr => hu r (mem_filter.mp hr).2))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
    unfold GammaProg.phi
    simpa only [mul_comm] using h
  rw [two_mul]
  refine (abs_sub_le _ b _).trans (add_le_add (hu a ha) ?_)
  rwa [abs_sub_comm]

theorem estimate (hm : 2 ≤ m) (hn : m ≤ n) (hg : g.Monic)
    (hs : Squarefree g) (he : g.natDegree = m) (ha : IsCoprime a g) :
    |localSum n g a - bulkSum n g / (GammaProg.phi g:ℝ)| ≤
      12 * Real.sqrt (Fintype.card K) * ((n:ℝ)+1)^2 * (mass n m:ℝ) *
        (Fintype.card K : ℝ)^(((n-m:ℕ):ℝ)/2) := by
  let h := (n-m)/2
  let k := n-m-h
  have hv : n=m+h+k := by unfold k h; omega
  have hl : h ≤ k := by unfold k h; omega
  have hu : k ≤ h+1 := by unfold k h; omega
  refine (compare_mean hg ha _ _ (fun _ hr => residue hm hg he hs hv hl hu hr)).trans_eq ?_
  have hq : 0 ≤ (Fintype.card K : ℝ) := by positivity
  rw [unitCost,← sqrt_power hq,Real.sqrt_eq_rpow ((Fintype.card K:ℝ)^(n-m)),← Real.rpow_natCast_mul hq,mul_one_div]
  ring

end LiouvilleProgression
end

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg
open scoped Classical

namespace LiouvilleVectors
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def lower (k : ℕ) (c : Fin k → F) : F[X] := ∑ i : Fin k, C (c i) * X ^ i.val

def poly (k : ℕ) (c : Fin k → F) : F[X] := X ^ k + lower k c

omit [Fintype F] [DecidableEq F] in
theorem lower_inj (k : ℕ) : Function.Injective (lower (F := F) k) := by
  intro a b h
  funext i
  have e := congrArg (fun p : F[X] => p.coeff i.val) h
  simpa only [lower, polyOfVec_coeff, i.isLt, dite_true] using e

theorem sum_mon (n : ℕ) (P : F[X] → Prop) [DecidablePred P] (z : F[X] → ℝ) :
    (∑ y ∈ (mon n).filter P, z y) =
      ∑ c : Fin n → F, if P (poly n c) then z (poly n c) else 0 := by
  rw [sum_filter, mon_eq F]
  apply sum_image
  intro a _ b _ e
  exact lower_inj n (add_left_cancel e)

theorem phi_eq {m : ℕ} {g : F[X]} (hg : g.Monic) (hd : g.natDegree = m) :
    phi g = ((univ : Finset (Fin m → F)).filter (fun r => IsCoprime (lower m r) g)).card := by
  have dg : g.degree = m := by rw [degree_eq_natDegree hg.ne_zero, hd]
  have e : unitsAt g = ((low m).filter (fun u => IsCoprime u g)).image (fun u => g+u) := by
    ext y
    rw [unitsAt, hd, mem_filter, mem_mon_iff, mem_image]
    constructor
    · rintro ⟨⟨hy,dy⟩,c⟩
      have ey : y.degree = m := by rw [degree_eq_natDegree hy.ne_zero, dy]
      refine ⟨y-g, mem_filter.mpr ⟨mem_low_iff_degree_lt.mpr ?_, ?_⟩, by abel⟩
      · exact (degree_sub_lt_left (ey.trans dg.symm) hy.ne_zero
          (hy.leadingCoeff.trans hg.leadingCoeff.symm)).trans_eq ey
      · simpa only [mul_neg_one, sub_eq_add_neg] using c.add_mul_left_left (-1)
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hc⟩ := mem_filter.mp hx
      have dx := (mem_low_iff_degree_lt.mp hx).trans_eq dg.symm
      refine ⟨⟨hg.add_of_left dx, (natDegree_add_eq_left_of_degree_lt dx).trans hd⟩, ?_⟩
      simpa only [mul_one, add_comm x g] using hc.add_mul_left_left 1
  rw [phi, e, card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  change (((univ : Finset (Fin m → F)).image (lower m)).filter _).card = _
  rw [filter_image, card_image_of_injective _ (lower_inj m)]

end LiouvilleVectors

open LiouvilleProgression LiouvilleVectors in
theorem Conjectures.TwinPrimes.FqsawinActaLiouvilleProgression : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let liouv : Polynomial F → ℤ := fun f =>
        (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
        ∀ (N m : ℕ) (g a : Polynomial F),
          2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
          let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
            (fun r => IsCoprime (mkV m r) g)).card
          let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (liouv (mkM N Y) : ℝ) else 0
          let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (liouv (mkM N Y) : ℝ) else 0
          |atRes - totCop / phi| ≤
            C * ((N + 1 : ℝ) ^ k) * ((N.choose m : ℝ) * (2 : ℝ) ^ (N - m)) *
              q ^ (((N - m : ℕ) : ℝ) / 2)) := by
  classical
  intro F _ _ _
  dsimp only
  refine ⟨12*Real.sqrt (Fintype.card F), by positivity, 2, ?_⟩
  intro n m g a hm hn hg hs he ha
  have hv := estimate hm hn hg hs he ha
  rw [localSum, fibre, bulkSum, sum_mon n, sum_mon n, phi_eq hg he, mass] at hv
  simp only [liou,Int.cast_pow,Int.cast_neg,Int.cast_one,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] at hv ⊢
  exact hv

end
