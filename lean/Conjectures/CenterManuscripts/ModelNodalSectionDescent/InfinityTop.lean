import Mathlib

/- The top homogeneous part, evaluated in the chart with first coordinate one.
Its zeros at the boundary include the multiplicity of each branch. -/

noncomputable section
open MvPolynomial
namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

variable {L M Γ : Type} [Field L] [Field M] [Algebra L M]
  [LinearOrderedCommGroupWithZero Γ]

def wt (e : Fin 2 →₀ ℕ) := e 0 + e 1

lemma wt_eq (e : Fin 2 →₀ ℕ) : (e.sum fun _ n => n) = wt e := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  rfl

def topPart (p : MvPolynomial (Fin 2) L) : Polynomial L :=
  ∑ e ∈ p.support.filter (fun e => wt e = p.totalDegree),
    Polynomial.C (p.coeff e) * Polynomial.X ^ e 1

lemma top_ne {p : MvPolynomial (Fin 2) L} (hp : p ≠ 0) : topPart p ≠ 0 := by
  classical
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun e => e.sum fun _ n => n)
  rw [wt_eq] at hw
  change p.totalDegree = wt e at hw
  have eq : (topPart p).coeff (e 1) = p.coeff e := by
    rw [topPart,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem e
      (Finset.mem_filter.mpr ⟨he,hw.symm⟩)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    intro f hf hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    intro h
    apply hne
    have hf' := (Finset.mem_filter.mp hf).2
    unfold wt at hw hf'
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  intro hz
  rw [hz,Polynomial.coeff_zero] at eq
  exact (mem_support_iff.mp he) eq.symm

lemma top_deg (p : MvPolynomial (Fin 2) L) :
    (topPart p).natDegree ≤ p.degreeOf 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans
    (le_degreeOf_of_mem_support 1 (Finset.mem_filter.mp he).1)

variable (v : Valuation M Γ) (hc : ∀ c : L, v (algebraMap L M c) ≤ 1)

include hc in
lemma unit_const (c : L) (h : c ≠ 0) : v (algebraMap L M c) = 1 := by
  have t := mul_le_mul_of_nonneg_left (hc c⁻¹) (zero_le : 0 ≤ v (algebraMap L M c))
  rw [← map_mul,← map_mul,mul_inv_cancel₀ h,map_one,map_one,mul_one] at t
  exact le_antisymm (hc c) t

include hc in
lemma root_bound [IsAlgClosed L] (q : Polynomial L) (hq : q ≠ 0) {x : M} {a : L} {δ : Γ}
    (hd : 0 < δ) (hlt : δ < 1) (hv : v (x - algebraMap L M a) = δ)
    {m : ℕ} (h : v (Polynomial.aeval x q) ≤ δ ^ m) :
    m ≤ q.rootMultiplicity a := by
  classical
  suffices H : ∀ s : Multiset L, v ((s.map (fun u => x - algebraMap L M u)).prod) = δ ^ s.count a by
    have eq := (IsAlgClosed.splits q).eq_prod_roots
    rw [eq,map_mul,Polynomial.aeval_C,map_mul,unit_const v hc q.leadingCoeff
      (Polynomial.leadingCoeff_ne_zero.mpr hq),one_mul,map_multiset_prod,Multiset.map_map] at h
    simp only [Function.comp_def,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at h
    rw [H,Polynomial.count_roots] at h
    exact (pow_le_pow_iff_right_of_lt_one₀ hd hlt).mp h
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,ih]
    by_cases e : b = a
    · subst b
      rw [hv, Multiset.count_cons_self, pow_succ']
    have hu := unit_const v hc (a-b) (sub_ne_zero.mpr (Ne.symm e))
    have hsub : v (x - algebraMap L M b) = 1 := by
      rw [show x - algebraMap L M b =
          (x - algebraMap L M a) + algebraMap L M (a-b) by rw [map_sub];ring,
        v.map_add_eq_of_lt_right (by rw [hv,hu]; exact hlt),hu]
    rw [hsub,one_mul,Multiset.count_cons_of_ne (Ne.symm e)]

include hc in
lemma leading_bound (p : MvPolynomial (Fin 2) L) {t y z : M} (ht : v t < 1)
    (hy : v (t*y) = 1) (hz : v (t*z) ≤ 1)
    (h : v (t ^ p.totalDegree * aeval ![y,z] p) ≤ v t) :
    v (Polynomial.aeval (z / y) (topPart p)) ≤ v t := by
  classical
  have hne : y ≠ 0 := by intro he; simp [he] at hy
  let d := p.totalDegree
  let a (e : Fin 2 →₀ ℕ) := t^d * (algebraMap L M (p.coeff e) * (y^(e 0) * z^(e 1)))
  have he : ∑ e ∈ p.support, a e = t^d * aeval ![y,z] p := by
    conv => rhs; arg 2; arg 2; rw [p.as_sum]
    simp only [map_sum,aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum,a]
  have he' : ∑ e ∈ p.support.filter (fun e => wt e = p.totalDegree), a e =
      (t*y)^d * Polynomial.aeval (z/y) (topPart p) := by
    simp only [topPart,map_sum,Finset.mul_sum,map_mul,Polynomial.aeval_C,
      map_pow,Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun e he => ?_
    have hd : d = e 0 + e 1 := (Finset.mem_filter.mp he).2.symm
    unfold a
    rw [hd,mul_pow,pow_add y,div_pow]
    field_simp
  have small : v (∑ e ∈ p.support.filter (fun e => ¬ wt e = p.totalDegree), a e) ≤ v t := by
    apply v.map_sum_le
    intro e he
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp he
    have hl := le_totalDegree hs
    rw [wt_eq] at hl
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show wt e + 1 ≤ d from lt_of_le_of_ne hl hn)
    have eq : a e = t * (t^b * (algebraMap L M (p.coeff e) * ((t*y)^(e 0) * (t*z)^(e 1)))) := by
      unfold a
      rw [hb,wt,pow_add,pow_succ,pow_add,mul_pow,mul_pow]; ring
    rw [eq,map_mul,map_mul,map_pow,map_mul,map_mul,map_pow,map_pow,hy,one_pow,one_mul]
    exact mul_le_of_le_one_right zero_le
      (mul_le_one' (pow_le_one₀ zero_le ht.le)
        (mul_le_one' (hc _) (pow_le_one₀ zero_le hz)))
  rw [← he, ← Finset.sum_filter_add_sum_filter_not _ (fun e => wt e = p.totalDegree),he'] at h
  generalize (∑ e ∈ p.support.filter (fun e => ¬ wt e = p.totalDegree), a e) = r at h small
  let b := (t*y)^d * Polynomial.aeval (z/y) (topPart p)
  have h' : v (b+r + -r) ≤ v t := le_trans (v.map_add _ _) (max_le h (by rwa [v.map_neg]))
  rw [add_neg_cancel_right] at h'
  unfold b at h'
  rwa [map_mul,map_pow,hy,one_pow,one_mul] at h'

end Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary
