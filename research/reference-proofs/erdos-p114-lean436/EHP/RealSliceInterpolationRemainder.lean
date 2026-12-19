module

public import EHP.IntervalRolle
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section

open Finset Polynomial Set

namespace EHP

private theorem root_count_ge_card (p : ℝ[X]) (hp : p≠0) (S : Set ℝ) (s : Finset ℝ)
    (hs : ∀ x∈s, x∈S ∧ p.eval x=0) : s.card≤realRootCountIn p S := by
  classical
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hs x hx).2),
    (hs x hx).1⟩

private theorem root_of_count_pos (p : ℝ[X]) (S : Set ℝ) (h : 0<realRootCountIn p S) :
    ∃ y∈S, p.eval y=0 := by
  classical
  unfold realRootCountIn at h
  obtain ⟨y,hy⟩ := Finset.card_pos.mp h
  obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hy
  exact ⟨y,hs,isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)⟩

/-- The interpolating error polynomial has one more zero than the nodal
polynomial. Iterated Rolle gives the exact remainder at an arbitrary point. -/
theorem real_polynomial_interpolation_remainder (p : ℝ[X]) (t : Finset ℝ)
    (a b x : ℝ) (hx : x∈Icc a b) (ht : ∀ y∈t, y∈Icc a b)
    (hz : ∀ y∈t, p.eval y=0) :
    ∃ y∈Icc a b, (t.card.factorial:ℝ)*p.eval x =
      (∏ v∈t, (x-v))*(derivative^[t.card] p).eval y := by
  classical
  let W : ℝ[X] := ∏ v∈t, (X-C v)
  have hWeval (u : ℝ) : W.eval u=∏ v∈t, (u-v) := by simp only [W,eval_prod,eval_sub,eval_X,eval_C]
  have hWzero {u : ℝ} (hu : u∈t) : W.eval u=0 := by
    rw [hWeval]
    exact Finset.prod_eq_zero hu (sub_self u)
  by_cases hin : x∈t
  · refine ⟨x,hx,?_⟩
    rw [hz x hin,←hWeval,hWzero hin,mul_zero,zero_mul]
  have hn : W.natDegree=t.card := natDegree_finsetProd_X_sub_C_eq_card t id
  have hm : W.Monic := monic_prod_X_sub_C id t
  have hW : (derivative^[t.card] W)=C (t.card.factorial:ℝ) := by
    have hdeg := natDegree_iterate_derivative W t.card
    rw [hn,Nat.sub_self] at hdeg
    have htop : W.coeff t.card=1 := hn ▸ hm.coeff_natDegree
    have hz₀ : (derivative^[t.card] W).coeff 0=(t.card.factorial:ℝ) := by
      rw [coeff_iterate_derivative,zero_add,Nat.descFactorial_self,htop,nsmul_eq_mul,mul_one]
    exact (eq_C_of_natDegree_le_zero hdeg).trans (congrArg C hz₀)
  have hWx : W.eval x≠0 := by
    rw [hWeval,Finset.prod_ne_zero_iff]
    intro v hv
    exact sub_ne_zero.mpr (fun e => hin (e ▸ hv))
  let c := p.eval x / W.eval x
  let Q := p-C c*W
  have hQc : c*W.eval x=p.eval x := div_mul_cancel₀ _ hWx
  have hQx : Q.eval x=0 := by simp only [Q,eval_sub,eval_mul,eval_C,hQc,sub_self]
  have hQy {v : ℝ} (hv : v∈t) : Q.eval v=0 := by simp [Q,hz v hv,hWzero hv]
  have hvan : ∃ y∈Icc a b, (derivative^[t.card] Q).eval y=0 := by
    by_cases hQ : Q=0
    · exact ⟨x,hx,by simp [hQ]⟩
    have hnodes : (insert x t).card≤realRootCountIn Q (Icc a b) := by
      apply root_count_ge_card Q hQ
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact ⟨hx,hQx⟩
      · exact ⟨ht v hv,hQy hv⟩
    have hnQ : t.card+1≤realRootCountIn Q (Icc a b) := by
      simpa only [Finset.card_insert_of_notMem hin] using hnodes
    have hr := real_root_count_in_le_iterated_derivative Q (Icc a b) ordConnected_Icc t.card
    have hpos : 0<realRootCountIn (derivative^[t.card] Q) (Icc a b) := by omega
    exact root_of_count_pos _ _ hpos
  obtain ⟨y,hy,hd⟩ := hvan
  simp only [Q,iterate_derivative_sub,iterate_derivative_C_mul,hW,eval_sub,eval_mul,eval_C] at hd
  refine ⟨y,hy,?_⟩
  rw [←hWeval,←hQc,sub_eq_zero.mp hd]
  ring

/-- Pointwise error for a polynomial with prescribed distinct zeros in
the closed interval. Endpoints and points coinciding with nodes are included. -/
theorem real_polynomial_interpolation_bound (p : ℝ[X]) (t : Finset ℝ)
    (a b x M : ℝ) (hx : x∈Icc a b) (ht : ∀ y∈t, y∈Icc a b)
    (hz : ∀ y∈t, p.eval y=0) (hM : ∀ y∈Icc a b, |(derivative^[t.card] p).eval y|≤M) :
    |p.eval x| ≤ (∏ v∈t, |x-v|)/(t.card.factorial:ℝ)*M := by
  obtain ⟨y,hy,he⟩ := real_polynomial_interpolation_remainder p t a b x hx ht hz
  have he' := congrArg abs he
  have hfac : (0:ℝ)<t.card.factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [abs_mul,abs_of_pos hfac,Finset.abs_prod] at he'
  apply (le_of_mul_le_mul_left _ hfac)
  calc
    _ = _ := he'
    _ ≤ (∏ v∈t, |x-v|)*M := mul_le_mul_of_nonneg_left (hM y hy) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = (t.card.factorial:ℝ)*((∏ v∈t, |x-v|)/(t.card.factorial:ℝ)*M) := by field_simp

end EHP
