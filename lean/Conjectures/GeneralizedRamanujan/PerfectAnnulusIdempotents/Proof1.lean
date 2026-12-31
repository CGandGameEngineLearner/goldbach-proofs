import Mathlib

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

def polish (x : R) : R := x^2 * (3 - 2*x)

theorem polish_error (x e : R) (he : IsIdempotentElem e) :
    polish x - e = (x-e)^2 * (3 - 2*x - 4*e) := by
  have h : e^2 = e := by rw [sq]; exact he
  unfold polish
  linear_combination (4*e + 1 - 6*x) * h

theorem polish_mem (S : Subring R) (x : R) (hx : x ∈ S) : polish x ∈ S := by
  unfold polish
  exact S.mul_mem (S.pow_mem hx _) (S.sub_mem (by simp) (S.mul_mem (by simp) hx))



theorem polish_contract (e : R) (he : IsIdempotentElem e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : R, ‖x-e‖ < δ → ‖polish x - e‖ ≤ 1/2 * ‖x-e‖ := by
  let f := fun x : R => ‖x-e‖ * ‖3 - 2*x - 4*e‖
  have h : Continuous f := by unfold f; fun_prop
  have hf : f e < 1/2 := by simp [f]
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt h continuous_const).mem_nhds hf)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hs : f x < 1/2 := hb (show x ∈ Metric.ball e δ by rwa [Metric.mem_ball,dist_eq_norm])
  rw [polish_error x e he,sq]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
    (by rw [mul_assoc,mul_comm ‖x-e‖]; exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)))
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

theorem relative_descent {I : Type} (S : I → Subring R)
    (hc : ∀ i, IsClosed (S i : Set R)) 
    (e : R) (hd : e ∈ closure (⋃ i, (S i : Set R))) (he : IsIdempotentElem e) : ∃ i, e ∈ S i := by
  obtain ⟨δ,hδ,h⟩ := polish_contract e he
  obtain ⟨x,hx,hdx⟩ := Metric.mem_closure_iff.mp hd δ hδ
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  rw [dist_comm,dist_eq_norm] at hdx
  have step (n : ℕ) : ∃ y ∈ S i, ‖y-e‖ < (1/2 : ℝ)^n * δ := by
    induction n with
    | zero => exact ⟨x,hi,by simpa using hdx⟩
    | succ n ih =>
      obtain ⟨y,hy,hye⟩ := ih
      have hle : (1/2 : ℝ)^n * δ ≤ δ :=
        mul_le_of_le_one_left hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
      refine ⟨polish y,polish_mem _ _ hy,?_⟩
      rw [pow_succ',mul_assoc]
      exact lt_of_le_of_lt (h y (lt_of_lt_of_le hye hle))
        (mul_lt_mul_of_pos_left hye (by norm_num))
  refine ⟨i,(hc i).closure_subset ?_⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨y,hy,he'⟩ := step n
  refine ⟨y,hy,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact lt_trans he' ((lt_div_iff₀ hδ).mp hn)
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
def gauss (p : K[X]) (n : ℕ) (r : ℝ) := gaussNorm v r p / r^n

theorem gauss_cont (p : K[X]) (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gauss v p n) (Set.Icc a b) := by
  have h : Continuous (fun r : ℝ => gaussNorm v r p) := by
    by_cases hs : p.support.Nonempty
    · simp only [gaussNorm,dite_eq_left hs]
      refine Continuous.finset_sup'_apply (f := fun i r => v (p.coeff i) * r ^ i) hs ?_
      intro i _
      fun_prop
    · simp only [gaussNorm,dite_eq_right hs]
      exact continuous_const
  exact h.continuousOn.div (continuous_id.pow n).continuousOn
    (fun _ hr => pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne')

theorem gauss_bound (p : K[X]) (n : ℕ) {a b r : ℝ} (ha : 0 < a)
    (hr : r ∈ Set.Icc a b) :
    gauss v p n r ≤ max (gauss v p n a) (gauss v p n b) := by
  have h := lt_of_lt_of_le ha hr.1
  have hb := lt_of_lt_of_le h hr.2
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v r p
  unfold gauss
  rw [hi,mul_div_assoc]
  rcases le_total n i with e|e
  · apply le_max_of_le_right
    apply le_trans _ (div_le_div_of_nonneg_right (le_gaussNorm v p hb.le i) (by positivity))
    rw [mul_div_assoc,div_eq_mul_inv,div_eq_mul_inv,← pow_sub₀ _ h.ne' e,← pow_sub₀ _ hb.ne' e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hr.2 _) (v.nonneg _)
  · apply le_max_of_le_left
    apply le_trans _ (div_le_div_of_nonneg_right (le_gaussNorm v p ha.le i) (by positivity))
    rw [mul_div_assoc,← inv_div,← inv_div (a^n),div_eq_mul_inv,div_eq_mul_inv,← pow_sub₀ _ h.ne' e,← pow_sub₀ _ ha.ne' e]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos ha (n-i)) (pow_le_pow_left₀ ha.le hr.1 _) |> fun u => by simpa only [one_div] using u) (v.nonneg _)
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem crossing (f g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (h : ∀ r ∈ Set.Icc a b, 1 ≤ max (f r) (g r))
    (he : 1/2 < max (f a) (f b)) (hk : 1/2 < max (g a) (g b)) :
    ∃ r ∈ Set.Icc a b, 1/4 ≤ f r * g r := by
  have pick (l : ℝ → ℝ) (hl : 1/2 < max (l a) (l b)) :
      ∃ x ∈ Set.Icc a b, 1/2 < l x := by
    rcases lt_max_iff.mp hl with k|k
    · exact ⟨a,⟨le_rfl,hab⟩,k⟩
    · exact ⟨b,⟨hab,le_rfl⟩,k⟩
  obtain ⟨x,hx,fx⟩ := pick f he
  obtain ⟨y,hy,gy⟩ := pick g hk
  by_cases ex : f x ≤ g x
  · exact ⟨x,hx,by nlinarith⟩
  by_cases ey : g y ≤ f y
  · exact ⟨y,hy,by nlinarith⟩
  obtain ⟨r,hr,eq⟩ := isPreconnected_Icc.intermediate_value₂ hy hx hf hg
    (le_of_not_ge ey) (le_of_not_ge ex)
  have hr' := h r hr
  rw [eq,max_self] at hr'
  exact ⟨r,hr,by rw [eq]; nlinarith⟩

theorem gauss_mul (p q : K[X]) (n : ℕ) (hv : IsNonarchimedean v) {r : ℝ} (hr : 0 < r) :
    gauss v (p*q) (n+n) r = gauss v p n r * gauss v q n r := by
  rw [gauss,gauss,gauss,gaussNorm_mul hv hr,pow_add,div_mul_div_comm]



def boundary (a b : ℝ) (p : K[X]) (n : ℕ) := max (gauss v p n a) (gauss v p n b)

theorem defect (hv : IsNonarchimedean v) (p : K[X]) (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 1/2 < boundary v a b p n) (hy : 1/2 < boundary v a b (X^n-p) n) :
    1/4 ≤ boundary v a b (p*(X^n-p)) (n+n) := by
  have h (r : ℝ) (hr : r ∈ Set.Icc a b) :
      1 ≤ max (gauss v p n r) (gauss v (X^n-p) n r) := by
    have hp := lt_of_lt_of_le ha hr.1
    have e := isNonarchimedean_gaussNorm v hv hp.le p (X^n-p)
    rw [add_sub_cancel, X_pow_eq_monomial,gaussNorm_monomial,map_one,one_mul] at e
    unfold gauss
    rw [max_div_div_right (by positivity : 0 ≤ r^n),le_div_iff₀ (by positivity),one_mul]
    simpa only [X_pow_eq_monomial] using e
  obtain ⟨r,hr,he⟩ := crossing _ _ hab (gauss_cont v _ n ha) (gauss_cont v _ n ha) h hx hy
  rw [← gauss_mul v p _ n hv (lt_of_lt_of_le ha hr.1)] at he
  exact he.trans (gauss_bound v _ _ ha hr)
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

structure Chart (K R : Type) [Field K] [NormedCommRing R] where
  value : AbsoluteValue K ℝ
  ultrametric : IsNonarchimedean value
  a : ℝ
  b : ℝ
  pos : 0 < a
  ordered : a ≤ b
  j : K[X] →+* R
  u : Rˣ
  coord : j X = u.val
  norm : ∀ (p : K[X]) (n : ℕ),
    ‖j p * (u⁻¹).val ^ n‖ = boundary value a b p n

namespace Chart
variable (C : Chart K R)
def eval (p : K[X]) (n : ℕ) : R := C.j p * (C.u⁻¹).val ^ n

theorem complement (p : K[X]) (n : ℕ) :
    C.eval (X^n - p) n = 1 - C.eval p n := by
  unfold eval
  rw [map_sub,map_pow,C.coord,sub_mul,← mul_pow,Units.mul_inv,one_pow]

theorem product (p q : K[X]) (n : ℕ) :
    C.eval (p*q) (n+n) = C.eval p n * C.eval q n := by
  unfold eval
  rw [map_mul,pow_add,mul_mul_mul_comm]

theorem gap (p : K[X]) (n : ℕ)
    (hx : 1/2 < ‖C.eval p n‖) (hy : 1/2 < ‖1 - C.eval p n‖) :
    1/4 ≤ ‖C.eval p n * (1 - C.eval p n)‖ := by
  rw [← C.complement,← C.product] 
  rw [← C.complement] at hy
  simp only [eval,C.norm] at hx hy ⊢
  exact defect C.value C.ultrametric p n C.pos C.ordered hx hy
end Chart
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem idempotent_norm {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    1 ≤ ‖e‖ := by
  have h := norm_mul_le e e
  rw [show e*e=e from he] at h
  nlinarith [norm_pos_iff.mpr hne]

theorem Chart.trivial (C : Chart K R) (e : R) (he : IsIdempotentElem e)
    (hd : e ∈ closure {x : R | ∃ p n, C.eval p n = x}) : e = 0 ∨ e = 1 := by
  by_contra! h
  have h₁ := idempotent_norm he h.1
  have h₂ := idempotent_norm he.one_sub (sub_ne_zero.mpr (Ne.symm h.2))
  let U := {x : R | 1/2 < ‖x‖} ∩ {x : R | 1/2 < ‖1-x‖} ∩
    {x : R | ‖x*(1-x)‖ < 1/4}
  have ho : IsOpen U :=
    ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)
  have hu : e ∈ U := by
    refine ⟨⟨by change 1/2 < ‖e‖; linarith, by change 1/2 < ‖1-e‖; linarith⟩, ?_⟩
    change ‖e*(1-e)‖ < 1/4
    rw [mul_sub,mul_one,show e*e=e from he,sub_self,norm_zero]
    norm_num
  obtain ⟨x,⟨⟨hx,hy⟩,hz⟩,p,n,rfl⟩ := mem_closure_iff.mp hd U ho hu
  exact not_le.mpr hz (C.gap p n hx hy)
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
