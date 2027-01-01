import Gauss178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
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
#print axioms crossing
#print axioms gauss_mul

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
#print axioms defect
