import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S2

-- WalshJoin17
section
noncomputable section
open Finset Filter Topology
namespace FlipHarm.Walsh

abbrev Cube (n : ℕ) := Fin n → Bool
def bit (b : Bool) : ℝ := if b then -1 else 1
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, bit (x i)
def rho {n : ℕ} (x y : Cube n) : ℝ := (∑ i, bit (x i) * bit (y i)) / (n:ℝ)
def noise {n : ℕ} (t : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, (1 + t * bit (x i) * bit (y i))
def law {n : ℕ} (t : ℝ) (x y : Cube n) : ℝ :=
  noise t x y / (Fintype.card (Cube n) : ℝ)^2
variable {n : ℕ}
theorem noise_expand (t : ℝ) (x y : Cube n) :
    noise t x y = ∑ S : Finset (Fin n), t^S.card * chi S x * chi S y := by
  unfold noise chi
  rw [prod_one_add]
  simp only [powerset_univ,prod_mul_distrib,prod_const]
theorem chi_neg (S : Finset (Fin n)) (x : Cube n) :
    chi S (fun i => !(x i)) = (-1:ℝ)^S.card * chi S x := by
  have hb (b : Bool) : bit (!b) = -1 * bit b := by cases b <;> norm_num [bit]
  simp only [chi,hb,prod_mul_distrib,prod_const]
theorem law_nonneg {t : ℝ} (ht : |t| ≤ 1) (x y : Cube n) : 0 ≤ law t x y := by
  unfold law noise
  refine div_nonneg (prod_nonneg fun i _ => ?_) (sq_nonneg _)
  cases x i <;> cases y i <;> norm_num [bit] <;> linarith [abs_le.mp ht]
lemma card_real (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 2^n := by
  simp [Cube]
theorem law_one (x y : Cube n) :
    law 1 x y = if x=y then 1 / (Fintype.card (Cube n) : ℝ) else 0 := by
  unfold law noise
  by_cases he : x = y
  · subst y
    have hh (b : Bool) : 1 + 1 * bit b * bit b = 2 := by cases b <;> norm_num [bit]
    simp only [hh,prod_const,card_univ,Fintype.card_fin,ite_true,card_real]
    field_simp
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hz : 1+1*bit (x i)*bit (y i)=0 := by
      revert hi
      cases x i <;> cases y i <;> norm_num [bit]
    rw [prod_eq_zero (mem_univ i) hz,zero_div]
lemma law_prod (t : ℝ) (f : Fin n → Bool → Bool → ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * ∏ i, f i (x i) (y i) =
    ∏ i, ((∑ a : Bool, ∑ b : Bool, (1 + t*bit a*bit b) * f i a b)/4) := by
  let g (i : Fin n) (a b : Bool) := (1+t*bit a*bit b) * f i a b
  have hu (x : Cube n) : (∑ y : Cube n, ∏ i, g i (x i) (y i)) =
      ∏ i, ∑ b : Bool, g i (x i) b := (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
        (fun i b => g i (x i) b)).symm
  have hv := Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i a => ∑ b : Bool, g i a b)
  simp only [law,noise,card_real,div_mul_eq_mul_div,← prod_mul_distrib,← sum_div]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  simp only [g] at hu hv
  simp_rw [hu]
  rw [← hv,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num
theorem law_sum (n : ℕ) (t : ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y = 1 := by
  have he : ((∑ a : Bool, ∑ b : Bool, (1+t*bit a*bit b))/4) = 1 := by
    simp only [Fintype.sum_bool,bit,Bool.false_eq_true,↓reduceIte];ring
  simpa only [he,prod_const_one,mul_one] using law_prod (n:=n) t (fun _ _ _ => 1)
lemma law_bit (t : ℝ) (i : Fin n) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * (bit (x i) * bit (y i)) = t := by
  let f (j : Fin n) (a b : Bool) := if i=j then bit a * bit b else 1
  have he (j : Fin n) : ((∑ a : Bool, ∑ b : Bool,
      (1+t*bit a*bit b)*f j a b)/4) = if i=j then t else 1 := by
    by_cases h : i=j <;> simp [f,h,bit] <;> ring
  have hp (x y : Cube n) : (∏ j, f j (x j) (y j)) = bit (x i)*bit (y i) :=
    Fintype.prod_ite_eq i (fun j => bit (x j)*bit (y j))
  simpa only [he,hp,Fintype.prod_ite_eq] using law_prod t f
theorem law_mean (hn : 0<n) (t : ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * rho x y = t := by
  simp only [rho,← mul_div_assoc,mul_sum,← sum_div]
  rw [show (∑ x : Cube n, ∑ y : Cube n, ∑ i, law t x y*(bit (x i)*bit (y i))) =
    ∑ i, ∑ x : Cube n, ∑ y : Cube n, law t x y*(bit (x i)*bit (y i)) by
      simp_rw [sum_comm (s:=(univ : Finset (Cube n))) (t:=(univ : Finset (Fin n)))]]
  simp only [law_bit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
lemma law_two (t : ℝ) (i k : Fin n) :
    ∑ x : Cube n, ∑ y : Cube n,
      law t x y * ((bit (x i) * bit (y i)) * (bit (x k) * bit (y k))) =
        if i=k then 1 else t^2 := by
  by_cases hik : i = k
  · subst k
    have hb (a b : Bool) : bit a * bit b * (bit a * bit b) = 1 := by
      cases a <;> cases b <;> norm_num [bit]
    simp only [hb,mul_one,law_sum,ite_true]
  let f (j : Fin n) (a b : Bool) :=
    (if i=j then bit a * bit b else 1) * (if k=j then bit a * bit b else 1)
  have he (j : Fin n) : ((∑ a : Bool, ∑ b : Bool,
      (1+t*bit a*bit b)*f j a b)/4) = (if i=j then t else 1)*(if k=j then t else 1) := by
    by_cases h : i=j
    · subst j; simp [f,Ne.symm hik,bit];ring
    by_cases g : k=j <;> simp [f,h,g,bit] <;> ring
  have hp (x y : Cube n) : (∏ j, f j (x j) (y j)) =
      bit (x i)*bit (y i)*(bit (x k)*bit (y k)) := by
    unfold f
    rw [prod_mul_distrib,Fintype.prod_ite_eq,Fintype.prod_ite_eq]
  have hh := law_prod t f
  simp only [hp,he] at hh
  rw [prod_mul_distrib,Fintype.prod_ite_eq,Fintype.prod_ite_eq] at hh
  rw [ite_eq_right hik,sq,hh]
lemma law_square (t : ℝ) (n : ℕ) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * rho x y ^ 2 =
      ((n:ℝ)*(1-t^2)+(n:ℝ)^2*t^2)/(n:ℝ)^2 := by
  have h (i : Fin n) : (∑ k : Fin n, if i=k then (1:ℝ) else t^2) = 1-t^2+n*t^2 := by
    have he (k : Fin n) : (if i=k then (1:ℝ) else t^2) =
        (if i=k then 1-t^2 else 0) + t^2 := by split <;> ring
    simp only [he,sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  have hs (x y : Cube n) :
      law t x y * rho x y ^ 2 =
        (∑ i, ∑ k, law t x y * ((bit (x i) * bit (y i)) * (bit (x k) * bit (y k))))/(n:ℝ)^2 := by
    rw [rho,div_pow,← mul_div_assoc,sq,sum_mul]
    simp_rw [mul_sum]
  simp only [hs,← sum_div]
  simp_rw [sum_comm (s:=(univ : Finset (Cube n))) (t:=(univ : Finset (Fin n)))]
  simp only [law_two,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
lemma law_var_eq (hn : 0 < n) (t : ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * (rho x y-t)^2 = (1-t^2)/(n:ℝ) := by
  have he (x y : Cube n) : law t x y * (rho x y-t)^2 =
      law t x y * rho x y^2 - 2*t*(law t x y * rho x y) + law t x y*t^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,law_sum,law_mean hn,
    law_square]
  field_simp
  ring
theorem law_var (hn : 0<n) {t : ℝ} (_ht : |t| ≤ 1) :
    ∑ x : Cube n, ∑ y : Cube n, law t x y * (rho x y-t)^2 ≤ 1/(n:ℝ) := by
  rw [law_var_eq hn]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
lemma rho_abs (x y : Cube n) : |rho x y| ≤ 1 := by
  by_cases hn : n=0
  · subst n; simp [rho]
  rw [rho,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ (by positivity),one_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh (a b : Bool) : |bit a*bit b| = 1 := by cases a <;> cases b <;> norm_num [bit]
  simp [hh]
lemma law_error (hn : 0 < n) {t : ℝ} (ht : |t| ≤ 1) {f : ℝ → ℝ} {ε C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ z ∈ Set.Icc (-1:ℝ) 1, |f z - f t| ≤ ε+C*(z-t)^2) :
    |(∑ x : Cube n, ∑ y : Cube n, law t x y * f (rho x y)) - f t| ≤ ε+C/(n:ℝ) := by
  have hh : (∑ x : Cube n, ∑ y : Cube n, law t x y * f (rho x y)) - f t =
      ∑ x : Cube n, ∑ y : Cube n, law t x y * (f (rho x y) - f t) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,law_sum,one_mul]
  rw [hh]
  calc
    _ ≤ ∑ x : Cube n, ∑ y : Cube n,
        (law t x y * ε + C*(law t x y * (rho x y-t)^2)) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_))
      rw [abs_mul,abs_of_nonneg (law_nonneg ht x y)]
      exact (mul_le_mul_of_nonneg_left (hf _ (abs_le.mp (rho_abs x y))) (law_nonneg ht x y)).trans
        (le_of_eq (by ring))
    _ ≤ _ := by
      simp only [sum_add_distrib,← sum_mul,← mul_sum,law_sum,one_mul]
      simpa only [mul_one_div] using add_le_add_right (mul_le_mul_of_nonneg_left (law_var hn ht) hc) ε
theorem law_tendsto {t : ℝ} (ht : |t| ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1:ℝ) 1)) :
    Tendsto (fun n : ℕ => ∑ x : Cube n, ∑ y : Cube n, law t x y * f (rho x y))
      atTop (𝓝 (f t)) := by
  have hm : t ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp ht
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb t hm)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.continuousWithinAt_iff.mp (hf t hm) (ε/2) (half_pos he)
  let C := 2*B/δ^2
  have hc : 0 ≤ C := by unfold C;positivity
  have hh (z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) 1) : |f z - f t| ≤ ε/2+C*(z-t)^2 := by
    by_cases hi : dist z t < δ
    · rw [← Real.dist_eq]
      exact (hu hz hi).le.trans (le_add_of_nonneg_right (by positivity))
    have h : δ ≤ |z-t| := by rw [← Real.dist_eq];exact le_of_not_gt hi
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) hc
    rw [sq_abs,show C*δ^2=2*B by unfold C;field_simp] at hv
    have hz' := hb z hz
    have ht' := hb t hm
    rw [Real.norm_eq_abs] at hz' ht'
    linarith [abs_sub (f z) (f t)]
  have hlim : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (half_pos he))] with n hn hs
  rw [Real.dist_eq]
  exact (law_error hn ht hc hh).trans_lt (by change C/(n:ℝ) < ε/2 at hs;linarith)
end FlipHarm.Walsh
end
noncomputable section
open Real Finset Filter
open scoped Topology
namespace FlipHarm.Walsh

def poly {ι : Type*} [Fintype ι] (d : ι → ℕ) (f : ι → ℝ) (t : ℝ) := ∑ i, t^(d i) * f i
lemma left_cost {ι : Type*} [Fintype ι] (d : ι → ℕ) (g : ι → ℝ)
    (hg : ∀ x : ℝ, 0 < x → x < 1 → poly d g 1-poly d g x ≤ 2*(1-x)) :
    ∑ i, (d i:ℝ)*g i ≤ 2 := by
  have h : HasDerivAt (poly d g) (∑ i, (d i:ℝ)*g i) 1 := by
    apply HasDerivAt.fun_sum (A:=fun i (t:ℝ) => t^(d i)*g i) (A':=fun i => (d i:ℝ)*g i)
    intro i _
    simpa only [one_pow,mul_one,Pi.pow_apply,id_eq] using
      (((hasDerivAt_id' (1:ℝ)).pow (d i)).mul_const (g i))
  apply le_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx h0
  have h1 : x < 1 := hx
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr h1)]
  linarith only [hg x h0 h1]
lemma trace_cost {ι : Type*} [Fintype ι] (d : ι → ℕ) (f g h : ι → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, h i^2 ≤ f i*g i) (hp : poly d f 1 ≤ 2*D^2)
    (hl : ∀ x : ℝ, 0 < x → x < 1 → poly d g 1-poly d g x ≤ 2*(1-x)) :
    ∑ i, √(d i:ℝ)*|h i| ≤ 2*D := by
  have h1 : ∑ i, f i ≤ 2*D^2 := by simpa only [poly,one_pow,one_mul] using hp
  have h2 := left_cost d g hl
  have ht (i : ι) : 0 ≤ (d i:ℝ)*g i := mul_nonneg (Nat.cast_nonneg _) (hg i)
  apply le_trans (b:=∑ i, √(f i)*√((d i:ℝ)*g i))
  · refine sum_le_sum fun i _ => ?_
    rw [← sqrt_mul (hf i)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity),sq_abs,mul_left_comm (f i)]
    exact mul_le_mul_of_nonneg_left (hh i) (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hD)
  apply (sum_mul_sq_le_sq_mul_sq univ (fun i => √(f i)) (fun i => √((d i:ℝ)*g i))).trans
  simp_rw [sq_sqrt (hf _),sq_sqrt (ht _)]
  exact (mul_le_mul h1 h2 (sum_nonneg fun i _ => ht i) (by positivity)).trans_eq (by ring)
end FlipHarm.Walsh
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def point {n : ℕ} (x : Cube n) : Space n := WithLp.toLp 2 (fun i => bit (x i) / √(n:ℝ))
variable {n : ℕ}
lemma point_inner (x y : Cube n) : ⟪point x,point y⟫ = rho x y := by
  rw [PiLp.inner_apply,rho,sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  change ⟪bit (x i) / √(n:ℝ),bit (y i) / √(n:ℝ)⟫ = _
  rw [Real.inner_apply,div_mul_div_comm,← sq,Real.sq_sqrt (by positivity)]
lemma point_norm (hn : 0 < n) (x : Cube n) : ‖point x‖ = 1 := by
  have hb (b : Bool) : bit b * bit b = 1 := by cases b <;> norm_num [bit]
  have he : ‖point x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,point_inner,rho]
    simp only [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact div_self (by positivity)
  nlinarith only [he,norm_nonneg (point x)]
lemma point_neg (x : Cube n) : point (fun i => !(x i)) = - point x := by
  ext i
  change bit (!(x i)) / √(n:ℝ) = -(bit (x i) / √(n:ℝ))
  cases x i <;> simp [bit,neg_div]
lemma point_rho (hn : 0 < n) (x y : Cube n) : |rho x y| ≤ 1 := by
  rw [← point_inner]
  simpa only [point_norm hn,one_mul] using abs_real_inner_le_norm (point x) (point y)
structure Test (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bounded : ∃ C, ∀ t, |f t| ≤ C
theorem clip_test (r : ℝ) : Test (clip r) :=
  ⟨by unfold clip; fun_prop,|r|,fun t => clip_le_left r t⟩
def kernel (f g : ℝ → ℝ) (t : ℝ) :=
  ∫ v : V, f v.1 * g (rot (arccos t) v).1 ∂G
variable {f g : ℝ → ℝ}
theorem kernel_cont (hf : Test f) (hg : Test g) : Continuous (kernel f g) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  have h₁ := hf.cont
  have h₂ := hg.cont
  unfold kernel
  refine continuous_of_dominated (fun t => by unfold rot; fun_prop) ?_
    (integrable_const (A*B)) ?_
  · intro t
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hA 0))
  · filter_upwards with v
    unfold rot
    fun_prop
theorem kernel_rotate (hf : Test f) (hg : Test g) (φ : ℝ) :
    kernel f g (cos φ) = ∫ v : V, f v.1 * g (rot φ v).1 ∂G := by
  have hc := Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)
  have hs : sin (arccos (cos φ)) ^ 2 = sin φ ^ 2 := by
    rw [sin_sq, hc, sin_sq]
  unfold kernel
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · simp only [rot,hc,h]
  have hr : MeasurePreserving (fun u => -u) gauss gauss :=
    ⟨by fun_prop,by rw [gauss,gaussianReal_map_neg,neg_zero]⟩
  have h₁ := hf.cont
  have h₂ := hg.cont
  rw [← int_map ((MeasurePreserving.id gauss).prod hr)
    (fun v : V => f v.1 * g (rot φ v).1) (by unfold rot; fun_prop)]
  apply integral_congr_ae
  filter_upwards with v
  change _ = f v.1 * g (rot φ (v.1,-v.2)).1
  simp only [rot,hc,h,neg_mul,mul_neg]
def eval (x : Cube n) (w : Space n) := ⟪w,point x⟫
abbrev gaussian (n : ℕ) := ShortGaussian.law (Space n)
lemma kernel_joint (hn : 0 < n) (hf : Test f) (hg : Test g) (x y : Cube n) :
    kernel f g (rho x y) = ∫ w, f (eval x w) * g (eval y w) ∂gaussian n := by
  obtain ⟨hl,hr⟩ := abs_le.mp (point_rho hn x y)
  have hm : MeasurePreserving (fun w => (eval x w,eval y w))
      (gaussian n) (Conjectures.Bsd.SeedTests.Window.pair (arccos (rho x y))) :=
    ⟨by unfold eval; fun_prop,ShortGaussian.joint (point_norm hn x) (point_norm hn y)
      ((point_inner x y).trans (Real.cos_arccos hl hr).symm)⟩
  let F (v : V) := f v.1 * g v.2
  have h₁ := hf.cont
  have h₂ := hg.cont
  have hF : Continuous F := by unfold F; fun_prop
  have hpair : MeasurePreserving (pairAt (arccos (rho x y))) G (Conjectures.Bsd.SeedTests.Window.pair (arccos (rho x y))) :=
    ⟨by unfold pairAt; fun_prop,rfl⟩
  exact (int_map hpair F hF.aestronglyMeasurable).trans
    (int_map hm F hF.aestronglyMeasurable).symm
end FlipHarm.Walsh
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh

variable {n : ℕ} {f g : ℝ → ℝ}
theorem int_eval (hf : Test f) (hg : Test g) (x y : Cube n) :
    Integrable (fun w => f (eval x w) * g (eval y w)) (gaussian n) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  have h₁ := hf.cont
  have h₂ := hg.cont
  refine intable_c (by unfold eval; fun_prop) (A*B) ?_
  intro w
  rw [abs_mul]
  exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hA 0))
lemma diagonal (hn : 0 < n) (hf : Test f) (x : Cube n) :
    kernel f f 1 = ∫ w, f (eval x w) * f (eval x w) ∂gaussian n := by
  have h : rho x x = 1 := by
    rw [← point_inner,real_inner_self_eq_norm_sq,point_norm hn,one_pow]
  rw [← h,kernel_joint hn hf hf]
lemma diagonal_bound (hn : 0 < n) (hf : Test f) {D : ℝ} (hD : ∀ t, |f t| ≤ D*|t|) :
    kernel f f 1 ≤ 2*D^2 := by
  let x : Cube n := fun _ => false
  have hix : Integrable (fun w => eval x w ^ 2) (gaussian n) :=
    (ShortGaussian.projection (point_norm hn x)).integrable_comp_of_integrable gauss_intable_sq
  rw [diagonal hn hf x]
  calc
    _ ≤ ∫ w, D^2 * (eval x w)^2 ∂gaussian n := by
      apply integral_mono (int_eval hf hf x x) (hix.const_mul _)
      intro w
      change f (eval x w) * f (eval x w) ≤ D^2 * (eval x w)^2
      rw [← sq,← sq_abs,← mul_pow,← sq_abs (D*eval x w),abs_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hD _).trans
        (mul_le_mul_of_nonneg_right (le_abs_self D) (abs_nonneg _))) _
    _ = 2*D^2 := by
      rw [integral_const_mul]
      unfold eval gaussian
      rw [ShortGaussian.second (point_norm hn x),mul_comm]
lemma all_second (u : Space n) :
    (∫ w, ⟪w,u⟫ ^ 2 ∂gaussian n) = 2 * ‖u‖ ^ 2 ∧
     Integrable (fun w => ⟪w,u⟫ ^ 2) (gaussian n) := by
  by_cases hu : u = 0
  · simp [hu]
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu
  have hu' : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have he (w : Space n) : ⟪w,u⟫ ^ 2 = ‖u‖ ^ 2 * ⟪w,v⟫ ^ 2 := by
    rw [← mul_pow,← real_inner_smul_right,hu']
  simp_rw [he]
  constructor
  · rw [integral_const_mul,ShortGaussian.second hv,mul_comm]
  · exact ((ShortGaussian.projection hv).integrable_comp_of_integrable gauss_intable_sq).const_mul _
theorem kernel_dirichlet (hn : 0 < n) (r : ℝ) (x y : Cube n) :
    kernel (clip r) (clip r) 1 - kernel (clip r) (clip r) (rho x y) ≤ 2*(1-rho x y) := by
  have hc := clip_test r
  have hxx := int_eval hc hc x x
  have hyy := int_eval hc hc y y
  have hxy := int_eval hc hc x y
  have hx := diagonal hn hc x
  have hy := diagonal hn hc y
  have hz := kernel_joint hn hc hc x y
  obtain ⟨hh,hint⟩ := all_second (point x - point y)
  have h :
      (∫ w, clip r (eval x w)*clip r (eval x w) + clip r (eval y w)*clip r (eval y w)
        - 2 * (clip r (eval x w)*clip r (eval y w)) ∂gaussian n) ≤
        ∫ w, ⟪w,point x - point y⟫ ^ 2 ∂gaussian n := by
    apply integral_mono ((hxx.add hyy).sub (hxy.const_mul _)) hint
    intro w
    dsimp
    rw [inner_sub_right]
    have h' := pow_le_pow_left₀ (abs_nonneg _) (clip_sub_le r (eval x w) (eval y w)) 2
    rw [sq_abs,sq_abs] at h'
    unfold eval at *
    linarith only [h']
  rw [integral_sub (hxx.fun_add hyy) (hxy.const_mul _),integral_add hxx hyy,integral_const_mul,
      ← hx,← hy,← hz,hh,norm_sub_sq_real,point_norm hn,point_norm hn,point_inner] at h
  linarith only [h]
end FlipHarm.Walsh
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh

variable {n : ℕ} {f g : ℝ → ℝ}
def factor (f : ℝ → ℝ) (S : Finset (Fin n)) (w : Space n) :=
  ∑ x : Cube n, chi S x * f (eval x w)
def spec (f g : ℝ → ℝ) (S : Finset (Fin n)) :=
  (∫ w, factor f S w * factor g S w ∂gaussian n) / (Fintype.card (Cube n) : ℝ)^2
lemma factor_exp (f g : ℝ → ℝ) (S : Finset (Fin n)) (w : Space n) :
    factor f S w * factor g S w =
      ∑ x : Cube n, ∑ y : Cube n, (chi S x * chi S y) * (f (eval x w) * g (eval y w)) := by
  unfold factor
  rw [sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  ring
lemma factor_int (hf : Test f) (hg : Test g) (S : Finset (Fin n)) :
    Integrable (fun w => factor f S w * factor g S w) (gaussian n) := by
  simp_rw [factor_exp]
  exact integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun y _ => (int_eval hf hg x y).const_mul _
theorem spec_nonneg (f : ℝ → ℝ) (S : Finset (Fin n)) : 0 ≤ spec f f S := by
  unfold spec
  exact div_nonneg (integral_nonneg fun w => mul_self_nonneg _) (sq_nonneg _)
theorem spec_cauchy (hf : Test f) (hg : Test g) (S : Finset (Fin n)) :
    spec f g S ^ 2 ≤ spec f f S * spec g g S := by
  have h (r : ℝ) : 0 ≤ spec f f S * (r*r) + (2 * spec f g S)*r + spec g g S := by
    let a := factor f S
    let b := factor g S
    have hi : 0 ≤ ∫ w, (r * a w + b w)^2 ∂gaussian n :=
      integral_nonneg fun w => sq_nonneg _
    have he (w : Space n) :
        (r * a w + b w)^2 = (r*r)*(a w * a w) + (2*r)*(a w * b w) + b w*b w := by ring
    simp_rw [he] at hi
    unfold a b at hi
    rw [integral_add (((factor_int hf hf S).const_mul _).fun_add ((factor_int hf hg S).const_mul _))
      (factor_int hg hg S),integral_add ((factor_int hf hf S).const_mul _)
      ((factor_int hf hg S).const_mul _),integral_const_mul,integral_const_mul] at hi
    unfold spec
    convert div_nonneg hi (sq_nonneg (Fintype.card (Cube n):ℝ)) using 1
    ring
  have ht := discrim_le_zero h
  unfold discrim at ht
  linarith only [ht]
theorem spec_even (f : ℝ → ℝ) (r : ℝ) (S : Finset (Fin n)) (he : Even S.card) :
    spec f (clip r) S = 0 := by
  let flip : Equiv.Perm (Cube n) :=
    ⟨fun x i => !(x i), fun x i => !(x i),by intro x;ext i;simp,by intro x;ext i;simp⟩
  have hz (w : Space n) : factor (clip r) S w = 0 := by
    let A (x : Cube n) := chi S x * clip r (eval x w)
    have ha (x : Cube n) : A (flip x) = -A x := by
      change chi S (fun i => !(x i)) * clip r (eval (fun i => !(x i)) w) = _
      rw [chi_neg,he.neg_one_pow,one_mul,eval,point_neg,inner_neg_right]
      have hn (t : ℝ) : clip r (-t) = -clip r t := by
        rw [clip,clip,sub_neg_eq_add,← sub_eq_add_neg]
        ring
      rw [hn,mul_neg]
      rfl
    have ht := Equiv.sum_comp flip A
    simp_rw [ha,sum_neg_distrib] at ht
    change ∑ x, A x = 0
    linarith only [ht]
  simp [spec,hz]
theorem spec_sum (hn : 0 < n) (hf : Test f) (hg : Test g) (S : Finset (Fin n)) :
    spec f g S = ∑ x : Cube n, ∑ y : Cube n,
      (chi S x * chi S y) * kernel f g (rho x y) / (Fintype.card (Cube n) : ℝ)^2 := by
  unfold spec
  simp_rw [factor_exp]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ =>
    (int_eval hf hg x y).const_mul _)),sum_div]
  refine sum_congr rfl (fun x _ => ?_)
  rw [integral_finsetSum _ (fun y _ => (int_eval hf hg x y).const_mul _),sum_div]
  refine sum_congr rfl (fun y _ => ?_)
  rw [integral_const_mul,kernel_joint hn hf hg]
end FlipHarm.Walsh
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh

variable {n : ℕ} {f g : ℝ → ℝ}
def approx (n : ℕ) (f g : ℝ → ℝ) := poly (fun S : Finset (Fin n) => S.card) (spec f g)
theorem approx_eq (hn : 0 < n) (hf : Test f) (hg : Test g) (t : ℝ) :
    approx n f g t = ∑ x : Cube n, ∑ y : Cube n, law t x y * kernel f g (rho x y) := by
  unfold approx poly
  simp_rw [spec_sum hn hf hg,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := (univ : Finset (Cube n)))]
  refine sum_congr rfl (fun x _ => sum_congr rfl fun y _ => ?_)
  rw [law,noise_expand,sum_div,sum_mul]
  refine sum_congr rfl (fun S _ => ?_)
  ring
theorem approx_one (hn : 0 < n) (hf : Test f) (hg : Test g) :
    approx n f g 1 = kernel f g 1 := by
  rw [approx_eq hn hf hg]
  calc
    _ = ∑ x : Cube n, ∑ y : Cube n, law 1 x y * kernel f g 1 := by
      refine sum_congr rfl (fun x _ => sum_congr rfl fun y _ => ?_)
      by_cases h : x = y
      · subst y
        rw [← point_inner,real_inner_self_eq_norm_sq,point_norm hn,one_pow]
      · simp [law_one,h]
    _ = _ := by simp_rw [← sum_mul];rw [law_sum,one_mul]
theorem approx_clip (hn : 0 < n) (r : ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    approx n (clip r) (clip r) 1 - approx n (clip r) (clip r) t ≤ 2*(1-t) := by
  have hc := clip_test r
  rw [approx_one hn hc hc,approx_eq hn hc hc]
  let K := kernel (clip r) (clip r)
  have hh :
      ∑ x : Cube n, ∑ y : Cube n, (law t x y * K 1 - law t x y * K (rho x y)) ≤
      ∑ x : Cube n, ∑ y : Cube n, 2*(law t x y - law t x y * rho x y) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hl := law_nonneg (show |t| ≤ 1 by rw [abs_of_pos ht];exact ht'.le) x y
    have hw := mul_le_mul_of_nonneg_left (kernel_dirichlet hn r x y) hl
    unfold K
    linarith only [hw]
  simp only [← mul_sum,sum_sub_distrib,← sum_mul,law_sum,one_mul,law_mean hn] at hh
  exact hh
theorem approx_tendsto (hf : Test f) (hg : Test g) {t : ℝ} (ht : |t| ≤ 1) :
    Tendsto (fun n => approx n f g t) atTop (𝓝 (kernel f g t)) := by
  apply (law_tendsto ht (kernel_cont hf hg).continuousOn).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (approx_eq hn hf hg t).symm
end Walsh
end FlipHarm
end
end

-- SoftJoin21
section
noncomputable section
open Real Finset
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle
namespace FlipHarm.Walsh.Fine

def amp (v : V) := |v.1|+|v.2|
def ray (v : V) (h : ℝ) (j : ℕ) := (rot (j*h) v).1
def step (x : ℕ → ℝ) (j : ℕ) := x (j+1) - x j
def bend (x : ℕ → ℝ) (j : ℕ) := step x (j+1) - step x j
lemma ray_bound (v : V) (h : ℝ) (j : ℕ) : |ray v h j| ≤ amp v := by
  unfold ray rot amp
  dsimp
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
lemma ray_step (v : V) {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    |step (ray v h) j| ≤ h*amp v := by
  let t := j*h
  have A : |cos (t+h)-cos t| ≤ h := (abs_cos_sub_cos_le _ _).trans_eq (by
    rw [add_sub_cancel_left,abs_of_nonneg hh])
  have B : |sin (t+h)-sin t| ≤ h := (abs_sin_sub_sin_le _ _).trans_eq (by
    rw [add_sub_cancel_left,abs_of_nonneg hh])
  have e : step (ray v h) j =
      (cos (t+h)-cos t)*v.1 + (sin (t+h)-sin t)*v.2 := by
    simp only [step,ray,rot,t,Nat.cast_add,Nat.cast_one]; ring
  rw [e,amp,mul_add]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right A (abs_nonneg _))
    (mul_le_mul_of_nonneg_right B (abs_nonneg _))
lemma ray_bend (v : V) (h : ℝ) (j : ℕ) :
    |bend (ray v h) j| ≤ h^2 * amp v := by
  have e : bend (ray v h) j = (2*cos h-2)*ray v h (j+1) := by
    let t := ((j:ℝ)+1)*h
    simp only [bend,step,ray,rot,Nat.cast_add,Nat.cast_one]
    rw [show ((j:ℝ)+1+1)*h=t+h by unfold t; ring,
        show (j:ℝ)*h=t-h by unfold t; ring,cos_add,sin_add,cos_sub,sin_sub]
    unfold t; ring
  rw [e,abs_mul]
  refine mul_le_mul ?_ (ray_bound ..) (abs_nonneg _) (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith [one_sub_sq_div_two_le_cos (x:=h)],
    by linarith [cos_le_one h,sq_nonneg h]⟩
lemma total_bend (x : ℕ → ℝ) {h R : ℝ} {M : ℕ}
    (_hh : 0 ≤ h) (hr : 0 ≤ R) (hm : M*h = 1)
    (hs : ∀ j, |step x j| ≤ h*R) (hb : ∀ j, -(h^2*R) ≤ bend x j) :
    ∑ j ∈ range M, |bend x j| ≤ 4*h*R := by
  calc
    _ ≤ ∑ j ∈ range M, (bend x j + 2*h^2*R) := by
      refine sum_le_sum fun j _ => abs_le.mpr ⟨?_,?_⟩
      · linarith [hb j]
      · linarith [mul_nonneg (sq_nonneg h) hr]
    _ = step x M - step x 0 + 2*(M*h)*h*R := by
      rw [sum_add_distrib, sum_const, card_range,nsmul_eq_mul]
      unfold bend
      rw [sum_range_sub]
      ring
    _ ≤ _ := by rw [hm];linarith [(abs_le.mp (hs 0)).1,(abs_le.mp (hs M)).2]
lemma abs_bend (x : ℕ → ℝ) (j : ℕ) :
    -|bend x j| ≤ bend (fun i => |x i|) j := by
  have e : 2*x (j+1) = (x (j+1+1)+x j) - bend x j := by unfold bend step;ring
  have u := abs_sub_le (x (j+1+1)+x j) 0 (bend x j)
  rw [←e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),sub_zero,zero_sub,abs_neg] at u
  change -|bend x j| ≤ (|x (j+1+1)| - |x (j+1)|) - (|x (j+1)| - |x j|)
  linarith only [u,abs_add_le (x (j+1+1)) (x j)]
lemma total_abs (x : ℕ → ℝ) {h R : ℝ} {M : ℕ}
    (hh : 0 ≤ h) (hr : 0 ≤ R) (hm : M*h = 1)
    (hs : ∀ j, |step x j| ≤ h*R) (hb : ∀ j, |bend x j| ≤ h^2*R) :
    ∑ j ∈ range M, |bend (fun i => |x i|) j| ≤ 4*h*R :=
  total_bend _ hh hr hm (fun j => (abs_abs_sub_abs_le _ _).trans (hs j))
    (fun j => le_trans (neg_le_neg (hb j)) (abs_bend x j))
lemma total_clip (v : V) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1) (r : ℝ) :
    ∑ j ∈ range M, |bend (fun i => clip r (ray v h i)) j| ≤ 4*h*amp v := by
  let x := ray v h
  have hr : 0 ≤ amp v := by unfold amp; positivity
  have a (s : ℝ) : ∑ j ∈ range M, |bend (fun i => |s+x i|) j| ≤ 4*h*amp v :=
    total_abs (fun i => s+x i) hh hr hm (fun j => by
      simp only [step,add_sub_add_left_eq_sub]; exact ray_step v hh j)
      (fun j => by simp only [bend,step,add_sub_add_left_eq_sub]; exact ray_bend v h j)
  have e : ∑ j ∈ range M, |bend (fun i => clip r (ray v h i)) j| ≤
      ∑ j ∈ range M, (|bend (fun i => |r+x i|) j| + |bend (fun i => |-r+x i|) j|)/2 := by
    refine sum_le_sum fun j _ => ?_
    rw [show bend (fun i => clip r (ray v h i)) j =
        (bend (fun i => |r+x i|) j-bend (fun i => |-r+x i|) j)/2 by
      simp only [clip,bend,step,show ∀ i, |-r+x i|=|r-x i| from
        fun i => by rw [←abs_neg,neg_add,neg_neg,sub_eq_add_neg]]
      unfold x; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_sub ..) (by norm_num)
  rw [←sum_div,sum_add_distrib] at e
  linarith only [e,a r,a (-r)]
lemma clip_accel (v : V) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1) (r : ℝ) :
    ∑ j ∈ range M, (bend (fun i => clip r (ray v h i)) j)^2 ≤ 8*h^2*(amp v)^2 := by
  let z := fun i => clip r (ray v h i)
  have e (j) : |step z j| ≤ h*amp v := (clip_sub_le ..).trans (ray_step v hh j)
  have b (j) : |bend z j| ≤ 2*(h*amp v) :=
    (abs_sub ..).trans (by linarith only [e (j+1),e j])
  have bb : 0 ≤ amp v := by unfold amp;positivity
  calc
    _ ≤ ∑ j ∈ range M, 2*(h*amp v)*|bend z j| := by
      refine sum_le_sum fun j _ => ?_
      exact (sq_abs (bend z j)) ▸ (show |bend z j| ^ 2 ≤ _ from
        (sq _).le.trans (mul_le_mul_of_nonneg_right (b j) (abs_nonneg _)))
    _ ≤ 2*(h*amp v)*(4*h*amp v) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (total_clip v hh hm r) (by positivity)
    _ = _ := by ring
end FlipHarm.Walsh.Fine
end
noncomputable section
open Real Finset
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle
namespace FlipHarm.Walsh.Fine

private lemma walk (x y : ℕ → ℝ) {M : ℕ} {B : ℝ}
    (hb : ∀ i, |y i| ≤ B)
    (hm : ∀ i, x i ≤ x (i+1) → y i ≤ y (i+1))
    (hm' : ∀ i, x (i+1) ≤ x i → y (i+1) ≤ y i)
    (ord : ∀ i j, i ≤ j → j < M → 0 ≤ step x i → 0 ≤ step x j) :
    ∑ i ∈ range M, |step y i| ≤ 2*B+y M+y 0 := by
  induction M with
  | zero =>
    simp only [range_zero,sum_empty]
    linarith only [(abs_le.mp (hb 0)).1]
  | succ M ih =>
    by_cases h : 0 ≤ step x M
    · have ht : 0 ≤ step y M := sub_nonneg.mpr (hm _ (sub_nonneg.mp h))
      rw [sum_range_succ,abs_of_nonneg ht]
      specialize ih (fun i j ij jm => ord i j ij (by omega))
      rw [show step y M = y (M+1) - y M from rfl]
      linarith only [ih]
    have hd (i) (hi : i ∈ range (M+1)) : step y i ≤ 0 := by
      have hu : step x i ≤ 0 := le_of_not_ge (fun u =>
        h (ord i M (Nat.le_of_lt_succ (mem_range.mp hi)) (by omega) u))
      exact sub_nonpos.mpr (hm' i (sub_nonpos.mp hu))
    rw [sum_congr rfl (fun i hi => abs_of_nonpos (hd i hi)),sum_neg_distrib]
    unfold step
    rw [sum_range_sub]
    linarith only [(abs_le.mp (hb (M+1))).1]
lemma ray_walk (v : V) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1)
    (f : ℝ → ℝ) (mono : Monotone f) {B : ℝ} (hb : ∀ i, |f (ray v h i)| ≤ B) :
    ∑ i ∈ range M, |step (fun j => f (ray v h j)) i| ≤ 4*B := by
  let x := ray v h
  let y := fun i => f (x i)
  let b := (cos h-1)*v.2 - sin h*v.1
  have ind (i) (hi : i < M) : 0 ≤ (i:ℝ)*h ∧ (i:ℝ)*h ≤ 1 :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hh).trans_eq hm⟩
  have hc (i) (hi : i < M) : 0 < cos ((i:ℝ)*h) := cos_pos_of_mem_Ioo
    ⟨by linarith [(ind i hi).1,Real.pi_gt_three], by linarith [(ind i hi).2,Real.pi_gt_three]⟩
  have cross (i j : ℕ) :
      step x j * cos (i*h) - step x i * cos (j*h) =
        b * sin (j*h - i*h) := by
    simp only [x,step,ray,rot,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      cos_add,sin_add,sin_sub,b]
    ring
  have hs (i j : ℕ) (ij : i ≤ j) (mj : j < M) : 0 ≤ sin (j*h - i*h) :=
    sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) hh))
      (by linarith [(ind i (lt_of_le_of_lt ij mj)).1,(ind j mj).2,Real.pi_gt_three])
  rcases le_total 0 b with h|h
  · have u := walk x y (M:=M) hb (fun _ p => mono p) (fun _ p => mono p) (by
      intro i j ij mj le
      apply nonneg_of_mul_nonneg_left _ (hc i (ij.trans_lt mj))
      linarith only [mul_nonneg h (hs i j ij mj),cross i j,mul_nonneg le (hc j mj).le])
    change ∑ i ∈ range M, |step y i| ≤ _
    have m : |y M| ≤ B := hb M
    have z : |y 0| ≤ B := hb 0
    linarith only [u,(abs_le.mp m).2,(abs_le.mp z).2]
  · have u := walk (fun i => -x i) (fun i => -y i) (M:=M) (B:=B)
      (fun j => by rw [abs_neg];exact hb j)
      (fun _ p => neg_le_neg (mono (neg_le_neg_iff.mp p)))
      (fun _ p => neg_le_neg (mono (neg_le_neg_iff.mp p))) (by
        intro i j ij mj le
        have e (i) : step (fun j => -x j) i = -step x i := by unfold step;ring
        rw [e] at le ⊢
        apply nonneg_of_mul_nonneg_left _ (hc i (ij.trans_lt mj))
        linarith only [mul_nonpos_of_nonpos_of_nonneg h (hs i j ij mj),
          cross i j,mul_nonneg le (hc j mj).le])
    have e (i) : |step (fun j => -y j) i| = |step y i| := by
      unfold step;rw [neg_sub_neg,abs_sub_comm]
    simp only [e] at u
    have m : |y M| ≤ B := hb M
    have z : |y 0| ≤ B := hb 0
    change ∑ i ∈ range M, |step y i| ≤ _
    linarith only [u,(abs_le.mp m).1,(abs_le.mp z).1]
private lemma abs_slide {a b : ℝ} (ab : a ≤ b) :
    Monotone fun x : ℝ => |b+x|-|a+x| := by
  intro x y xy
  dsimp only
  by_cases h : 0 ≤ b+x
  · rw [abs_of_nonneg h,abs_of_nonneg (show 0 ≤ b+y by linarith)]
    have u := (abs_le.mp (abs_abs_sub_abs_le (a+y) (a+x))).2
    rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr xy)] at u
    linarith
  rw [abs_of_nonpos (by linarith : b+x ≤ 0),abs_of_nonpos (by linarith : a+x ≤ 0)]
  have u := (abs_le.mp (abs_abs_sub_abs_le (a+y) (b+y))).2
  rw [add_sub_add_right_eq_sub,abs_of_nonpos (sub_nonpos.mpr ab)] at u
  linarith
lemma clip_up {a b : ℝ} (ab : a ≤ b) : Monotone fun x => clip b x - clip a x := by
  intro x y xy
  have h := abs_slide ab xy
  have g := abs_slide ab (neg_le_neg xy)
  simp only [clip,sub_eq_add_neg] at *
  linarith
lemma radius_up {a : ℝ} (ha : 0 ≤ a) : Monotone (clip a) := by
  intro x y xy
  have u := clip_up ha xy
  have z (x) : clip 0 x = 0 := by simp [clip]
  simpa [z] using u
lemma shade_walk (v : V) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1)
    (P : Palette) (x y c : ℝ) (hl : P.wrap x ≤ P.wrap y) :
    ∑ i ∈ range M, |step (fun j =>
      weightedClip P y c (ray v h j) - weightedClip P x c (ray v h j)) i| ≤
      24*|P.wrap y-P.wrap x| *amp v := by
  let D := |P.wrap y-P.wrap x|
  let r := P.C (x,c)
  let s := P.C (y,c)
  let F := fun z => (P.f x-P.f y) * clip r z
  let Q := fun z => P.f y * (clip s z-clip r z)
  have u : 0 ≤ r := (mul_pos (exp_pos _) (P.mem _).1).le
  have rs : r ≤ s := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith :
    P.wrap x/2 ≤ P.wrap y/2)) (P.mem _).1.le
  let k := exp (P.wrap x-P.wrap y)
  have hk : 0 ≤ k := (exp_pos _).le
  have hu : k ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e : P.f y = P.f x*k := by
    unfold Palette.f k
    rw [div_mul_eq_mul_div,← exp_add];congr 2;ring
  have df : P.f x-P.f y ∈ Set.Icc 0 (2*D) := by
    rw [e,←mul_one_sub]
    have h1 : 1-k ≤ D := by
      unfold D k
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith [add_one_le_exp (P.wrap x-P.wrap y)]
    exact ⟨mul_nonneg (P.f_pos _).le (by linarith),
      mul_le_mul (P.f_le _) h1 (by linarith) (by norm_num)⟩
  have monoF : Monotone F := fun _ _ e => mul_le_mul_of_nonneg_left (radius_up u e) df.1
  have monoQ : Monotone Q := fun _ _ e => mul_le_mul_of_nonneg_left (clip_up rs e) (P.f_pos _).le
  have eq (z) : weightedClip P y c z - weightedClip P x c z = Q z - F z := by
    unfold Q F weightedClip r s;ring
  have hF (j) : |F (ray v h j)| ≤ 2*D*amp v := by
    unfold F
    rw [abs_mul,abs_of_nonneg df.1]
    exact mul_le_mul df.2 ((clip_le ..).trans (ray_bound ..)) (abs_nonneg _) (by unfold D;positivity)
  have hQ (j) : |Q (ray v h j)| ≤ 4*D*amp v := by
    rw [←sub_add_cancel (Q (ray v h j)) (F (ray v h j)),←eq]
    apply (abs_add_le ..).trans
    have w : |weightedClip P y c (ray v h j)-weightedClip P x c (ray v h j)| ≤ 2*D*amp v :=
      (weightedClip_dist P x y c _).trans
        (mul_le_mul_of_nonneg_left (ray_bound ..) (by positivity))
    linarith only [w,hF j]
  have sumQ := ray_walk v hh hm Q monoQ hQ
  have sumF := ray_walk v hh hm F monoF hF
  refine le_trans (b:=(∑ i ∈ range M, |step (fun j => Q (ray v h j)) i|) +
    ∑ i ∈ range M, |step (fun j => F (ray v h j)) i|) ?_ ?_
  · rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [step,eq]
    rw [sub_sub_sub_comm]
    exact abs_sub ..
  · unfold D at *
    linarith only [sumQ,sumF]
structure Rate (f : ℝ → ℝ) (D : ℝ) : Prop where
  bound : ∀ u, |f u| ≤ 2*D*|u|
  cost : ∀ (v : V) {h : ℝ} {M : ℕ}, 0 ≤ h → M*h = 1 →
    ∑ i ∈ range M, |step (fun j => f (ray v h j)) i| ≤ 24*D*amp v
lemma shade_rate (P : Palette) (x c : ℝ) : Rate (weightedClip P x c) 1 := by
  have b (z) : |weightedClip P x c z| ≤ 2*1*|z| := by
    rw [weightedClip,abs_mul,abs_of_pos (P.f_pos _),mul_one]
    exact mul_le_mul (P.f_le _) (clip_le ..) (abs_nonneg _) (by norm_num)
  refine ⟨b,?_⟩
  intro v h M hh hm
  have hg : Monotone (weightedClip P x c) := fun _ _ q => mul_le_mul_of_nonneg_left
    (radius_up (mul_pos (exp_pos _) (P.mem _).1).le q) (P.f_pos _).le
  have r : 0 ≤ amp v := by unfold amp;positivity
  apply (ray_walk v hh hm _ hg (fun j =>
    (b _).trans (mul_le_mul_of_nonneg_left (ray_bound ..) (by norm_num)))).trans
  linarith
lemma shade_diff_rate (P : Palette) (x y c : ℝ) : Rate
    (fun z => weightedClip P y c z - weightedClip P x c z) |P.wrap y-P.wrap x| := by
  refine ⟨weightedClip_dist P x y c,?_⟩
  intro v h M hh hm
  rcases le_total (P.wrap x) (P.wrap y) with hl|hl
  · exact shade_walk v hh hm P x y c hl
  · have e (j) : |step (fun j => weightedClip P y c (ray v h j) -
        weightedClip P x c (ray v h j)) j| =
        |step (fun j => weightedClip P x c (ray v h j) - weightedClip P y c (ray v h j)) j| := by
      rw [←abs_neg];unfold step;congr 1;ring
    simp only [e,abs_sub_comm (P.wrap y)]
    exact shade_walk v hh hm P y x c hl
lemma Rate.energy {f : ℝ → ℝ} {D : ℝ} (hf : Rate f D) (hd : 0 ≤ D)
    (v : V) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1) :
    ∑ i ∈ range M, (step (fun j => f (ray v h j)) i)^2 ≤ 96*D^2*(amp v)^2 := by
  let y := fun j => f (ray v h j)
  have b (j) : |y j| ≤ 2*D*amp v := (hf.bound _).trans
    (mul_le_mul_of_nonneg_left (ray_bound ..) (by positivity))
  have s (j) : |step y j| ≤ 4*D*amp v := (abs_sub ..).trans (by linarith only [b (j+1),b j])
  have r : 0 ≤ amp v := by unfold amp;positivity
  calc
    _ ≤ ∑ j ∈ range M, 4*D*amp v*|step y j| := by
      refine sum_le_sum fun j _ => ?_
      exact (sq_abs (step y j)).ge.trans ((sq _).le.trans
        (mul_le_mul_of_nonneg_right (s j) (abs_nonneg _)))
    _ ≤ 4*D*amp v*(24*D*amp v) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.cost v hh hm) (by positivity)
    _ = _ := by ring
end FlipHarm.Walsh.Fine
end
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle
namespace FlipHarm.Walsh.Fine

private lemma rotate (t : ℝ) : MeasurePreserving (rot t) G G := by
  change MeasurePreserving (⇑(ContinuousLinearMap.rotation (E:=ℝ) t))
    (gauss.prod gauss) (gauss.prod gauss)
  exact ⟨(ContinuousLinearMap.rotation (E:=ℝ) t).measurable,
    IsGaussian.map_rotation_eq_self (by simp [integral_id_gaussianReal]) t⟩
private lemma pair {f : ℝ → ℝ} (hf : Test f) (h : ℝ) (i j : ℕ) :
    Integrable (fun v => f (ray v h i)*f (ray v h j)) G := by
  obtain ⟨r,hr⟩ := hf.bounded
  have u := hf.cont
  apply Integrable.of_bound (by unfold ray rot;fun_prop) (r*r)
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hr _) (hr _) (abs_nonneg _) ((abs_nonneg _).trans (hr 0))
private lemma cross {f : ℝ → ℝ} (hf : Test f) (h : ℝ) (i j : ℕ) :
    ∫ v, f (ray v h i)*f (ray v h (i+j)) ∂G = kernel f f (cos (j*h)) := by
  have u := hf.cont
  rw [kernel_rotate hf hf,←int_map (rotate (i*h))
    (fun v : V => f v.1 * f (rot (j*h) v).1) (by unfold rot;fun_prop)]
  simp_rw [rot_rot,ray,Nat.cast_add,add_mul,add_comm ((i:ℝ)*h)]
private def inc (f : ℝ → ℝ) (h : ℝ) (i j : ℕ) (v : V) :=
  (f (ray v h (i+j))-f (ray v h i))^2
private lemma inc_data {f : ℝ → ℝ} (hf : Test f) (h : ℝ) (i j : ℕ) :
    Integrable (inc f h i j) G ∧
      (∫ v, inc f h i j v ∂G) = 2*kernel f f 1 - 2*kernel f f (cos (j*h)) := by
  let z := fun i j (v : V) => f (ray v h i)*f (ray v h j)
  have zi (a b) : Integrable (z a b) G := pair hf h a b
  have zd (a : ℕ) : ∫ v, z a a v ∂G = kernel f f 1 := by
    simpa [z] using cross hf h a 0
  have eq : inc f h i j = fun v =>
      z i i v+z (i+j) (i+j) v - 2*z i (i+j) v := by
    ext v;unfold inc z;ring
  rw [eq]
  dsimp only
  rw [integral_sub ((zi _ _).fun_add (zi _ _)) ((zi _ _).const_mul _),
    integral_add (zi _ _) (zi _ _),integral_const_mul,zd,zd]
  refine ⟨((zi _ _).fun_add (zi _ _)).sub ((zi _ _).const_mul _),?_⟩
  rw [show (∫ v, z i (i+j) v ∂G) = _ from cross hf h i j]
  ring
private lemma bend_data {f : ℝ → ℝ} (hf : Test f) (h : ℝ) (i : ℕ) :
    let b := fun v => (bend (fun j => f (ray v h j)) i)^2
    Integrable b G ∧ (∫ v, b v ∂G) =
      6*kernel f f 1 - 8*kernel f f (cos h) + 2*kernel f f (cos (2*h)) := by
  let b := fun v => (bend (fun j => f (ray v h j)) i)^2
  have eq : b = fun v =>
      2*(inc f h i 1 v + inc f h (i+1) 1 v) - inc f h i 2 v := by
    ext v
    simp only [b,inc,bend,step,show i+1+1=i+2 from rfl]
    ring
  obtain ⟨ai,av⟩ := inc_data hf h i 1
  obtain ⟨bi,bv⟩ := inc_data hf h (i+1) 1
  obtain ⟨ci,cv⟩ := inc_data hf h i 2
  change Integrable b G ∧ (∫ v, b v ∂G) = _
  rw [eq]
  dsimp only
  rw [integral_sub ((ai.fun_add bi).const_mul _) ci,integral_const_mul,
    integral_add ai bi,av,bv,cv]
  exact ⟨((ai.fun_add bi).const_mul _).sub ci,by push_cast;ring⟩
private lemma average (M : ℕ) (f : ℕ → V → ℝ) (B C : ℝ) (hc : 0 ≤ C)
    (hi : ∀ i, Integrable (f i) G ∧ ∫ v, f i v ∂G = B)
    (hb : ∀ v, ∑ i ∈ range M, f i v ≤ C * (amp v)^2) :
    M * B ≤ 8*C := by
  have i1 : Integrable (fun v : V => v.1^2) G :=
    measurePreserving_fst.integrable_comp_of_integrable gauss_intable_sq
  have i2 : Integrable (fun v : V => v.2^2) G :=
    measurePreserving_snd.integrable_comp_of_integrable gauss_intable_sq
  have s1 : ∫ v : V, v.1^2 ∂G = 2 :=
    (int_map measurePreserving_fst _ gauss_intable_sq.aestronglyMeasurable).trans gauss_sq
  have s2 : ∫ v : V, v.2^2 ∂G = 2 :=
    (int_map measurePreserving_snd _ gauss_intable_sq.aestronglyMeasurable).trans gauss_sq
  have e : (∫ v, ∑ i ∈ range M, f i v ∂G) ≤
      ∫ v : V, 2*C*(v.1^2+v.2^2) ∂G := by
    apply integral_mono (integrable_finsetSum _ fun i _ => (hi i).1)
      ((i1.add i2).const_mul _)
    intro v
    apply (hb v).trans
    dsimp
    rw [mul_comm 2 C,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    unfold amp
    nlinarith [sq_nonneg (|v.1|-|v.2|),sq_abs v.1,sq_abs v.2]
  rw [integral_finsetSum _ (fun i _ => (hi i).1),integral_const_mul,
    integral_add i1 i2,s1,s2] at e
  simp only [(hi _).2,sum_const,card_range,nsmul_eq_mul] at e
  linarith
theorem smooth_gap {f : ℝ → ℝ} (hf : Test f) {D : ℝ} (hd : 0 ≤ D) (hr : Rate f D)
    {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1) :
    kernel f f 1 - kernel f f (cos h) ≤ 384*D^2*h := by
  have m := average M (fun i => inc f h i 1)
    (2*kernel f f 1 - 2*kernel f f (cos h)) (96*D^2) (by positivity)
    (fun i => by simpa using inc_data hf h i 1)
    (fun v => hr.energy hd v hh hm)
  linarith only [mul_le_mul_of_nonneg_right m hh,
    congrArg (fun u => u * (2*kernel f f 1 - 2*kernel f f (cos h))) hm]
theorem accel_gap (r : ℝ) {h : ℝ} {M : ℕ} (hh : 0 ≤ h) (hm : M*h = 1) :
    let K := kernel (clip r) (clip r)
    3*K 1 - 4*K (cos h) + K (cos (2*h)) ≤ 32*h^3 := by
  let K := kernel (clip r) (clip r)
  have m := average M (fun i v => (bend (fun j => clip r (ray v h j)) i)^2)
    (6*K 1 - 8*K (cos h) + 2*K (cos (2*h))) (8*h^2) (by positivity)
    (bend_data (clip_test r) h) (fun v => clip_accel v hh hm r)
  change 3*K 1 - 4*K (cos h) + K (cos (2*h)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right m hh,
    congrArg (fun u => u * (6*K 1 - 8*K (cos h) + 2*K (cos (2*h)))) hm]
end FlipHarm.Walsh.Fine
end
noncomputable section
open Real Finset
namespace FlipHarm.Walsh.Fine

def mesh (j : ℕ) := (2:ℝ)^(j+1)
def grain (j : ℕ) := (mesh j)⁻¹
def frac (j : ℕ) := (1:ℝ) / ((j+1)*(j+2))
def tariff (k : ℕ) := √(k:ℝ) + k*frac (Nat.log 4 k)
def loss (z : ℝ) (k : ℕ) := 1 - cos z ^ k
def slot (j k : ℕ) := 1089*(mesh j)^2*frac j * loss (grain j) k ^ 2
lemma mesh_pos (j) : 0 < mesh j := by unfold mesh;positivity
lemma grain_pos (j) : 0 < grain j := inv_pos.mpr (mesh_pos _)
lemma grain_small (j) : grain j ≤ 1/2 := by
  rw [grain,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
lemma mesh_grain (j) : mesh j * grain j = 1 := mul_inv_cancel₀ (mesh_pos _).ne'
lemma frac_pos (j) : 0 < frac j := by unfold frac;positivity
lemma frac_sum (J : ℕ) : ∑ j ∈ range J, frac j ≤ 1 := by
  have e (j : ℕ) : frac j = (1:ℝ)/(j+1) - (1:ℝ)/((j+1:ℕ)+1) := by
    rw [frac];push_cast;rw [add_assoc];norm_num;field_simp;ring
  simp_rw [e]
  rw [sum_range_sub']
  simp only [Nat.cast_zero,zero_add,div_one]
  exact sub_le_self _ (by positivity)
lemma loss_bounds {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1/2) (k : ℕ) :
    0 ≤ loss z k ∧ loss z k ≤ 1 ∧
      2*(loss z k)^2 ≤ 3 - 4*cos z^k + cos (2*z)^k := by
  have p : 0 ≤ cos z := by nlinarith [one_sub_sq_div_two_le_cos (x:=z)]
  have q : 0 ≤ cos (2*z) := by nlinarith [one_sub_sq_div_two_le_cos (x:=2*z)]
  unfold loss
  refine ⟨sub_nonneg.mpr (pow_le_one₀ p (cos_le_one _)),sub_le_self _ (by positivity),?_⟩
  have c := (convexOn_pow (𝕜:=ℝ) k).2 (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    (show cos (2*z) ∈ Set.Ici 0 from Set.mem_Ici.mpr q)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,one_pow] at c
  rw [show 1/2*1+1/2*cos (2*z)=cos z^2 by rw [cos_two_mul];ring,
    ← pow_mul,Nat.mul_comm, pow_mul] at c
  nlinarith only [c]
lemma loss_floor {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1/2)
    {k : ℕ} (hk : 1 ≤ 4*k*z^2) : 1/33 ≤ loss z k := by
  have p : 0 ≤ cos z := by nlinarith [one_sub_sq_div_two_le_cos (x:=z)]
  have q := cos_le_one_sub_mul_cos_sq (x:=z)
    (by rw [abs_of_nonneg h];linarith [Real.pi_gt_three])
  have t : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have u : cos z ≤ 1-z^2/8 := by linarith [mul_le_mul_of_nonneg_right t (sq_nonneg z)]
  have a : cos z*(1+z^2/8) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 1+z^2/8),sq_nonneg (z^2)]
  have b : cos z^k * (1+z^2/8)^k ≤ 1 := by rw [←mul_pow];exact pow_le_one₀ (by positivity) a
  have c : 33/32 ≤ (1+z^2/8)^k := by
    linarith only [hk,one_add_mul_le_pow (by linarith [sq_nonneg z] : -2 ≤ z^2/8) k]
  unfold loss
  linarith only [b,mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ cos z^k)]
lemma slot_nn (j k) : 0 ≤ slot j k := by
  have := frac_pos j
  unfold slot;positivity
lemma slot_ge {k J : ℕ} (hk : 0 < k) (hk' : k < 4^J) :
    k*frac (Nat.log 4 k) ≤ ∑ j ∈ range J, slot j k := by
  let j := Nat.log 4 k
  have g : (mesh j)^2 = 4*(4:ℝ)^j := by
    unfold mesh
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ,mul_comm]
  have a : (mesh j)^2 ≤ 4*k := by
    rw [g]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 4 hk.ne') (by norm_num)
  have b : (k:ℝ) ≤ (mesh j)^2 := by
    rw [g,mul_comm,←pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) k).le
  have c : (mesh j)^2 * grain j^2 = 1 := by rw [←mul_pow,mesh_grain,one_pow]
  have h := loss_floor (grain_pos j).le (grain_small j)
    (k:=k) (c.symm.le.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _)))
  refine le_trans (b:=slot j k) ?_
    (single_le_sum (fun i _ => slot_nn i k) (mem_range.mpr (Nat.log_lt_of_lt_pow hk.ne' hk')))
  have h' : 1 ≤ 1089*(loss (grain j) k)^2 := by nlinarith
  change k*frac j ≤ _
  have h'' := frac_pos j
  unfold slot
  apply (mul_le_mul_of_nonneg_right b h''.le).trans
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (mesh j)^2*frac j) h').trans
  exact le_of_eq (by ring)
end FlipHarm.Walsh.Fine
end
noncomputable section
open Real Finset Filter
namespace FlipHarm.Walsh.Fine

variable {ι κ : Type*} [Fintype ι] {J : ℕ} {s : Finset κ} {m t : κ → ℝ} {B D : ℝ}
lemma slot_cost (d : ι → ℕ) (f g h : ι → ℝ) (j : ℕ)
    (hD : 0 ≤ D) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, h i^2 ≤ f i*g i)
    (hp : poly d f 1 - poly d f (cos (grain j)) ≤ 400*D^2*grain j)
    (hl : 3*poly d g 1 - 4*poly d g (cos (grain j)) + poly d g (cos (2*grain j)) ≤
        50*(grain j)^3) :
    ∑ i, slot j (d i) * |h i| ≤ 108900*D*frac j := by
  let a := grain j
  have hpos : 0 ≤ a := (grain_pos j).le
  let u := fun i => loss a (d i)
  have e (i) := loss_bounds hpos (grain_small j) (d i)
  have upper (i) : 0 ≤ u i := (e i).1
  have low (i) : u i ≤ 1 := (e i).2.1
  have ef : ∑ i, u i*f i ≤ 400*D^2*a := by
    unfold poly at hp
    simp only [one_pow,one_mul,←sum_sub_distrib] at hp
    simpa only [u,loss,sub_mul,one_mul] using hp
  have eg : ∑ i, u i^2*g i ≤ 25*a^3 := by
    unfold poly at hl
    simp only [one_pow,one_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib] at hl
    have w : 2*(∑ i, u i^2*g i) ≤ 50*a^3 := by
      apply le_trans _ hl
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      dsimp only [u]
      linarith only [mul_le_mul_of_nonneg_right (e i).2.2 (hg i)]
    linarith
  have A (i) : 0 ≤ u i*f i := mul_nonneg (upper i) (hf i)
  have C (i) : 0 ≤ u i^2*g i := mul_nonneg (sq_nonneg _) (hg i)
  have cost : ∑ i, u i^2*|h i| ≤ 100*D*a^2 := by
    apply le_trans (b:=∑ i, √(u i*f i)*√(u i^2*g i))
    · refine sum_le_sum fun i _ => ?_
      rw [← sqrt_mul (A i)]
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_abs]
      calc
        _ ≤ (u i^2)^2 * (f i*g i) := mul_le_mul_of_nonneg_left (hh i) (sq_nonneg _)
        _ = u i*(u i*f i*(u i^2*g i)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (A i) (C i)) (low i)
    apply le_of_sq_le_sq _ (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq univ (fun i => √(u i*f i)) (fun i => √(u i^2*g i))).trans
    simp_rw [sq_sqrt (A _),sq_sqrt (C _)]
    exact (mul_le_mul ef eg (sum_nonneg fun i _ => C i) (by positivity)).trans_eq (by ring)
  simp only [slot,mul_assoc]
  rw [←mul_sum,←mul_sum,←mul_sum]
  have hf' := frac_pos j
  have eq : (mesh j)^2*a^2 = 1 := by rw [←mul_pow,mesh_grain,one_pow]
  calc
    _ ≤ 1089*((mesh j)^2*(frac j*(100*D*a^2))) := by gcongr
    _ = 108900*D*frac j*((mesh j)^2*a^2) := by ring
    _ = _ := by rw [eq,mul_one,mul_assoc]
def Soft (s : Finset κ) (m t : κ → ℝ) (B : ℝ) : Prop :=
  ∀ k : ℕ, Odd k → |∑ p ∈ s, m p*t p^k| ≤ B*tariff k
def FiniteCost (J : ℕ) (s : Finset κ) (m t : κ → ℝ) (B : ℝ) : Prop :=
  ∀ k : ℕ, Odd k → |∑ p ∈ s, m p*t p^k| ≤
    B*(√(k:ℝ) + ∑ j ∈ range J, slot j k)
lemma finite_cost (hB : 0 < B) (ht : ∀ p ∈ s, |t p| ≤ 1) (hm : Soft s m t B) :
    ∃ J : ℕ, FiniteCost J s m t B := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((∑ p ∈ s, |m p|)/B) (by norm_num : (1:ℝ) < 2)
  refine ⟨J,fun k hk => ?_⟩
  by_cases H : k < 4^J
  · exact (hm _ hk).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (slot_ge hk.pos H)) hB.le)
  calc
    _ ≤ ∑ p ∈ s, |m p| := by
      apply (abs_sum_le_sum_abs ..).trans
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (ht _ hp))
    _ ≤ B * 2^J := by rw [mul_comm];exact ((div_lt_iff₀ hB).mp hJ).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun j _ => slot_nn j k)))
      apply le_sqrt_of_sq_le
      rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num]
      exact_mod_cast le_of_not_gt H
lemma price (d : ι → ℕ) (f g h : ι → ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, h i^2 ≤ f i*g i) (he : ∀ i, Even (d i) → h i = 0)
    (hp : poly d f 1 ≤ 2*(2*D)^2)
    (hl : ∀ x : ℝ, 0 < x → x < 1 → poly d g 1-poly d g x ≤ 2*(1-x))
    (pairs : ∀ j ∈ range J, (poly d f 1 - poly d f (cos (grain j)) ≤ 400*D^2*grain j) ∧
        (3*poly d g 1 - 4*poly d g (cos (grain j)) + poly d g (cos (2*grain j)) ≤
        50*(grain j)^3))
    (hm : FiniteCost J s m t B) :
    |∑ p ∈ s, m p*poly d h (t p)| ≤ 108904*B*D := by
  have h1 := trace_cost d f g h (by positivity : 0 ≤ 2*D) hf hg hh hp hl
  have h2 : ∑ i, (∑ j ∈ range J, slot j (d i)) * |h i| ≤ 108900*D := by
    simp only [sum_mul]
    rw [sum_comm]
    apply le_trans (b:=∑ j ∈ range J, 108900*D*frac j)
    · exact sum_le_sum fun j hj => slot_cost d f g h j hD hf hg hh
        (pairs j hj).1 (pairs j hj).2
    rw [←mul_sum]
    exact mul_le_of_le_one_right (by positivity) (frac_sum J)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB
  apply le_trans _ (h3.trans_eq (by ring))
  unfold poly
  simp_rw [mul_sum]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Even (d i)
  · simp [he i hi]
  simp_rw [← mul_assoc,← sum_mul,abs_mul]
  rw [←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm (d i) (Nat.not_even_iff_odd.mp hi)) (abs_nonneg _)
end FlipHarm.Walsh.Fine
end
noncomputable section
open Filter Real Finset
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh.Fine

lemma pair_cost {f : ℝ → ℝ} (hf : Test f) (r : ℝ) {D : ℝ} (hd : 0 < D)
    (hr : Rate f D) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      approx n f f 1 - approx n f f (cos (grain j)) ≤ 400*D^2*grain j ∧
      3*approx n (clip r) (clip r) 1 - 4*approx n (clip r) (clip r) (cos (grain j)) +
        approx n (clip r) (clip r) (cos (2*grain j)) ≤ 50*grain j^3 := by
  have hj := grain_pos j
  have hm : ((2^(j+1) : ℕ) : ℝ) * grain j = 1 := by
    push_cast;exact mesh_grain j
  have k := clip_test r
  have h1 : |(1:ℝ)| ≤ 1 := by simp
  have u := (approx_tendsto hf hf h1).sub
    (approx_tendsto hf hf (abs_cos_le_one (grain j)))
  have v := (((approx_tendsto k k h1).const_mul 3).sub
    ((approx_tendsto k k (abs_cos_le_one (grain j))).const_mul 4)).add
    (approx_tendsto k k (abs_cos_le_one (2*grain j)))
  have hu := lt_of_le_of_lt (smooth_gap hf hd.le hr hj.le hm)
    (show 384*D^2*grain j < 400*D^2*grain j by gcongr;norm_num)
  have hv := lt_of_le_of_lt (accel_gap r hj.le hm)
    (show 32*grain j^3 < 50*grain j^3 by gcongr;norm_num)
  filter_upwards [u.eventually (gt_mem_nhds hu), v.eventually (gt_mem_nhds hv)]
    with n h q using ⟨le_of_lt h, le_of_lt q⟩
theorem soft_kernel {ι : Type*} {s : Finset ι} {m t : ι → ℝ} {B D : ℝ} {f : ℝ → ℝ}
    (hB : 0 < B) (hm : Soft s m t B) (ht : ∀ i ∈ s, |t i| ≤ 1) (r : ℝ)
    (hf : Test f) (hD : 0 ≤ D) (hd : Rate f D) :
    |∑ i ∈ s, m i * kernel f (clip r) (t i)| ≤ 108904*B*D := by
  rcases hD.eq_or_lt with e|e
  · subst D
    have z (x) : f x = 0 := by
      have h := hd.bound x
      simpa using h
    simp [kernel,z]
  obtain ⟨J,hJ⟩ := finite_cost hB ht hm
  have hz : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range J,
      approx n f f 1 - approx n f f (cos (grain j)) ≤ 400*D^2*grain j ∧
      3*approx n (clip r) (clip r) 1 - 4*approx n (clip r) (clip r) (cos (grain j)) +
        approx n (clip r) (clip r) (cos (2*grain j)) ≤ 50*grain j^3 :=
    (eventually_all_finset (range J)).mpr (fun j _ => pair_cost hf r e hd j)
  have hc := clip_test r
  have hlim : Tendsto (fun n => ∑ i ∈ s, m i * approx n f (clip r) (t i))
      atTop (𝓝 (∑ i ∈ s, m i * kernel f (clip r) (t i))) :=
    tendsto_finsetSum _ fun i hi => (approx_tendsto hf hc (ht i hi)).const_mul _
  apply le_of_tendsto hlim.abs
  filter_upwards [eventually_gt_atTop 0,hz] with n hn hj
  refine price (fun S : Finset (Fin n) => S.card) (spec f f)
    (spec (clip r) (clip r)) (spec f (clip r)) hB.le hD
    (spec_nonneg f) (spec_nonneg (clip r)) (spec_cauchy hf hc)
    (spec_even f r) ?_ (approx_clip hn r) hj hJ
  exact (approx_one hn hf hf).trans_le (diagonal_bound hn hf hd.bound)
end FlipHarm.Walsh.Fine
end
noncomputable section
open Filter MeasureTheory Finset Real AddCircle
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle FlipBank.Petite ProbabilityTheory
namespace FlipHarm.Walsh.Fine

variable {ι : Type*}
def Traces (s : Finset ι) (m x : ι → ℝ) (B : ℝ) :=
  Soft s m (fun i => cos (x i)) B
lemma shade (P : Palette) (t c : ℝ) : Test (weightedClip P t c) := by
  refine ⟨by unfold weightedClip clip;fun_prop,|P.f t| * |P.C (t,c)|,?_⟩
  intro u
  rw [weightedClip,abs_mul]
  exact mul_le_mul_of_nonneg_left (clip_le_left ..) (abs_nonneg _)
lemma shade_diff (P : Palette) (y t c : ℝ) :
    Test (fun z => weightedClip P y c z - weightedClip P t c z) := by
  obtain ⟨f,A,hA⟩ := shade P y c
  obtain ⟨g,B,hB⟩ := shade P t c
  exact ⟨f.sub g,A+B,fun z => (abs_sub ..).trans (add_le_add (hA z) (hB z))⟩
lemma shade_eval (P : Palette) (t c r θ : ℝ) :
    kernel (weightedClip P t c) (clip r) (cos θ) = P.f t * cov θ r (P.C (t,c)) := by
  rw [kernel_rotate (shade ..) (clip_test r),cov_turn θ r,cov_reflect]
  simp_rw [weightedClip,mul_assoc,integral_const_mul]
  rfl
lemma shade_sub (P : Palette) (y t c r θ : ℝ) :
    kernel (fun z => weightedClip P y c z - weightedClip P t c z) (clip r) (cos θ) =
    kernel (weightedClip P y c) (clip r) (cos θ) -
      kernel (weightedClip P t c) (clip r) (cos θ) := by
  have hi (u : ℝ) : Integrable
      (fun v : V => weightedClip P u c v.1 * clip r (rot (arccos (cos θ)) v).1) G := by
    simp_rw [weightedClip,mul_assoc]
    exact (cov_pair_intable _ _ _ (by unfold rot; fun_prop)).const_mul _
  unfold kernel
  simp_rw [sub_mul]
  exact integral_sub (hi y) (hi t)
lemma styleBound {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (r c t : ℝ) :
    |style s m x P r c t| ≤ 16 * B := by
  have h := soft_kernel (show 0 < B/108904 by positivity) hb (fun i _ => abs_cos_le_one (x i)) r
    (shade P t c) zero_le_one (shade_rate P t c)
  simp_rw [shade_eval] at h
  unfold style
  linarith only [hp,h]
lemma styleDiff {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (r c y t : ℝ) :
    |style s m x P r c y - style s m x P r c t| ≤ 16 * B * |P.wrap y - P.wrap t| := by
  have h := soft_kernel (show 0 < B/108904 by positivity) hb (fun i _ => abs_cos_le_one (x i)) r
    (shade_diff P y t c) (abs_nonneg _) (shade_diff_rate P t y c)
  simp_rw [shade_sub,shade_eval,mul_sub,sum_sub_distrib] at h
  unfold style
  linarith only [h,mul_nonneg hp.le (abs_nonneg (P.wrap y-P.wrap t))]
lemma bandBound {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (w : ℝ) :
    |band s m x P q d a w| ≤ 32 * B := by
  rw [bandEq,abs_mul,abs_of_pos (P.f_pos _)]
  exact (mul_le_mul (P.f_le _) (styleBound hp hb P ..) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))
lemma bandDiff {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (q r : PPIdx)
    (d : ℝ) (a : Two) (w : ℝ) :
    |band s m x P q d a w - band s m x P r d a w| ≤
      32 * B * |P.wrap (disp q d a + w) - P.wrap (disp r d a + w)| := by
  rw [bandEq,bandEq,← mul_sub,abs_mul,abs_of_pos (P.f_pos _)]
  apply (mul_le_mul (P.f_le _) (styleDiff hp hb P ..) (abs_nonneg _) (by norm_num)).trans
  rw [wrap_f,wrap_f]
  exact le_of_eq (by ring)
lemma ampBound {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) :
    |amplitude s m x P q d a| ≤ 4 * B := by
  rw [ampEq]
  refine abs_int_bound (fun _ => 32 * B) (integrable_const _) ?_ ?_
  · intro w
    by_cases hw : w ∈ Set.Ioc (d-shift q) (d-shift q+width)
    · simpa [cut,hw] using bandBound hp hb P q d a w
    · simp [cut,hw,hp.le]
  · unfold W
    rw [setIntegral_const,smul_eq_mul, Real.volume_real_Ioc_of_le width_pos.le,sub_zero]
    unfold width; linarith
private theorem scaleCut (l r : ℝ) (F : ℝ → ℝ) (w B : ℝ) (hb : 0 < B)
    (h : |F w| ≤ 8*B) :
    |cut l F w - cut r F w| ≤ B * (edge l r w + edge (l+width) (r+width) w) := by
  let G := fun z => F z/B
  have hG : |G w| ≤ 8 := by
    unfold G
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    exact h
  have eq (u : ℝ) : cut u F w = B * cut u G w := by
    by_cases h' : w ∈ Set.Ioc u (u+width)
    · simp only [cut,Set.indicator_of_mem h',G]; field_simp
    · simp [cut,h']
  rw [eq,eq,← mul_sub,abs_mul,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left (cut_swap l r G w hG) hb.le
theorem ampDiff {s : Finset ι} {m x : ι → ℝ} {B : ℝ}
    (hp : 0 < B) (hb : Traces s m x (B/108904)) (P : Palette) (q r : PPIdx) (d : ℝ) (a : Two) :
    |amplitude s m x P q d a - amplitude s m x P r d a| ≤
      100 * B * |shift q-shift r| := by
  let L := d-shift q
  let R := d-shift r
  let Z := fun q => band s m x P q d a
  let M := volume.restrict (Set.Ioc 0 width)
  let Y := disp q d a
  let X := disp r d a
  have iZ (p : PPIdx) : Integrable (cut (d-shift p) (Z p)) M :=
    ampInt ..
  have hY : Integrable (fun w => |P.wrap (Y+w) - P.wrap (X+w)|) M :=
    ((wrap_integrable P Y).sub (wrap_integrable P X)).abs
  have hE := edge_int L R
  have hU := edge_int (L+width) (R+width)
  have hEU : Integrable (fun w => edge L R w + edge (L+width) (R+width) w) M := hE.add hU
  have hW : Integrable (fun w => (32 * B) * |P.wrap (Y+w) - P.wrap (X+w)|) M :=
    hY.const_mul _
  have hJ : Integrable (fun w => (4 * B) * (edge L R w + edge (L+width) (R+width) w)) M :=
    hEU.const_mul _
  rw [ampEq,ampEq,← integral_sub (iZ q) (iZ r)]
  refine abs_int_bound (fun w => (32 * B) * |P.wrap (Y+w) - P.wrap (X+w)| +
      (4 * B) * (edge L R w + edge (L+width) (R+width) w)) (hW.add hJ) ?_ ?_
  · intro w
    have hzb : |Z r w| ≤ 8 * (4*B) := by
      exact (bandBound hp hb P r d a w).trans (le_of_eq (by ring))
    apply (abs_sub_le _ (cut L (Z r) w) _).trans
    apply add_le_add _ (scaleCut L R (Z r) w (4*B) (by positivity) hzb)
    apply le_trans _ (bandDiff hp hb P q r d a w)
    change |cut L (Z q) w - cut L (Z r) w| ≤ |Z q w - Z r w|
    by_cases hw : w ∈ Set.Ioc L (L+width) <;> simp [cut,hw]
  · rw [integral_add hW hJ, integral_const_mul, integral_const_mul,
      integral_add hE hU]
    have he := edge_total L R
    have hu := edge_total (L+width) (R+width)
    have hy := wrap_dist P X Y
    have h₁ : |L-R| = |shift q - shift r| := by
      rw [show L-R = shift r - shift q by unfold L R; ring,abs_sub_comm]
    have h₂ : Y-X = shift q - shift r := by unfold Y X disp; ring
    rw [add_sub_add_right_eq_sub,h₁] at hu
    rw [h₁] at he
    rw [h₂] at hy
    dsimp only [M]
    apply (add_le_add (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 32*B))
      (mul_le_mul_of_nonneg_left (add_le_add he hu) (by positivity : 0 ≤ 4*B))).trans
    unfold width
    linarith only [mul_nonneg (abs_nonneg (shift q-shift r)) hp.le]
open FlipRect FlipReduction Conjectures.Bsd.SeedEc
end FlipHarm.Walsh.Fine
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipRect FlipGeo FlipReduction
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh.Fine

lemma odd_trace (e : Env) (p : Nat.Primes) {k : ℕ} (hk : Odd k) :
    hue e.flip (p,false) * cos (e.θ p)^k = cos (angle e p)^k := by
  have h : hue e.flip (p,false) * cos (e.θ p) = cos (angle e p) := by
    simpa [angle] using cosine_term e p 1 odd_one
  have hu : hue e.flip (p,false)^k = hue e.flip (p,false) := by
    cases he : e.flip p <;> simp [hue,ppow,he,hk.neg_one_pow]
  rw [← h,mul_pow,hu]
end Fine
end Walsh
end FlipHarm
end
end

-- Prime12
section
noncomputable section
open Real Finset Filter Topology
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler

def cut (e : Env) (N : ℕ) : Finset (Good e) :=
  (range (N+1)).preimage (fun p : Good e => p.val.val)
    ((Subtype.val_injective.comp Subtype.val_injective).injOn)
@[simp] lemma mem_cut {e : Env} (p : Good e) (N : ℕ) :
    p ∈ cut e N ↔ p.val.val ≤ N := by erw [cut,Finset.mem_preimage,mem_range,Nat.lt_succ_iff]
end OddEuler
end PrimePair
end ShortPhase
end
end

-- Exact15
section
noncomputable section
open Filter Finset Real
open Conjectures.Bsd.SeedEc
open ShortPhase.PrimePair.OddEuler FlipRect
namespace ShortPhase.OddKernel

lemma good_image (e : Env) (N : ℕ) :
    (cut e N).image Subtype.val = (primesBelow N true) \ e.bad := by
  ext p
  rw [mem_image,Finset.mem_sdiff,mem_primes]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨by exact_mod_cast (mem_cut q N).mp hq,Or.inl rfl⟩,q.property⟩
  · rintro ⟨⟨h,_⟩,a⟩
    exact ⟨⟨p,a⟩, (mem_cut _ _).mpr (by exact_mod_cast h),rfl⟩
lemma exclude {ι : Type*} [DecidableEq ι] (s b : Finset ι) (f : ι → ℝ)
    {L : ℝ} (hl : 0 ≤ L) (hf : ∀ i, |f i| ≤ L) :
    |∑ i ∈ s, f i - ∑ i ∈ s \ b, f i| ≤ b.card * L := by
  have h : s \ b ⊆ s := sdiff_subset
  rw [← sum_sdiff_eq_sub h]
  have u : s \ (s \ b) ⊆ b := by
    intro i hi
    obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp hi
    exact of_not_not fun h => hb (Finset.mem_sdiff.mpr ⟨hs,h⟩)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s:=s \ (s \ b)) (fun i _ => hf i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card u) hl
end OddKernel
end ShortPhase
end
end

-- GridJoin17
section
noncomputable section
open Real Finset
namespace FlipHarm.Walsh

end FlipHarm.Walsh
end
noncomputable section
open Real Finset
namespace FlipHarm.Walsh

end FlipHarm.Walsh
end
noncomputable section
open Real Finset
namespace FlipHarm.Walsh

variable {κ : Type*}
end FlipHarm.Walsh
end
noncomputable section
open Real Finset
namespace FlipHarm.Walsh

variable {κ : Type*}
end FlipHarm.Walsh
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipRect FlipGeo FlipReduction
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh

def budget (N : ℕ) := (1+log N)^8 * √(N:ℝ)
lemma budget_base (N : ℕ) : √(N:ℝ) ≤ budget N := by
  by_cases h : N = 0
  · simp [h,budget]
  have hl := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
end FlipHarm.Walsh
end
noncomputable section
open Real Finset Conjectures.Bsd.SeedEc ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh

variable {e : Env}
end FlipHarm.Walsh
end
noncomputable section
open Conjectures.Bsd.SeedEc
open Real Finset FlipRect
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh

def total (e : Env) (N k : ℕ) := ∑ p ∈ cut e N, cos (angle e p.val)^k
lemma change_bad (e : Env) (N k : ℕ) :
    |(∑ p ∈ primesBelow N true, cos (angle e p)^k) - total e N k| ≤ e.bad.card := by
  have h := ShortPhase.OddKernel.exclude (primesBelow N true) e.bad
    (fun p => cos (angle e p)^k) (by norm_num : (0:ℝ) ≤ 1)
    (fun p => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  rw [← ShortPhase.OddKernel.good_image e N,sum_image Subtype.val_injective.injOn,mul_one] at h
  exact h
lemma budget_one {N k : ℕ} (hn : 0 < N) (hk : 0 < k) :
    1 ≤ budget N * √(k:ℝ) :=
  one_le_mul_of_one_le_of_one_le
    ((one_le_sqrt.mpr (show 1 ≤ (N:ℝ) by exact_mod_cast hn)).trans (budget_base N))
    (one_le_sqrt.mpr (by exact_mod_cast hk))
end Walsh
end FlipHarm
end
end

-- Local14
section
noncomputable section
open Conjectures.Bsd.SeedEc
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum Polynomial
namespace ShortPhase.PrimePair.OddEuler.SymRep

lemma twisted_good (e : Env) (p : Good e) :
    ((ShortFrob.curve e true).map (Int.castRingHom (ZMod p.val.val))).Δ ≠ 0 := by
  have hprime := Nat.prime_iff_prime_int.mp p.val.prop
  have hd := e.clean_rad p.val p.prop
  have h := e.clean_good p.val p.prop
  exact ShortFrob.smooth (e.rad^2*e.a) (e.rad^3*e.b) p.val h.1 (by
    rw [ShortFrob.disc_twist]
    exact fun d => (hprime.dvd_or_dvd d).elim (fun a => hd (hprime.dvd_of_dvd_pow a)) h.2)
lemma twisted_Q (e : Env) : ((ShortFrob.curve e true).baseChange ℚ).IsElliptic := by
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset e.bad
  have h := twisted_good e ⟨p,hp⟩
  rw [map_Δ] at h
  rw [isElliptic_iff,baseChange,map_Δ,isUnit_iff_ne_zero]
  rw [eq_intCast]
  have hz : (ShortFrob.curve e true).Δ ≠ 0 := fun t => h (by rw [t,map_zero])
  exact_mod_cast hz
end SymRep
end OddEuler
end PrimePair
end ShortPhase
end
end

-- WalkJoin18
section
noncomputable section
open Real Finset Polynomial.Chebyshev
namespace FlipHarm.Walk

variable {ι : Type*} (s : Finset ι) (m θ : ι → ℝ)
def row (t n : ℕ) := ∑ p ∈ s, m p * cos (θ p)^t * symTrace n (θ p)
lemma first (t : ℕ) : 2 * row s m θ (t+1) 0 = row s m θ t 1 := by
  unfold row
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [symTrace,pow_succ]
  ring
lemma recur (t n : ℕ) : 2 * row s m θ (t+1) (n+1) =
    row s m θ t n + row s m θ t (n+2) := by
  unfold row
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [symTrace,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,U_add_two,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,pow_succ]
  ring
def energy (A : ℝ) (t n : ℝ) := (n+1)^3 + (3*t+A^2)*(n+1)
def tilt (u L t n : ℝ) := exp (u*n+t*(u^2/2)-L)
lemma heat (u L t n : ℝ) : tilt u L t (n-1) + tilt u L t (n+1)
    ≤ 2*tilt u L (t+1) n := by
  have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq u)
    (exp_pos (u*n+t*(u^2/2)-L)).le
  rw [cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,← exp_add] at h
  unfold tilt
  convert (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h using 1
  · rw [add_comm];congr 2 <;> ring
  · rw [mul_comm];congr 2;ring
lemma propagate {k : ℕ} {A B u L : ℝ} (ha : 0 < A)
    (h : ∀ n : ℕ, n ≤ k → Odd n →
      2*A*|row s m θ 0 n| ≤ B*energy A 0 n + 2*A*tilt u L 0 n) :
    ∀ t n : ℕ, t+n ≤ k → Odd (t+n) →
      2*A*|row s m θ t n| ≤ B*energy A t n + 2*A*tilt u L t n := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih =>
    intro n hk ho
    have he := mul_le_mul_of_nonneg_left (heat u L t n) (by positivity : 0 ≤ 2*A)
    rw [Nat.cast_succ]
    cases n with
    | zero =>
      have hi := ih 1 (by omega) ho
      have hz : 0 < tilt u L t (-1) := exp_pos _
      have hf := congrArg abs (first s m θ t)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hf
      rw [← hf] at hi
      norm_num only [Nat.cast_one,Nat.cast_zero,zero_add] at hi he ⊢
      unfold energy at *
      linarith [mul_pos ha hz]
    | succ n =>
      have hi := ih n (by omega) (by obtain ⟨j,hj⟩ := ho; exact ⟨j-1,by omega⟩)
      have hj := ih (n+2) (by omega) (by rwa [show t+(n+2)=t+1+(n+1) by omega])
      have hf := mul_le_mul_of_nonneg_left
        (abs_add_le (row s m θ t n) (row s m θ t (n+2))) (by positivity : 0 ≤ 2*A)
      rw [← recur,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hf
      push_cast at hj he ⊢
      rw [show (n:ℝ)+1-1=n by ring,show (n:ℝ)+1+1=n+2 by ring] at he
      unfold energy at *
      linarith
lemma row_zero (n : ℕ) : row s m θ 0 n = ∑ p ∈ s, m p*symTrace n (θ p) := by
  simp [row]
lemma large {N k n : ℕ} (hm : ∑ i ∈ s, |m i| ≤ (N:ℝ)) (hn : n ≤ k) (hk : k ≤ N) :
    |row s m θ 0 n| ≤ ((N:ℝ)+1)^2 := by
  rw [row_zero]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ s, |m p| *((n:ℝ)+1) := by
      refine sum_le_sum fun p _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (ShortPhase.PrimePair.OddEuler.trace_abs n _) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,sq]
      have ht := hn.trans hk
      apply mul_le_mul (hm.trans (by linarith)) (by gcongr) (by positivity) (by positivity)
lemma short_energy (A x : ℝ) (hx : 0 ≤ x) :
    2*A*(x+1)^2 ≤ energy A 0 x := by
  unfold energy
  linarith [mul_nonneg (sq_nonneg (x+1-A)) (by linarith : 0 ≤ x+1)]
end FlipHarm.Walk
end
noncomputable section
open Real Finset
open Conjectures.Bsd.SeedEc FlipRect
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh

lemma short_card (e : Env) (N : ℕ) : (cut e N).card ≤ N := by
  let f := fun p : Good e => p.val.val
  have hi : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have ht : (cut e N).image f ⊆ Ioc 0 N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨p.val.prop.pos,(mem_cut p N).mp hp⟩
  simpa [card_image_of_injective _ hi] using card_le_card ht
end Walsh
end FlipHarm
end
end

-- Window18
section
noncomputable section
open Metric Complex Set Filter Topology
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler

lemma inner_growth {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ F (ball c R))
    (nz : ∀ z ∈ ball c R, F z ≠ 0)
    (bd : ∀ z ∈ ball c R, ‖F z‖ ≤ ‖F c‖ * Real.exp M) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ ∀ z ∈ ball c R,
      HasDerivAt g (logDeriv F z) z ∧ (g z).re ≤ M := by
  have h : DifferentiableOn ℂ (logDeriv F) (ball c R) :=
    (hf.deriv isOpen_ball).div hf nz
  obtain ⟨g,hg,w⟩ := h.isExactOn_ball.with_val_at c 0
  let G := fun z => F z * Complex.exp (-g z)
  have d : ∀ z ∈ ball c R, HasDerivAt G 0 z := by
    intro z hz
    have u := ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (w z hz).neg.cexp
    have e := nz z hz
    convert u using 1
    rw [logDeriv_apply]
    field_simp
    ring
  have a : DifferentiableOn ℂ G (ball c R) :=
    fun z hz => (d z hz).differentiableAt.differentiableWithinAt
  have b : ∀ z ∈ ball c R, fderivWithin ℂ G (ball c R) z = 0 := by
    intro z hz
    rw [fderivWithin_of_isOpen isOpen_ball hz, (d z hz).hasFDerivAt.fderiv]
    simp
  refine ⟨g,hg,fun z hz => ⟨w z hz,?_⟩⟩
  have hc : c ∈ ball c R := mem_ball_self hR
  have eq := (convex_ball c R).is_const_of_fderivWithin_eq_zero a b hz hc
  simp only [G,hg,Complex.exp_zero,Complex.exp_neg,← div_eq_mul_inv,div_one] at eq
  have r := bd z hz
  rw [(div_eq_iff (Complex.exp_ne_zero _)).mp eq,norm_mul,Complex.norm_exp] at r
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left r (norm_pos_iff.mpr (nz c hc)))
lemma inner_estimate {R : ℝ} (hR : 0 < R) (hL : R ≤ 3/2) {F : ℂ → ℂ} {c z : ℂ} {M d : ℝ} (hm : 0 < M) (hd : 0 < d)
    (hz : dist z c ≤ R - d)
    (hf : DifferentiableOn ℂ F (ball c R))
    (nz : ∀ y ∈ ball c R, F y ≠ 0)
    (bd : ∀ y ∈ ball c R, ‖F y‖ ≤ ‖F c‖ * Real.exp M) :
    ‖logDeriv F z‖ ≤ 12*M/d^2 := by
  obtain ⟨g,hg,w⟩ := inner_growth hR hf nz bd
  have a : DifferentiableOn ℂ g (ball c R) :=
    fun y hy => (w y hy).1.differentiableAt.differentiableWithinAt
  let G := fun u => g (u+c)
  have tr : MapsTo (fun u => u+c) (ball 0 R) (ball c R) := by
    intro u hu
    simpa [mem_ball,dist_eq_norm] using hu
  have b : DifferentiableOn ℂ G (ball 0 R) :=
    a.comp (by fun_prop) tr
  have v : MapsTo G (ball 0 R) {u | u.re ≤ M} := fun _ hu => (w _ (tr hu)).2
  have i : closedBall z (d/2) ⊆ ball c R := by
    intro u hu
    apply mem_ball.mpr
    linarith [dist_triangle u z c,mem_closedBall.mp hu]
  have l : ∀ u ∈ sphere z (d/2), ‖g u‖ ≤ 6*M/d := by
    intro u hu
    have r : ‖u-c‖ ≤ R-d/2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle u z c,mem_sphere.mp hu]
    have m : u-c ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
    have e := borelCaratheodory_zero hm b v hR m (by simp [G,hg])
    simp only [G, sub_add_cancel] at e
    apply e.trans
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_le_mul_of_nonneg_right (show ‖u-c‖ ≤ 3/2 by linarith) (show 0 ≤ M*d by positivity), mul_le_mul_of_nonneg_right r hm.le]
  have t := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < d/2)
    (a.diffContOnCl_ball i) l
  rw [(w z (mem_ball.mpr (by linarith))).1.deriv] at t
  exact t.trans_eq (by ring)
/-- Only the finite window separated from the half-line by half the
Perron displacement is used. -/
def margin (N : ℕ) : ℝ := (1/(1+Real.log (2*N))) / 2
theorem inner_strip (e : Env) (n N : ℕ) (hn : 2 ≤ N)
    {C : ℝ} (hC : 0 < C) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (right (1/2)))
    (nz : ∀ z ∈ right (1/2), F z ≠ 0)
    (a : ∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1)
    (b : ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
      ∀ y ∈ ball c (3/2-margin N),
        ‖F y‖ ≤ ‖F c‖ * Real.exp (C*(1+Real.log N)^5*((n:ℝ)+1))) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (rect (edge N) 2 ((N:ℝ)^3)) ∧
      (∀ z ∈ rect (edge N) 2 ((N:ℝ)^3),
        ‖f z‖ ≤ 192*C*(1+Real.log N)^7*((n:ℝ)+1)) ∧
      (∀ z : ℂ, z.re = 2 → |z.im| ≤ (N:ℝ)^3 → f z = logDeriv (globalDen e n) z) := by
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have l := Real.log_nonneg p
  have l' := Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)
  have dm : 0 < margin N := by unfold margin; positivity
  have rm : 0 < 3/2-margin N := by
    unfold margin
    have := one_div_le_one_div_of_le zero_lt_one (by linarith : 1 ≤ 1+Real.log (2*N))
    linarith
  have r : edge N > 1/2 := by unfold edge; exact lt_add_of_pos_right _ (by positivity)
  have k : DifferentiableOn ℂ (logDeriv F) (right (1/2)) :=
    (hF.deriv (right_open _)).div hF nz
  refine ⟨fun z => -logDeriv F z,k.neg.mono (fun z hz => r.trans_le hz.1.1),?_,
    fun z hz _ => agree_inv e n hF a hz⟩
  intro z hz
  rw [norm_neg]
  let c := (2:ℂ)+z.im*I
  have hc : c.re = 2 := by simp [c]
  have ic : c.im = z.im := by simp [c]
  have hr : ball c (3/2-margin N) ⊆ right (1/2) := by
    intro y hy
    have w := Complex.abs_re_le_norm (y-c)
    rw [Complex.sub_re,hc,← dist_eq_norm] at w
    change 1/2 < y.re
    linarith [(abs_le.mp w).1,mem_ball.mp hy]
  have ds : dist z c ≤ 3/2 - margin N - margin N := by
    have ez : z-c = ((z.re-2:ℝ):ℂ) := by apply Complex.ext <;> simp [hc,ic]
    rw [dist_eq_norm,ez,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hz.1.2)]
    have j : edge N ≤ z.re := hz.1.1
    unfold edge at j
    unfold margin
    linarith
  have w := inner_estimate rm (by linarith) (by positivity : 0<C*(1+Real.log N)^5*((n:ℝ)+1))
    dm ds (hF.mono hr)
    (fun y hy => nz y (hr hy)) (b c hc (by rw [ic];exact abs_le.mpr hz.2))
  apply w.trans
  have s : 1+Real.log (2*N) ≤ 2*(1+Real.log N) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show margin N = 1/(2*(1+Real.log (2*N))) by unfold margin; simp only [div_eq_mul_inv,mul_inv_rev];ring,
    div_pow,one_pow,one_div,div_inv_eq_mul,mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s 2)
    (by positivity : 0 ≤ 12 * (C*(1+Real.log N)^5*((n:ℝ)+1))*2^2)).trans
  exact le_of_eq (by ring)
end ShortPhase.PrimePair.OddEuler
end
noncomputable section
open Real Set Filter Metric
open Conjectures.Bsd.SeedEc FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler

def charge_inner (e : Env) (C : ℝ) := 2*e.bad.card + 200*(192*C) + 18*mass₂ e
theorem inside_psi (e : Env) (n N : ℕ) (hn : 2 ≤ N)
    {C : ℝ} (hC : 0 < C) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (right (1/2)))
    (nz : ∀ z ∈ right (1/2), F z ≠ 0)
    (a : ∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1)
    (b : ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
      ∀ y ∈ ball c (3/2-margin N),
        ‖F y‖ ≤ ‖F c‖ * Real.exp (C*(1+Real.log N)^5*((n:ℝ)+1)))
    (k : ℕ) (hk : k ≤ N) :
    |psi e n N k| ≤ charge_inner e C * (1+log N)^8 * exp (log N / 2) * ((n:ℝ)+1) := by
  have hm := mass_nonneg e
  unfold charge_inner
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have l := Real.log_nonneg p
  rw [Real.exp_half,Real.exp_log (by linarith : 0 < (N:ℝ))]
  by_cases z : k = 0
  · subst k
    have w : psi e n N 0 = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right (by have := size_lower i;omega)
    rw [w,abs_zero]
    positivity
  obtain ⟨f,hf,b,a⟩ := inner_strip e n N hn hC hF nz a b
  have q : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have r : (k:ℝ) ≤ N := by exact_mod_cast hk
  have t := right_step e n p q r (by positivity : 0 ≤ 192*C*(1+Real.log N)^7*((n:ℝ)+1)) hf b a
  rw [smooth_closed e n _ N hn (by linarith),smooth_closed e n _ N hn (by linarith),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,good_jump] at t
  have j : 1 ≤ (1+Real.log N)^8*√N := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (by simpa using Real.sqrt_le_sqrt p)
  have w := bad_bound e n k N hn
  unfold sizeBound at w
  have a' := (abs_sub_abs_le_abs_sub (psi e n N k) (goodPsi e n N k)).trans w
  linarith only [a',t,mul_le_mul_of_nonneg_right j (show 0 ≤ mass₂ e*((n:ℝ)+1) by positivity)]
theorem inside_log (e : Env) (n N : ℕ) (hn : 2 ≤ N)
    {C : ℝ} (hC : 0 < C) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (right (1/2)))
    (nz : ∀ z ∈ right (1/2), F z ≠ 0)
    (a : ∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1)
    (b : ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
      ∀ y ∈ ball c (3/2-margin N),
        ‖F y‖ ≤ ‖F c‖ * Real.exp (C*(1+Real.log N)^5*((n:ℝ)+1))) :
    |logSum e n N| ≤ 2 * (charge_inner e C * (1+log N)^8 * √(N:ℝ) * ((n:ℝ)+1)) := by
  have hm := mass_nonneg e
  have hc : 0 ≤ charge_inner e C := by unfold charge_inner; positivity
  have hl := log_natCast_nonneg N
  rw [expand]
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have u := inside_psi e n N hn hC hF nz a b
  simp only [Real.exp_half, Real.exp_log hp] at u
  exact deweight _ _ _ _ (size_upper hn) (by positivity) u
end ShortPhase.PrimePair.OddEuler
end
noncomputable section
open Metric Real Finset Conjectures.Bsd.SeedEc FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler

/-- Only one-sided growth at positive distance from the critical line. -/
def WindowGrowth (n N : ℕ) (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
    ∀ y ∈ ball c (3/2-margin N),
      ‖F y‖ ≤ ‖F c‖ * Real.exp (C*((n:ℝ)+1)*(1+Real.log N)^5*((n:ℝ)+1))
def stripCharge (e : Env) (C : ℝ) := 2*charge_inner e C+2+e.bad.card
theorem prime_at (e : Env) (n N : ℕ) (hn : 2 ≤ N)
    {C : ℝ} (hC : 0 < C) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (right (1/2)))
    (nz : ∀ z ∈ right (1/2), F z ≠ 0)
    (a : ∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1)
    (b : WindowGrowth n N F C) :
    |∑ p ∈ cut e N, symTrace n (angle e p.val)| ≤
       stripCharge e C * Walsh.budget N * ((n:ℝ)+1)^2 := by
  have hi := inside_log e n N hn (by positivity : 0 < C*((n:ℝ)+1)) hF nz a b
  have hx := ShortPhase.OddKernel.exclude (primesBelow N true) e.bad
    (fun p => symTrace n (angle e p)) (by positivity : 0 ≤ (n:ℝ)+1)
    (fun p => trace_abs n _)
  rw [← ShortPhase.OddKernel.good_image e N,sum_image Subtype.val_injective.injOn] at hx
  have hl := log_natCast_nonneg N
  have hm := mass_nonneg e
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh := higher_bound e n hl
  rw [exp_half,exp_log (by linarith : 0 < (N:ℝ))] at hh
  have hh' : log (N:ℝ)*√(N:ℝ) ≤ Walsh.budget N := by
    unfold Walsh.budget
    gcongr
    exact (show log (N:ℝ) ≤ 1+log N by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))
  have hb : 1 ≤ Walsh.budget N := (one_le_sqrt.mpr hp).trans (Walsh.budget_base N)
  have hj : 1 ≤ ((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcharge : charge_inner e (C*((n:ℝ)+1)) ≤ charge_inner e C * ((n:ℝ)+1) := by
    unfold charge_inner
    nlinarith [Nat.cast_nonneg (α:=ℝ) e.bad.card]
  have hs : 1 ≤ Walsh.budget N * ((n:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le hb hj
  rw [logSum] at hi
  have h1 := mul_le_mul_of_nonneg_right hcharge
    (show 0 ≤ Walsh.budget N*((n:ℝ)+1) from zero_le_one.trans hs)
  have h2 := mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (n:ℝ)+1)
  have h3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (e.bad.card:ℝ)*((n:ℝ)+1))
  have h4 := mul_le_mul_of_nonneg_left hj (zero_le_one.trans hs)
  unfold stripCharge
  unfold Walsh.budget at h1 h2 h3 h4 ⊢
  rw [abs_le] at hi hx hh ⊢
  constructor <;> linarith only [hi.1,hi.2,hx.1,hx.2,hh.1,hh.2,h1,h2,h3,h4]
end OddEuler
end PrimePair
end ShortPhase
end
end

-- SoftCut21
section
noncomputable section
open Real Finset Conjectures.Bsd.SeedEc FlipRect ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh.Fine

def Within (e : Env) (Q : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, Odd k → Q N k →
    |total e N k| ≤ C*budget N*tariff k
lemma sqrt_tariff (k : ℕ) : √(k:ℝ) ≤ tariff k :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (frac_pos _).le)
lemma tariff_budget {N k : ℕ} (hn : 2 ≤ N) (hk : Odd k) :
    1 ≤ budget N*tariff k :=
  (budget_one (by omega : 0 < N) hk.pos).trans
    (mul_le_mul_of_nonneg_left (sqrt_tariff _) ((sqrt_nonneg _).trans (budget_base N)))
end Fine
end Walsh
end FlipHarm
end
end

-- Complete16
section
noncomputable section
open Finset Filter Real FlipRect
open FlipBank FlipReduction Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open ShortPhase.PrimePair.OddEuler
open ShortPhase
namespace FlipHarm.Sixth

lemma floor_count {t d : ℝ} (hd : 8 ≤ d)
    (lo : d-1 ≤ t) (b : Bool) :
    ∃ N : ℕ, 2 ≤ N ∧ (N:ℝ) ≤ exp t ∧ exp (d-2) ≤ N ∧
      primesBelow (exp t) b = primesBelow (N:ℝ) true := by
  have h : exp (d-2) + 1 ≤ exp t := by
    have w := exp_le_exp.mpr (show (d-2) + 1 ≤ t by linarith)
    rw [exp_add] at w
    nlinarith [Real.add_one_le_exp (1:ℝ),Real.add_one_le_exp (d-2)]
  have h2 : 2 ≤ exp (d-2) := by linarith [Real.add_one_le_exp (d-2)]
  have ex : ∃ N : ℕ, exp t - 1 ≤ N ∧ (N:ℝ) ≤ exp t ∧
      primesBelow (exp t) b = primesBelow (N:ℝ) true := by
    cases b
    · have j : 1 < ⌈exp t⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
      refine ⟨⌈exp t⌉₊-1,?_,(Nat.lt_ceil.mp (by omega)).le,?_⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ ⌈exp t⌉₊),Nat.cast_one]
        linarith [Nat.le_ceil (exp t)]
      · ext p
        simp only [mem_primes,Bool.false_eq_true,false_or,true_or,and_true,Nat.cast_le]
        rw [and_iff_right_of_imp (fun z => le_of_lt z), ← Nat.lt_ceil]
        omega
    · refine ⟨⌊exp t⌋₊,by linarith [Nat.lt_floor_add_one (exp t)], Nat.floor_le (exp_pos _).le,?_⟩
      ext p
      simp [mem_primes,Nat.le_floor_iff (exp_pos t).le]
  obtain ⟨N,l,r,a⟩ := ex
  exact ⟨N,by exact_mod_cast (show (2:ℝ) ≤ N by linarith),r,by linarith,a⟩
end FlipHarm.Sixth
end
noncomputable section
open Finset Real Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Sixth
theorem weight_sum {d : ℝ} (hd : 1 ≤ d) :
    ∑ q ∈ FlipRect.zone d, weight q ≤ Real.log 4 * Real.exp ((d+3)/2) := by
  let X := exp (d+1)
  have hx : 1 ≤ X := one_le_exp_iff.mpr (by linarith [hd])
  let B := exp ((1-d)/2)
  have hb : 0 ≤ B := (exp_pos _).le
  have hz (q : PPIdx) (h : q ∈ FlipRect.zone d) :
      q.2 = false ∧ |d - shift q| ≤ 1 := by
    simp only [FlipRect.zone,mem_filter,patch,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,sub_zero] at h
    exact ⟨h.2,h.1.2⟩
  have hinj : Set.InjOn (fun q : PPIdx => q.1.val) ↑(FlipRect.zone d) := by
    intro q hq r hr h
    exact Prod.ext (Subtype.ext h) ((hz q hq).1.trans (hz r hr).1.symm)
  have hh : (FlipRect.zone d).image (fun q => q.1.val) ⊆
      (Ioc 0 ⌊X⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨q.1.property.pos,Nat.le_floor ?_⟩,q.1.property⟩
    have hp : 0 < (q.1.val:ℝ) := by exact_mod_cast q.1.property.pos
    apply (log_le_iff_le_exp hp).mp
    have ht := (abs_le.mp (hz q hq).2).1
    simp only [shift,ppow,(hz q hq).1, Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul,
      logp] at ht
    linarith
  calc
    _ ≤ ∑ q ∈ FlipRect.zone d, logp q.1 * B := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ?_) (logp_pos _).le
      linarith [(abs_le.mp (hz q hq).2).2]
    _ ≤ Chebyshev.theta X * B := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hb
      unfold Chebyshev.theta
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh ?_)
      · rw [sum_image hinj]
        exact le_rfl
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    _ ≤ log 4 * X * B := mul_le_mul_of_nonneg_right
      (Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hx)) hb
    _ = _ := by unfold X B; rw [mul_assoc,← exp_add]; ring_nf
end FlipHarm.Sixth
noncomputable section
open Filter Finset Real FlipRect
open FlipBank FlipBank.Angle FlipReduction
open Conjectures.Bsd.SeedEc Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Sixth

lemma hue_unit (e : Env) (q : PPIdx) : |hue e.flip q| = 1 := by
  unfold hue
  rw [abs_pow]
  split <;> simp
end Sixth
end FlipHarm
end
end
end
