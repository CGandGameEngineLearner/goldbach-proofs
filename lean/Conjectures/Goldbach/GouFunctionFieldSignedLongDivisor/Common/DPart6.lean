import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart5

/- DoubleSigns -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

def outerCut (n : ℕ) : ℕ := 89*n/100

def outerTail (n : ℕ) (N : F[X]) : ℝ := secondBlock n N (outerCut n)

theorem outerCut_le (n : ℕ) : outerCut n ≤ n := by unfold outerCut;omega

theorem high_outer (n : ℕ) : highCut n ≤ outerCut n := by unfold highCut outerCut;omega

set_option maxRecDepth 4096 in
theorem two660 {r : ℝ} (hr : Huge r) : (2:ℝ)^660 ≤ r := by
  apply le_trans _ hr.le
  rw [show 660 = 33*20 by decide,show 200 = 10*20 by decide,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

set_option maxRecDepth 4096 in
theorem outer_power {r : ℝ} (hr : Huge r) (hj : j ≤ outerCut n) :
    (2:ℝ)^(8*n) * (r^j * r^(((n-j:ℕ):ℝ)/2)) ≤ target r n := by
  have hq : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have hp : 0 < r := zero_lt_one.trans_le hq
  have hm : (2:ℝ)^(8*n) ≤ r^(8*(n:ℝ)/660) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) (two660 hr)
      (by positivity : 0 ≤ 8*(n:ℝ)/660))
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast (2:ℝ) (8*n)]
    apply le_of_eq; congr 1; push_cast; ring
  have hu : 100*(j:ℝ) ≤ 89*n := by
    exact_mod_cast (show 100*j ≤ 89*n by unfold outerCut at hj;omega)
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [target,← Real.rpow_natCast r j,Nat.cast_sub (hj.trans (outerCut_le n)),
    ← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith [Nat.cast_nonneg (α:=ℝ) n])

set_option maxRecDepth 4096 in
theorem outer_budget {r : ℝ} (hr : Huge r) (hj : j ≤ outerCut n) :
    ((n:ℝ)+1)^2 * (r^j * (2*((n:ℝ)+1) +
        apBudget n * (Real.sqrt r * r^(((n-j:ℕ):ℝ)/2)))) ≤
      (2^14 + 2^28 * Real.sqrt r) * target r n := by
  have hq : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have hp : 0 < r := zero_lt_one.trans_le hq
  have hu : ((n:ℝ)+1)^4 ≤ 2^13 * (2:ℝ)^n := by
    have h := fourth_small (n+1)
    rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) n] at h
    linarith
  have hm : ((n:ℝ)+1)^3 ≤ 2^13 * (2:ℝ)^n :=
    (pow_le_pow_right₀ (by simp) (by decide : 3 ≤ 4)).trans hu
  have ht := outer_power hr hj
  have hb := Real.one_le_rpow hq (by positivity : 0 ≤ ((n-j:ℕ):ℝ)/2)
  have he : (2:ℝ)^n * r^j ≤ target r n :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show n ≤ 8*n by omega))
      (le_mul_of_one_le_right (by positivity) hb) (by positivity) (by positivity)).trans ht
  have h₁ : ((n:ℝ)+1)^3 * r^j ≤ 2^13 * target r n := (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r^j)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left he (by positivity))
  have h₂ : ((n:ℝ)+1)^4 * (2^(7*n)*(r^j*r^(((n-j:ℕ):ℝ)/2))) ≤ 2^13 * target r n := (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ 2^(7*n)*(r^j*r^(((n-j:ℕ):ℝ)/2)))).trans
    (by rw [mul_assoc,← mul_assoc ((2:ℝ)^n),← pow_add,show n+7*n=8*n by omega]
        exact mul_le_mul_of_nonneg_left ht (by positivity))
  unfold apBudget
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg r)]

set_option maxRecDepth 4096 in
theorem outer_head (ho : Odd (Fintype.card F)) (hr : Huge (q F)) (hn : 2 ≤ n)
    (hN : N ∈ M F (n+1)) :
    |selectedHead n N (outerCut n) + q F ^ n * seriesCut (outerCut n) N| ≤
      (2^14 + 2^28 * Real.sqrt (q F)) * target (q F) n := by
  have hq : 4 ≤ q F := le_trans (by norm_num) (large_field hr)
  let h := outerCut n
  have hh : h ≤ n := outerCut_le n
  have hp : 0 < q F := by unfold q;positivity
  have ht := target_pos hp n
  have hc : ((range (h+1)).card : ℝ) ≤ (n:ℝ)+1 := by
    rw [card_range]
    exact_mod_cast Nat.succ_le_succ hh
  have heq : selectedHead n N h + q F ^ n * seriesCut h N =
      -(∑ j ∈ range (h+1), (j:ℝ) * (piece n N j - q F ^ n * mainSlice N j)) := by
    rw [selectedHead,seriesCut]
    simp only [mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (q F ^ n)]
    ring
  rw [show outerCut n = h from rfl,heq,abs_neg]
  let e := (2^14 + 2^28 * Real.sqrt (q F)) * target (q F) n / ((n:ℝ)+1)^2
  have he0 : 0 ≤ e := by unfold e; positivity
  calc
    _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*e) := by
      apply abs_sum_card (by positivity) hc
      intro j hj
      have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjn := hj'.trans hh
      by_cases hj0 : j = 0
      · rw [hj0,Nat.cast_zero,zero_mul,abs_zero]; positivity
      apply abs_weight (by positivity) (by exact_mod_cast hjn.trans (Nat.le_succ _))
      rw [le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2),mul_comm]
      have hq' : (2:ℝ)^24 < q F := lt_trans (by norm_num : (2:ℝ)^24 < 10^200) hr
      have h₁ : 1 ≤ q F := by linarith
      have ha := ap_to_piece h₁ (mem_M.mp hN) hjn
        (fun _ hc => ap_uniform ho hq' hn (by omega) hjn hc)
      exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (outer_budget hr hj')
    _ = _ := by unfold e; field_simp

set_option maxRecDepth 4096 in
theorem outer_approx (ho : Odd (Fintype.card F)) (hr : Huge (q F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1),
    |deltaG n N - selectedTail n N (outerCut n)| ≤ C * target (q F) n := by
  have hq : 4 ≤ q F := le_trans (by norm_num) (large_field hr)
  have hp : 1 ≤ q F := by linarith
  let C := (2^14 + 2^28 * Real.sqrt (q F))
  have hC : 0 < C := by unfold C;positivity
  refine ⟨1+C+3*Real.exp 8,by positivity,fun n hn N hN => ?_⟩
  have h1 : |original n N - restricted n N| ≤ 1 * target (q F) n := by
    rw [one_mul]
    exact (bad_original (mem_M.mp hN)).trans ((le_mul_of_one_le_right (by positivity)
      (GFG.scale_one hp n)).trans (scale_le hr n 2 (by decide)))
  have h2 := outer_head ho hr hn hN
  have h3 := euler_adapted hr (by unfold outerCut;omega) (outerCut_le n) (mem_M.mp hN)
  rw [selected_head hN (outerCut_le n)] at h1
  rw [deltaG,add_mul,add_mul]
  exact (le_of_eq (congrArg abs (by ring))).trans
    ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h1 h2)) h3))

set_option maxRecDepth 4096 in
theorem outer_error (ho : Odd (Fintype.card F)) (hr : Huge (q F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1),
    |deltaG n N - outerTail n N| ≤ C * target (q F) n := by
  obtain ⟨A,hA,ha⟩ := outer_approx ho hr
  obtain ⟨B,hB,hb⟩ := first_block (F:=F) (le_trans (by norm_num) (large_field hr))
  refine ⟨A+B,by positivity,fun n hn N hN => ?_⟩
  have h₁ := ha n hn N hN
  have h₂ := hb n hn N hN _ (high_outer n)
  rw [selected_blocks hN] at h₁
  rw [outerTail,add_mul]
  exact (le_of_eq (congrArg abs (by ring))).trans ((abs_add_le ..).trans (add_le_add h₁ h₂))

set_option maxRecDepth 4096 in
theorem outerTail_iff (ho : Odd (Fintype.card F)) (hr : Huge (q F)) :
    HasUniformBound F deltaG ↔ HasUniformBound F outerTail := by
  obtain ⟨A,hA,h⟩ := outer_error ho hr
  constructor
  · apply has_bound_of_diff hA.le
    intro n hn N hN
    rw [abs_sub_comm]; exact h n hn N hN
  · exact has_bound_of_diff hA.le h

def signedClass (l : ℕ) (D c Q z B : F[X]) : ℝ :=
  ∑ w ∈ box F l with D ∣ c + Q*w, mu (c + Q*w) * mu (z - B*w)

theorem class_box (hD : D.Monic) (hq : IsCoprime D Q) (ha : a ∈ box F l)
    (he : D ∣ c + Q*a) :
    (box F l).filter (fun w => D ∣ c + Q*w) =
      ((box F (l-D.natDegree)).image fun v => a + D*v) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    have h : D ∣ w-a := hq.dvd_of_dvd_mul_left (by
      rw [mul_sub,← add_sub_add_left_eq_sub (Q*w) (Q*a) c]
      exact dvd_sub hc he)
    have hv := mem_filter.mpr ⟨box_difference hw ha,h⟩
    rw [box_factors hD] at hv
    obtain ⟨v,hv,hx⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨v,hv,by rw [hx,add_sub_cancel]⟩
  · intro hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hx : D*v ∈ box F l := by
      have hg := (box_factors hD l).symm ▸
        (mem_image.mpr ⟨v,hv,rfl⟩ : D*v ∈ (box F (l-D.natDegree)).image (fun v => D*v))
      exact (mem_filter.mp hg).1
    refine mem_filter.mpr ⟨box_add_mem ha hx,?_⟩
    rw [mul_add,← add_assoc]
    exact dvd_add he (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem signedClass_run (hD : D.Monic) (hq : IsCoprime D Q) (ha : a ∈ box F l)
    (he : D ∣ c + Q*a) (z B : F[X]) :
    signedClass l D c Q z B =
      signRun (l-D.natDegree) (c+Q*a) (Q*D) (z-B*a) (-(B*D)) := by
  rw [signedClass,class_box hD hq ha he,sum_image,signRun]
  · refine sum_congr rfl fun v hv => ?_
    rw [mul_add,mul_add,neg_mul,← sub_eq_add_neg,← mul_assoc,← mul_assoc,add_assoc,sub_sub]
  · exact fun _ _ _ _ h => mul_left_cancel₀ hD.ne_zero (add_left_cancel h)

theorem class_expansion (hN : IsMonicOfDegree N d) (l : ℕ) (Q B c z : F[X]) :
    affineSum l N Q B c z true =
    ∑ D ∈ monDiv d N, mu D * signedClass l D c Q z B := by
  have h (y : F[X]) : (if IsCoprime y N then (1:ℝ) else 0) =
      ∑ u ∈ monDiv d N with u ∣ y, mu u := by
    apply Complex.ofReal_injective
    simpa only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      Complex.ofReal_sum] using sieve_dvd hN y
  unfold affineSum signedClass
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm (s:=monDiv d N)]
  refine sum_congr rfl fun w hw => ?_
  have hw' := h (c+Q*w)
  rw [sum_filter] at hw'
  simp only [mul_ite,mul_zero,ite_true]
  rw [← show _ = ∑ D ∈ monDiv d N, if D ∣ c+Q*w then
        mu D * (mu (c+Q*w) * mu (z-B*w)) else 0 by
      simpa only [sum_mul,ite_mul,zero_mul] using
        congrArg (· * (mu (c+Q*w)*mu (z-B*w))) hw']
  simp

theorem trace_fraction (n : ℕ) : (16:ℝ)^(7*(n:ℝ)/12) ≤ (2:ℝ)^(2*n) * 2^(n/2+1) := by
  rw [← pow_add,show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast (2:ℝ) (2*n+(n/2+1))]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h : (n:ℝ) ≤ 2*(↑(n/2):ℝ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem signMass_refined (l n : ℕ) :
    signMass l n ≤ (2:ℝ)^22 * 2^(6*n+l) := by
  have hd : (n:ℝ)+1 ≤ 2*2^(n/2) := by
    have h : (n:ℝ) + 1 ≤ 2*((↑(n/2):ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 2*(n/2+1) by omega)
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self (n:=n/2))
      (by norm_num))
  have ht : traceCost l n ≤ 32768 * (2:ℝ)^(6*n+l) := by
    unfold traceCost
    have hp := trace_fraction n
    calc
      _ ≤ (2*2^(n/2)) * (2*2^l*(2^(2*n)*2^(n/2+1))*(4^n*(4096*2^n))) := by gcongr
      _ = 32768 * (2:ℝ)^(n/2+(l+(2*n+n/2)+(2*n+n))) := by
        rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
        simp only [pow_add,pow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by omega)) (by norm_num)
  have hp : 0 ≤ traceCost l n := by unfold traceCost; positivity
  have hq : 1 ≤ (2:ℝ)^(6*n+l) := one_le_pow₀ (by norm_num)
  unfold signMass
  linarith [(Nat.floor_le hp).trans ht]

variable {H : ℝ}

theorem outer_width (hj : outerCut n < j) (hj' : j ≤ n+1)
    (hk : rayCut n < k) (hk' : k ≤ n) :
    j = n-k + GFG.width j (n-k)+1 ∧ k = n+1-j + GFG.width j (n-k) ∧
    n-k+(n+1-j)+GFG.width j (n-k) = n ∧
    69*(n+1) ≤ 200*GFG.width j (n-k)+200 := by
  unfold outerCut at hj
  unfold rayCut at hk
  unfold GFG.width
  omega

end
end GFGStep
end

/- TraceMassClass -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {l D : ℕ} {a' y : K[X]} {A : ℝ}

omit [Fintype K] in
theorem sub_deg {f : K[X]} (hf : IsMonicOfDegree f n) (hc : IsMonicOfDegree c n)
    (hj : 0 < n) (he : f.nextCoeff = c.nextCoeff) : (f-c).degree < ↑(n-1) := by
  by_cases h : f = c
  · rw [h,sub_self,degree_zero];exact WithBot.bot_lt_coe _
  have hd := hf.natDegree_sub_lt hj.ne' hc
  have hz : (f-c).coeff (n-1) = 0 := by
    simp only [Polynomial.nextCoeff,hf.natDegree_eq,hc.natDegree_eq,ite_eq_right hj.ne'] at he
    rw [coeff_sub, he,sub_self]
  rw [← natDegree_lt_iff_degree_lt (sub_ne_zero.mpr h)]
  have hn : (f-c).natDegree ≠ n-1 := by
    intro h'
    rw [← h',coeff_natDegree] at hz
    exact (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr h)) hz
  omega

theorem class_sign (hg : g.Monic) (hc : IsMonicOfDegree c (g.natDegree + (l+1))) :
    run (g.natDegree+(l+1)) g c c.nextCoeff = ∑ w ∈ box K l, GFG.mu (c+g*w) := by
  symm
  apply sum_bij (fun w _ => c+g*w)
  · intro w hw
    have hd : (g*w).degree < ↑(g.natDegree+l) := by
      by_cases h : w = 0
      · rw [h,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
      have h' := (natDegree_lt_iff_degree_lt h).mpr (mem_box.mp hw)
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hg.ne_zero h),natDegree_mul hg.ne_zero h]
      omega
    have hd' : (g*w).degree < ↑(g.natDegree+(l+1)) := hd.trans
      (WithBot.coe_lt_coe.mpr (show g.natDegree+l < g.natDegree+(l+1) by omega))
    refine mem_filter.mpr ⟨translate_M (mem_M.mpr hc) hd',by rw [add_sub_cancel_left]; exact dvd_mul_right _ _,?_⟩
    rw [next_translate hc (by omega) hd',show g.natDegree+(l+1)-1 = g.natDegree+l by omega,
      coeff_eq_zero_of_degree_lt hd,add_zero]
  · exact fun _ _ _ _ h => mul_left_cancel₀ hg.ne_zero (add_left_cancel h)
  · intro f hf
    obtain ⟨hf,hdiv, he⟩ := mem_classes.mp hf
    obtain ⟨w,hw⟩ := hdiv
    have hd := sub_deg hf hc (by omega) he
    rw [hw,show g.natDegree+(l+1)-1 = g.natDegree+l by omega] at hd
    refine ⟨w,mem_box.mpr ?_,by rw [← hw,add_sub_cancel]⟩
    by_cases h : w = 0
    · rw [h,degree_zero]; exact WithBot.bot_lt_coe _
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hg.ne_zero h),natDegree_mul hg.ne_zero h] at hd
    exact (natDegree_lt_iff_degree_lt h).mp (by omega)
  exact fun _ _ => rfl

theorem abs_class_sign (hg : g.Monic) (hc : IsMonicOfDegree c (g.natDegree + (l+1))) :
    |signRun l c g X 0| = |run (g.natDegree+(l+1)) g c c.nextCoeff| := by
  simp only [signRun,zero_mul,add_zero,← sum_mul,abs_mul,mu_X_abs,mul_one,class_sign hg hc]

theorem class_growth (ho : Odd (Fintype.card K)) (hm : 1 ≤ g.natDegree)
    (hg : g.Monic) (hs : Squarefree g)
    (hc : IsMonicOfDegree c (g.natDegree + (l+1))) (ha : IsCoprime c g)
    (ht : g.natDegree + (l+1) < ringChar K * (g.natDegree+1)) :
    SignGrowth l c g X 0 ((l+1:ℝ)/2) := by
  have hp := CharP.char_is_prime K (ringChar K)
  let : Fact (Nat.Prime (ringChar K)) := ⟨hp⟩
  obtain ⟨A,hA,h⟩ := absolute (hp.odd_of_ne_two (odd_char ho)) hm (by omega) ht
  refine ⟨A,hA,?_⟩
  intro E _ _ ι
  let : CharP E (ringChar K) := charP_of_injective_ringHom ι.injective _
  have hs' : Squarefree (g.map ι) := PerfectField.separable_iff_squarefree.mp
    ((PerfectField.separable_iff_squarefree.mpr hs).map)
  have hc' : IsMonicOfDegree (c.map ι) ((g.map ι).natDegree + (l+1)) :=
    ⟨by rw [natDegree_map,natDegree_map,hc.natDegree_eq],hc.monic.map _⟩
  rw [Polynomial.map_X,Polynomial.map_zero,abs_class_sign (hg.map ι) hc',natDegree_map]
  apply (h E _ _ _ (hg.map ι) (natDegree_map _) hs' (ha.map (Polynomial.mapRingHom ι))).trans
  rw [Nat.add_sub_cancel_left,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  unfold q
  push_cast
  exact le_of_eq (by ring_nf)

theorem class_mass (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hm : 1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (hc : IsMonicOfDegree c (g.natDegree + (l+1))) (ha : IsCoprime c g)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : g.natDegree + (l+1) ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |run (g.natDegree+(l+1)) g c c.nextCoeff| ≤
    2^28 * 2^(8*D) * Real.sqrt (q K) ^ (l+1) := by
  have hc' : FormDegree l (g.natDegree+(l+1)) c g := ⟨by omega,hc,.inr (by omega)⟩
  have hz : FormDegree l 1 (X:K[X]) 0 := ⟨le_rfl,isMonicOfDegree_X _,.inl rfl⟩
  let r := D+D/6+1
  have h₁ : g.natDegree+(l+1)+1 ≤ r := by unfold r;omega
  have h₂ : 2*l ≤ r := by unfold r;omega
  rw [← abs_class_sign hg hc]
  apply (signRun_bound ho hq hc' hz h₁ h₂
    (class_growth ho hm hg hs hc ha (by omega))).trans
  have hq' : 0 ≤ q K := by unfold q;positivity
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq',
    show 1 / (2:ℝ) * ↑(l+1) = (l+1:ℝ)/2 by push_cast;ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (signMass_refined l r).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold r;omega)

theorem class_replace (hc : c ∈ classes n g a b) :
    run n g a b = run n g c c.nextCoeff := by
  apply sum_congr _ fun _ _ => rfl
  obtain ⟨_,hdvd,rfl⟩ := mem_classes.mp hc
  ext f
  simp only [mem_classes]
  have he : g ∣ f-a ↔ g ∣ f-c :=
    ⟨fun h => by simpa using dvd_sub h hdvd,fun h => by simpa using dvd_add h hdvd⟩
  rw [he]

theorem class_bound (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hm : 1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (b : K)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : n ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |run n g a b| ≤ 2^28 * 2^(8*D) * Real.sqrt (q K) ^ (n-g.natDegree) := by
  by_cases hn : n ≤ g.natDegree
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero,mul_one]
    have h : |run n g a b| ≤ 1 := by
      by_cases h : n = 0
      · simpa [h] using run_trivial n g a b
      exact run_last (by omega) (by omega) _ _
    exact h.trans (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num)))
  obtain ⟨r,hr'⟩ : ∃ r, n = g.natDegree + (r+1) := ⟨n-g.natDegree-1,by omega⟩
  subst n
  rw [Nat.add_sub_cancel_left]
  by_cases h : (classes (g.natDegree+(r+1)) g a b).Nonempty
  · obtain ⟨c,hc⟩ := h
    rw [class_replace hc]
    obtain ⟨hc,hf,_⟩ := mem_classes.mp hc
    exact class_mass ho hq hm hg hs hc (unit_of_dvd_sub ha hf) ht hD hr
  rw [run,not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero]
  positivity

end Label

end
end GFGStep
end

/- ClassSieve -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {l D : ℕ} {a' y : K[X]} {A : ℝ}

variable {P N T : K[X]}

def gated (n : ℕ) (g a : K[X]) (b : K) (N : K[X]) : ℝ :=
  ∑ f ∈ classes n g a b, if IsCoprime f N then GFG.mu f else 0

theorem gated_diff (hp : GFGSeries.Good P)
    (n : ℕ) (g a : K[X]) (b : K) (T : K[X]) :
    gated n g a b T - gated n g a b (P*T) =
    ∑ f ∈ classes n g a b with P ∣ f, if IsCoprime f T then GFG.mu f else 0 := by
  rw [gated,gated,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro f _
  rw [IsCoprime.mul_right_iff,isCoprime_comm (x:=f) (y:=P),hp.2.coprime_iff_not_dvd]
  split_ifs <;> simp_all

theorem gated_change (hp : GFGSeries.Good P)
    (he : ∀ f, g ∣ P*f-a ↔ g ∣ f-c) (n : ℕ) (b : K) (T : K[X]) :
    gated (P.natDegree+n) g a b T - gated (P.natDegree+n) g a b (P*T) =
      if IsCoprime P T then -gated n g c (b-P.nextCoeff) (P*T) else 0 := by
  rw [gated_diff hp,mul_fiber hp.1 he,gated]
  by_cases ht : IsCoprime P T
  · rw [ite_eq_left ht,← sum_neg_distrib]
    apply sum_congr rfl
    intro f hf
    rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,mu_mul_prime hp (mem_classes.mp hf).1.monic]
    split_ifs <;> simp_all
  rw [ite_eq_right ht]
  exact sum_eq_zero fun f _ => by rw [IsCoprime.mul_left_iff,ite_eq_right (by tauto)]

theorem gated_same (hp : GFGSeries.Good P) (ha : IsCoprime a g)
    (h : ¬(IsCoprime g P ∧ P.natDegree ≤ n)) (b : K) (T : K[X]) :
    gated n g a b T - gated n g a b (P*T) = 0 := by
  rw [gated_diff hp]
  apply sum_eq_zero
  intro f hf
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  obtain ⟨h₁,h₂,_⟩ := mem_classes.mp hf
  exact (h ⟨(unit_of_dvd_sub ha h₂).symm.of_isCoprime_of_dvd_right hd,
    (natDegree_le_of_dvd hd h₁.ne_zero).trans_eq h₁.natDegree_eq⟩).elim

theorem gated_bound (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hm : 1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (b : K) (hN : N.Monic)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : n ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |gated n g a b N| ≤ 2^(n+N.natDegree) *
      (2^28 * 2^(8*D) * Real.sqrt (q K) ^ (n-g.natDegree)) := by
  have hq₁ : 1 ≤ Real.sqrt (q K) := sqrt_ge_one K
  induction N using WellFounded.induction (measure (fun f : K[X] => f.natDegree)).wf
      generalizing n a b with
  | h N ih =>
    by_cases h : IsUnit N
    · rw [hN.eq_one_of_isUnit h]
      simp only [gated,isCoprime_one_right,ite_true]
      exact (class_bound ho hq hm hg hs ha b ht hD hr).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    obtain ⟨P,hP,hp,T,rfl⟩ := exists_monic_irreducible_factor N h
    have hpp : GFGSeries.Good P := ⟨hP,hp⟩
    have hT := hP.of_mul_monic_left hN
    have ht' : T.natDegree+1 ≤ (P*T).natDegree := by
      rw [hP.natDegree_mul hT];have := hpp.pos;omega
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ihn =>
      let A : ℝ := 2^(n+(P*T).natDegree-1) *
        (2^28 * 2^(8*D) * Real.sqrt (q K) ^ (n-g.natDegree))
      have hA : 0 ≤ A := by unfold A; positivity
      have hf : |gated n g a b T| ≤ A := by
        refine (ih T (show T.natDegree < (P*T).natDegree from ht') ha b hT hD).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
      have hx : |gated n g a b T - gated n g a b (P*T)| ≤ A := by
        by_cases h : IsCoprime g P ∧ P.natDegree ≤ n
        · obtain ⟨c,hc,he⟩ := inverse_class ha h.1
          have hi := gated_change hpp he (n-P.natDegree) b T
          rw [Nat.add_sub_of_le h.2] at hi
          rw [hi]
          split
          · rw [abs_neg]
            have hl := Nat.sub_lt (hpp.pos.trans_le h.2) hpp.pos
            refine (ihn (n-P.natDegree) hl hc _ (by omega)).trans ?_
            unfold A
            gcongr <;> try norm_num
            omega
          simpa using hA
        rw [gated_same hpp ha h,abs_zero];exact hA
      have hh := abs_sub (gated n g a b T) (gated n g a b T - gated n g a b (P*T))
      rw [sub_sub_cancel] at hh
      refine hh.trans ((add_le_add hf hx).trans_eq ?_)
      unfold A
      rw [← add_mul,← two_mul,← pow_succ',Nat.sub_add_cancel (by omega)]

end Label

end
end GFGStep
end

/- SlopeFibers -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

open FqtBezoutUnitsAndProgressionAvgAux
variable [DecidableEq F] {V A h u v S x y : F[X]}

open TgfqtLongProof FqtPellet TgfqtLongProof.Shift

omit [Fintype F] [DecidableEq F] in
theorem slope_quotient (hl : 0 < l) (hb : IsMonicOfDegree B m)
    (hz : IsMonicOfDegree z (m+l)) :
    ∃ t u : F[X], IsMonicOfDegree t l ∧ (u = 0 ∨ u.natDegree < B.natDegree) ∧ u+B*t=z := by
  let u := z %ₘ B
  have hu : u = 0 ∨ u.natDegree < B.natDegree := by
    by_cases he : u = 0
    · exact Or.inl he
    have hd : u.degree < B.degree := degree_modByMonic_lt z hb.monic
    rw [degree_eq_natDegree he,degree_eq_natDegree hb.ne_zero] at hd
    exact Or.inr (by exact_mod_cast hd)
  have hv : u.natDegree < m+l := by
    rcases hu with he|he
    · rw [he,natDegree_zero]; omega
    · rw [hb.natDegree_eq] at he; omega
  have h := modByMonic_add_div z B
  refine ⟨z /ₘ B,u,hb.of_mul_left ?_,hu,h⟩
  rw [show B*(z /ₘ B) = z-u by exact eq_sub_of_add_eq' h]
  exact hz.sub hv

theorem slope_sum (hl : 0 < l) (ht : IsMonicOfDegree a l) (f : F[X] → ℝ) :
    ∑ w ∈ box F l, f (a-w) = ∑ W ∈ mon (F:=F) l, f W := by
  apply sum_bij (fun w _ => a-w)
  · intro w hw
    have hh : w.natDegree < l := by
      by_cases hz : w = 0
      · rw [hz,natDegree_zero]; omega
      exact (natDegree_lt_iff_degree_lt hz).mpr (mem_box.mp hw)
    exact mem_mon_iff.mpr ⟨(ht.sub hh).monic,(ht.sub hh).natDegree_eq⟩
  · exact fun _ _ _ _ h => sub_right_inj.mp h
  · intro W hW
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hW
    exact ⟨a-W,monic_diff_box (mem_M.mpr ht) (mem_M.mpr ⟨he,hm⟩),sub_sub_cancel _ _⟩
  · intros; rfl

omit [Fintype F] [DecidableEq F] in
theorem slope_coprime (hg : Good N B Q) (he : B*c + Q*z = N)
    (ht : u + B*a = z) : IsCoprime u B ∧ IsCoprime (c + Q*a) (-Q) := by
  have h1 := hg.2.1
  have h2 := hg.2.2
  rw [← he,add_comm,IsCoprime.add_mul_left_right_iff,IsCoprime.mul_right_iff] at h1
  rw [← he,IsCoprime.add_mul_left_right_iff,IsCoprime.mul_right_iff] at h2
  have h3 := h1.2.symm
  rw [← ht,IsCoprime.add_mul_left_left_iff] at h3
  exact ⟨h3,(h2.2.symm.add_mul_left_left _).neg_right⟩

structure Axes (d l : ℕ) (N B Q u v : F[X]) : Prop where
  len : 0 < l
  size : d < 200*l
  top : d = B.natDegree + Q.natDegree + l + 1
  hn : IsMonicOfDegree N d
  hb : B.Monic
  hq : Q.Monic
  red : u = 0 ∨ u.natDegree < B.natDegree
  hv : IsMonicOfDegree v (Q.natDegree + l + 1)
  cp : IsCoprime u B
  cq : IsCoprime v (-Q)
  cn : IsCoprime B N
  eq : B*v = N + (-Q)*u

omit [Fintype F] [DecidableEq F] in
theorem make_axes (hl : 0 < l) (hd : d < 200*l) (he : k + m + l + 1 = d)
    (hN : IsMonicOfDegree N d) (hg : Good N B Q)
    (hQ : IsMonicOfDegree Q k) (hB : IsMonicOfDegree B m)
    (hc : IsMonicOfDegree c (k+l+1)) (hz : IsMonicOfDegree z (m+l))
    (ha : B*c + Q*z = N) :
    ∃ a u : F[X], IsMonicOfDegree a l ∧ u+B*a=z ∧ Axes d l N B Q u (c+Q*a) := by
  obtain ⟨a,u,ht,hu,hz'⟩ := slope_quotient hl hB hz
  obtain ⟨hp,hq⟩ := slope_coprime hg ha hz'
  refine ⟨a,u,ht,hz',hl,hd,?_,hN,hB.monic,hQ.monic,hu,?_,hp,hq,hg.2.1,?_⟩
  · rw [hB.natDegree_eq,hQ.natDegree_eq]; omega
  · rw [hQ.natDegree_eq]
    exact hc.add_right (by rw [(hQ.mul ht).natDegree_eq];omega)
  · rw [← ha,← hz'];ring

omit [Fintype F] [DecidableEq F] in
theorem neg_denominator {r s : F[X]} (hm : (-A).Monic)
    (he : (a + A*r).natDegree = (a + A*(r+s)).natDegree) :
    (a + A*(r+s)).resultant A = (a + A*r).resultant A := by
  have h₁ : a + (-A)*(-r) = a + A*r := by ring
  have h₂ : a + (-A)*(-r + -s) = a + A*(r+s) := by ring
  have h := denominator (a:=a) (r:=-r) (s:=-s) hm (by rw [h₁,h₂]; exact he)
  have eq (f : F[X]) : f.resultant (-A) = (-1 : F)^f.natDegree * f.resultant A := by
    have e : Polynomial.C (-1:F)*A = -A := by simp
    have y := resultant_C_mul_right f A f.natDegree A.natDegree (-1)
    rw [e] at y
    rw [natDegree_neg]
    exact y
  rw [h₁,h₂,eq,eq,he] at h
  rw [he]
  exact mul_left_cancel₀ (by exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem neg_deriv_nonzero (ho : Odd (Fintype.card F)) {A a r s : Polynomial F}
    (hm : (-A).Monic) (hx : IsCoprime a A) :
    let f := a + A * (r + s ^ ringChar F)
    let m := f.natDegree
    let D := A * f.derivative - A.derivative * f
    f.Monic → (a + A * r).natDegree = m → D ≠ 0 →
      ∀ c, good D A r a c →
        FqtPellet.mu f = (-1) ^ m * quadraticChar F
          (((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
            Polynomial.resultant (a + A * r) A) *
          (∏ P ∈ primes D, FqtPellet.eta P (base A a P) ^ ord P D) *
          (∏ P ∈ avoid D A, FqtPellet.eta P (s + c P) ^ ord P D) := by
  intro f m D hf he hd c hc
  have hfa : IsCoprime f A := hx.add_mul_left_left _
  have hden : f.resultant A = (a + A * r).resultant A :=
    neg_denominator (r:=r) hm (s := s ^ ringChar F) he
  have hre : f.discr = (eps F m * f.resultant D) / f.resultant A := deriv_relation hf hfa
  let u := ((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
    (a + A * r).resultant A
  have hdsc : f.discr = u * ∏ P ∈ primes D, (P.resultant f) ^ ord P D := by
    rw [hre,hden,resultant_comm f D,res_primes hd]
    unfold u eps m
    rw [pow_add]
    ring
  rw [FqtPellet.pellet ho f hf,hdsc,map_mul,local_product ho hd s hc]
  change (-1 : ℤ)^m * (quadraticChar F u * _) = (-1 : ℤ)^m * quadraticChar F u * _ * _
  ring

theorem slope_mob (hf : f.Monic) : mob f = GFG.mu f := by
  have hh : primes f = primesOf f := by
    ext P
    rw [mem_primes_iff hf.ne_zero,in_primes hf]
    exact and_assoc.symm
  rw [mob_pellet,FqtPellet.mu,GFG.mu,hh]
  split_ifs with hs
  · rw [primes_card hf hs]; simp
  · simp

variable {R Y D' : F[X]}

omit [Fintype F] [DecidableEq F] in
theorem Axes.first (g : Axes d l N B Q u v) : Fit B u l := by
  refine ⟨g.hb,g.cp,?_⟩
  have hl := g.len
  rcases g.red with h|h
  · rw [h,natDegree_zero];omega
  · omega

theorem Axes.second (g : Axes d l N B Q u v) (hr : R ∈ mon l) :
    IsMonicOfDegree (v + (-Q)*R) (Q.natDegree+l+1) := by
  refine g.hv.add_right ?_
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hr
  rw [neg_mul,natDegree_neg,natDegree_mul g.hq.ne_zero hm.ne_zero,he]
  omega

theorem Axes.slope (g : Axes d l N B Q u v) (hg : Good N B Q) (hc : v = c+Q*a) (hz : u+B*a=z)
    (ht : IsMonicOfDegree a l) :
    affineSum l N Q B c z true = ∑ W ∈ mon l, TgfqtLongProof.U true (-Q) B u v N W := by
  rw [← slope_sum g.len ht]
  refine sum_congr rfl fun w hw => ?_
  have hm : a-w ∈ mon l := by
    have hh : w.natDegree < l := by
      by_cases hz : w = 0
      · rw [hz,natDegree_zero];exact g.len
      exact (natDegree_lt_iff_degree_lt hz).mpr (mem_box.mp hw)
    exact mem_mon_iff.mpr ⟨(ht.sub hh).monic,(ht.sub hh).natDegree_eq⟩
  have hu := (mem_mon_iff.mp (g.first.monic_value hm)).1
  have hv := (g.second hm).monic
  have he : v + -Q*(a-w) = c+Q*w := by rw [hc];ring
  have hf : u + B*(a-w) = z-B*w := by rw [← hz];ring
  have heq : B*(c+Q*w)+Q*(z-B*w)=N := by
    have h := g.eq
    rw [hc] at h
    rw [← hz]
    linear_combination h
  have hx : IsCoprime (c+Q*w) N ↔ IsCoprime (z-B*w) N := by
    rw [← cop_iff hg heq,IsCoprime.mul_left_iff,and_iff_right hg.2.2]
  rw [TgfqtLongProof.U,slope_mob hu,slope_mob hv,he,hf,hx]
  simp only [ite_true,mul_comm (GFG.mu (c+Q*w))]

theorem Axes.second_prod (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hr : R ∈ mon l) (hd : D' ≠ 0) (he : D' = DerSigns.D (-Q) v R.derivative)
    {b : F[X] → F[X]} (hb : good D' (-Q) R v b)
    (hs : x ∈ FqtBezoutUnitsAndProgressionAvgAux.low (TgfqtLongProof.width F l)) :
    mob (v+(-Q)*(R+x^ringChar F)) =
      (constantPart (-Q) v R D' (Q.natDegree+l+1) : ℝ) * factors D' (-Q) b x := by
  obtain ⟨hw,hy⟩ := mem_sel.mp (fiber_mem hr hs)
  have hm := g.second hw
  have ht := neg_deriv_nonzero (A:= -Q) (r:=R) (s:=x) ho
    (by rw [neg_neg];exact g.hq) g.cq
  dsimp only at ht
  rw [derivative_rel,hy,← he,hm.natDegree_eq] at ht
  have hEq := ht hm.monic (g.second hr).natDegree_eq hd b hb
  rw [mob_pellet,hEq]
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_pow,constantPart,TgfqtLongProof.factors,TgfqtLongProof.factor]

theorem Axes.second_zero (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hr : R ∈ mon l) (hd : DerSigns.D (-Q) v R.derivative = 0) :
    mob (v+(-Q)*R) = 0 := by
  have hm := g.second hr
  have hy := FqtPellet.deriv_zero ho hm.monic (g.cq.add_mul_left_left R)
    (by rw [hm.natDegree_eq]; omega) ((derivative_rel _ _ _).trans hd)
  rw [mob_pellet,hy,Int.cast_zero]

theorem Axes.vanish (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hd : DerSigns.D B u Y = 0 ∨ DerSigns.D (-Q) v Y = 0) :
    fiberTotal l (TgfqtLongProof.U true (-Q) B u v N) Y = 0 := by
  apply sum_eq_zero
  intro W hw
  obtain ⟨hW,rfl⟩ := mem_sel.mp hw
  rcases hd with h|h
  · simp [TgfqtLongProof.U,g.first.zero ho hW h]
  · simp only [TgfqtLongProof.U,g.second_zero ho hW h,ite_true,mul_zero,ite_self]

theorem Axes.rep (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hr : R ∈ mon l) (hd : D ≠ 0) (he : D = DerSigns.D B u R.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D (-Q) v R.derivative) :
    ∃ (c b : F[X] → F[X]) (γ : ℝ),
      good D B R u c ∧ good D' (-Q) R v b ∧ |γ| ≤ 1 ∧
      ∀ x ∈ FqtBezoutUnitsAndProgressionAvgAux.low (TgfqtLongProof.width F l),
        TgfqtLongProof.U true (-Q) B u v N (R+x^ringChar F) =
        γ * value (allSet D D' B (-Q) N) (signedAt D D' B (-Q) N c b) x := by
  obtain ⟨c,hc,hc'⟩ := combined_shift hd g.hn.ne_zero g.cn R u
  obtain ⟨b,hb⟩ := good_exists hd' (-Q) R v
  refine ⟨c,b, (constantPart B u R D (B.natDegree+l) : ℝ) *
    (constantPart (-Q) v R D' (Q.natDegree+l+1) : ℝ),hc,hb,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (constant_bound ho hd _ _ _ _)).trans
      (constant_bound ho hd' _ _ _ _)
  intro x hx
  have hh := holes_eq g.hn.ne_zero g.cn hc' x
  rw [TgfqtLongProof.U,ite_eq_left (Eq.refl true),value,all_prod,← hh,g.first.prod ho hr hd he hc hx,
    g.second_prod ho hr hd' he' hb hx]
  split <;> ring

variable {R Y D' : F[X]}

theorem Axes.marks_bound (g : Axes d l N B Q u v) (hr : R ∈ mon l)
    (hd : D ≠ 0) (he : D = DerSigns.D B u R.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D (-Q) v R.derivative) :
    weighted (allSet D D' B (-Q) N) (marks D D' B (-Q) N) < 3*d := by
  have h1 := g.first.degree_D hr
  rw [← he] at h1
  have h2 : D'.natDegree ≤ 2*Q.natDegree+l+1 := by
    rw [he',DerSigns.D]
    have ht := (mem_mon_iff.mp hr).2
    have hm := g.hv.natDegree_eq
    have h₁ := natDegree_mul_le (p:=(-Q)^2) (q:=R.derivative)
    have h₂ := natDegree_mul_le (p:=-Q) (q:=v.derivative)
    have h₃ := natDegree_mul_le (p:=derivative (-Q)) (q:=v)
    have h₄ := natDegree_derivative_le R
    have h₅ := natDegree_derivative_le v
    have h₆ := natDegree_derivative_le (-Q)
    rw [natDegree_pow,natDegree_neg] at h₁
    rw [natDegree_neg] at h₂ h₆
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (by omega)) (by omega)
  have ht := g.top
  have hz := g.hn.natDegree_eq
  exact (marks_degree hd hd' g.hn.ne_zero B (-Q)).trans_lt (by omega)

theorem Axes.witness (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hr : R ∈ mon l) (hd : D ≠ 0) (he : D = DerSigns.D B u R.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D (-Q) v R.derivative) :
    let t := TgfqtLongProof.width F l
    let J := allSet D D' B (-Q) N
    ∃ (s : F[X] → ℕ) (Z : F[X] → F[X] → ℝ),
      Inputs t J (marks D D' B (-Q) N) s Z ∧
      |fiberTotal l (TgfqtLongProof.U true (-Q) B u v N) R.derivative| ≤
        (Fintype.card F : ℝ)^t * (DerSigns.mass B u N R.derivative + err t J Z) := by
  intro t J
  obtain ⟨c,b,γ,hc,hb,hγ,hval⟩ := g.rep ho hr hd he hd' he'
  obtain ⟨s,hs,hs'⟩ := all_marked hd g.eq hc hb
  have hn := all_nice hd hd' g.hn.ne_zero B (-Q)
  let Z := signedAt D D' B (-Q) N c b
  have hm := g.marks_bound hr hd he hd' he'
  have hw := tail_width g.size (CharP.char_is_prime F (ringChar F)).pos hm
  refine ⟨s,Z,⟨hw.1,hn,fun _ hp => marks_pos hp,hs,hw.2⟩,?_⟩
  have ht : activeSet D B N ⊆ J := fun _ hp =>
    mem_union_left _ (mem_union_left _ (active_mem hp).1)
  have hprod : |∏ P ∈ J, avg P.natDegree (Z P)| ≤ DerSigns.mass B u N R.derivative := by
    rw [DerSigns.mass,DerSigns.rad,← he,active_degree hd]
    exact complete_bound ho hn hs ht hs'
  apply (unnorm hr hγ hval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |avg t (value J Z)| ≤ _
  let a := avg t (value J Z)
  let e := ∏ P ∈ J, avg P.natDegree (Z P)
  change |a| ≤ DerSigns.mass B u N R.derivative + |a-e|
  exact (show |a| ≤ |e| + |a-e| by
    simpa only [add_sub_cancel] using abs_add_le e (a-e)).trans (add_le_add_left hprod _)

def WaveEstimate (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ (t d : ℕ) (J : Finset F[X]) (w s : F[X] → ℕ) (Z : F[X] → F[X] → ℝ),
    Inputs t J w s Z → weighted J w < 3*d →
    err t J Z ≤ (q F^2 * 2^(d+4*t)) * (q F)^(-(1/2:ℝ)*(t:ℝ))

theorem Axes.estimate (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hw : WaveEstimate F) :
    |∑ W ∈ mon l, TgfqtLongProof.U true (-Q) B u v N W| ≤
      q F ^ TgfqtLongProof.width F l * DerSigns.budget B N l +
      q F^2 * 2^(d+4*TgfqtLongProof.width F l) * q F ^ ((l:ℝ)-(1/2:ℝ)*(TgfqtLongProof.width F l:ℝ)) := by
  have hm := DerSigns.mass_bound l g.hb g.hn.ne_zero g.red
  have hpos : 0 < q F := by unfold q; positivity
  apply FqtGauss.sum_fibers F _ _ _ _ (1/2:ℝ)
    (fun y => by unfold DerSigns.mass;positivity) hm _ (q F^2 * 2^(d+4*TgfqtLongProof.width F l)) (by positivity)
  · exact fun _ _ h => g.vanish ho (Or.inl h)
  intro Y hy h
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hy
  by_cases hp : DerSigns.D (-Q) v R.derivative = 0
  · change |fiberTotal _ _ _| ≤ _
    rw [g.vanish ho (Or.inr hp),abs_zero]
    unfold DerSigns.mass
    positivity
  obtain ⟨s,Z,hh,hz⟩ := g.witness ho hr h rfl hp rfl
  exact hz.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hw _ d _ _ _ _ hh (g.marks_bound hr h rfl hp rfl)) _) (by positivity))

theorem slope_primes (hf : f ≠ 0) : (primes f).card ≤ f.natDegree := by
  have hp (P : F[X]) (hP : P ∈ primes f) : 1 ≤ P.natDegree :=
    Irreducible.natDegree_pos (mem_primes_iff hf |>.mp hP).2.1
  exact le_trans (by simpa using sum_le_sum hp) (FqtGauss.degree_sum_le hf)

theorem Axes.loss (g : Axes d l N B Q u v) :
    DerSigns.loss B N ≤ 2^(3*d) := by
  have h := slope_primes (mul_ne_zero g.hb.ne_zero g.hn.ne_zero)
  rw [natDegree_mul g.hb.ne_zero g.hn.ne_zero,g.hn.natDegree_eq] at h
  have h₁ := slope_primes g.hb.ne_zero
  have ht := g.top
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def slopePrice (r : ℝ) (d l t : ℕ) :=
  (2*(d:ℝ)+1) * r^2 * 2^(3*d) * r^((t:ℝ)+(l:ℝ)/2) +
    r^2 * 2^(d+4*t) * r^((l:ℝ)-(t:ℝ)/2)

theorem Axes.price (ho : Odd (Fintype.card F)) (g : Axes d l N B Q u v)
    (hw : WaveEstimate F) :
    |∑ W ∈ mon l, TgfqtLongProof.U true (-Q) B u v N W| ≤
      slopePrice (q F) d l (TgfqtLongProof.width F l) := by
  let r := q F
  let t := TgfqtLongProof.width F l
  have h1 : 1 ≤ r := by unfold r q;exact_mod_cast Fintype.card_pos (α:=F)
  have h0 := zero_lt_one.trans_le h1
  have hB : (B.natDegree:ℝ)+l ≤ d := by
    have := g.top; exact_mod_cast (show B.natDegree+l ≤ d by omega)
  have hQ : (2*((B.natDegree:ℝ)+l)+1)*(r-1)*r*DerSigns.loss B N ≤
      (2*(d:ℝ)+1)*r*r*2^(3*d) := by
    have hg := g.loss
    have hn : 0 ≤ DerSigns.loss B N := by unfold DerSigns.loss; positivity
    have hx : 0 ≤ r-1 := by linarith
    gcongr; linarith
  apply (g.estimate ho hw).trans
  unfold slopePrice
  apply add_le_add
  · rw [Real.rpow_add h0,Real.rpow_natCast]
    exact (le_of_eq (by unfold DerSigns.budget r q; ring)).trans
      ((mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ r^t * r^((l:ℝ)/2))).trans_eq
        (by unfold r t; ring))
  · rw [show (1/2:ℝ) * (t:ℝ) = t/2 by ring]

omit [DecidableEq F] in
theorem slopePrice_nonneg (d l t : ℕ) :
    0 ≤ slopePrice (q F) d l t := by unfold slopePrice q;positivity

theorem slope_affine (ho : Odd (Fintype.card F)) (hw : WaveEstimate F)
    (hl : 0 < l) (hd : d < 200*l) (he : k + m + l + 1 = d)
    (hN : IsMonicOfDegree N d) (hg : Good N B Q)
    (hQ : IsMonicOfDegree Q k) (hB : IsMonicOfDegree B m)
    (hc : IsMonicOfDegree c (k+l+1)) (hz : IsMonicOfDegree z (m+l))
    (ha : B*c + Q*z = N) :
    |affineSum l N Q B c z true| ≤ slopePrice (q F) d l (TgfqtLongProof.width F l) := by
  obtain ⟨a,u,ht,hu,g⟩ := make_axes hl hd he hN hg hQ hB hc hz ha
  rw [g.slope hg rfl hu ht]
  exact g.price ho hw

theorem outer_positive (hn : 2 ≤ n) (hj : outerCut n < j) (hj' : j ≤ n+1)
    (hk : rayCut n < k) (hk' : k ≤ n) :
    0 < GFG.width j (n-k) ∧ n+1 < 200*GFG.width j (n-k) := by
  have := (outer_width hj hj' hk hk').2.2.2
  omega

theorem slope_cell (ho : Odd (Fintype.card F)) (hw : WaveEstimate F)
    (hN : IsMonicOfDegree N (n+1)) (h₁ : n-k + (n+1-j) + l = n)
    (hj : j = n-k+l+1) (hk : k = n+1-j+l) (hk' : k ≤ n)
    (hl : 0 < l) (hd : n+1 < 200*l)
    (hb : IsMonicOfDegree B (n+1-j)) (hq : IsMonicOfDegree Q (n-k)) :
    |cell n N j (n-k) true B Q| ≤ slopePrice (q F) (n+1) l (TgfqtLongProof.width F l) := by
  by_cases hg : Good N B Q
  · have hd' : IsMonicOfDegree N (n-k + (n+1-j + l + 1)) := by
      rw [show n-k + (n+1-j + l + 1) = n+1 by omega]; exact hN
    obtain ⟨c,z,hc,hz,he⟩ := center_exists hd' hb hq hg.1
    have hf := GFG.fiber_sum hc hz he hb hq hg (fun x y => GFG.mu x * sideMu true Q y)
    rw [← add_assoc (n-k),← hj,← hk] at hf
    rw [GFG.cell,Nat.sub_sub_self hk',hf]
    rw [← add_assoc (n-k)] at hc
    exact slope_affine ho hw hl hd (by omega) hN hg hq hb hc hz he
  · rw [GFG.cell,bad_fiber _ _ hg (fun x y => GFG.mu x * sideMu true Q y),abs_zero]
    exact slopePrice_nonneg _ _ _

theorem slope_grid (ho : Odd (Fintype.card F)) (hw : WaveEstimate F)
    (hN : IsMonicOfDegree N (n+1)) (hj : j ≤ n+1) (hk : k ≤ n)
    (he : j+k = n+1+l) (hl : 0 < l) (hd : n+1 < 200*l) :
    |grid n N j (n-k) true| ≤ q F^(n+1-j) * (q F^(n-k) *
      slopePrice (q F) (n+1) l (TgfqtLongProof.width F l)) := by
  unfold grid
  apply abs_monic_sum
  intro B hb
  apply abs_monic_sum
  exact fun Q hq => slope_cell ho hw hN (by omega) (by omega) (by omega)
    hk hl hd (mem_M.mp hb) (mem_M.mp hq)

theorem wave_monomial {r : ℝ} (hr : 256 ≤ r) {i : ℕ} (hi : t-1 ≤ i) :
    r^(-(i:ℝ)/2) ≤ ((1/16:ℝ)^i) * (r * (16^t * r^(-(1/2:ℝ)*t))) := by
  have hp : 0 < r := by linarith
  have h1 : 1 ≤ r := by linarith
  let z := r^(-(1/2:ℝ))
  have hz : 0 < z := by unfold z; positivity
  have hs : 16*z ≤ 1 := by
    have hq : 16 ≤ r^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by norm_num) hp.le]
      linarith
    rw [show z = (r^((1:ℝ)/2))⁻¹ by unfold z;rw [Real.rpow_neg hp.le],← div_eq_mul_inv]
    exact div_le_one_of_le₀ hq (by positivity)
  have hh : r^(-(i:ℝ)/2) = (1/16:ℝ)^i * (16*z)^i := by
    rw [← mul_pow,show 1/16*(16*z)=z by ring]
    unfold z
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1;ring
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (16*z)^(t-1) := pow_le_pow_of_le_one (by positivity) hs hi
    _ ≤ 16^t * (r * r^(-(1/2:ℝ)*t)) := by
      rw [mul_pow]
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) _
        (by positivity) (by positivity)
      unfold z
      rw [← Real.rpow_mul_natCast hp.le,mul_comm r,← Real.rpow_add_one hp.ne']
      have he : (t:ℝ) ≤ ((t-1:ℕ):ℝ)+1 := by exact_mod_cast (show t ≤ t-1+1 by omega)
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.cast_nonneg (α:=ℝ) (t-1)])
    _ = _ := by ring

theorem wave_choose {r : ℝ} (hr : 256 ≤ r) (hm : m < 3*d) (t : ℕ) :
    r * ∑ i ∈ Icc (t-1) m, (m.choose i : ℝ) * r^(-(i:ℝ)/2) ≤
    (r^2 * 2^(d+4*t)) * r^(-(1/2:ℝ)*t) := by
  have hp : 0 < r := by linarith
  have hq : (∑ i ∈ Icc (t-1) m, (m.choose i : ℝ) * (1/16:ℝ)^i) ≤ 2^d := by
    calc
      _ ≤ ∑ i ∈ range (m+1), (m.choose i : ℝ) * (1/16:ℝ)^i := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
        · intros;positivity
      _ = (1/16+1:ℝ)^m := by
        rw [add_pow]
        exact sum_congr rfl fun _ _ => by rw [one_pow,mul_one,mul_comm]
      _ ≤ (1/16+1:ℝ)^(3*d) := pow_le_pow_right₀ (by norm_num) hm.le
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  let a := r * (16^t * r^(-(1/2:ℝ)*t))
  calc
    _ ≤ r * ((∑ i ∈ Icc (t-1) m, (m.choose i : ℝ) * (1/16:ℝ)^i) * a) := by
      rw [sum_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      refine sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wave_monomial hr (mem_Icc.mp hi).1) (by positivity)
    _ ≤ r * (2^d * a) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hq (by unfold a; positivity)) hp.le
    _ = _ := by
      unfold a
      rw [pow_add,pow_mul,show (2:ℝ)^4=16 by norm_num]
      ring

theorem wave_of_dual (ho : Odd (Fintype.card F)) (hr : 256 ≤ q F)
    (h : Fourier.NonemptyBound F) : WaveEstimate F := by
  have hw := Wave.from_pure (Fourier.from_dual ho (Fourier.complete_dual h))
  obtain ⟨ψ,hψ⟩ := Wave.nontrivial_char F
  intro t d J w s Z hi hm
  rcases le_total (wt J) t with hx|hx
  · rw [err_zero hi.primes (fun P hp => (hi.shape P hp).periodic) hx]
    have hp : 0 < q F := by unfold q;positivity
    positivity
  exact (Wave.via_top hψ hi (fun k hk => hw _ _ _ _ _ hi k hk ψ hψ) hx).trans
    (wave_choose hr hm t)

set_option maxRecDepth 4096 in
theorem slope_scale {r : ℝ} (hr : Huge r) (n e : ℕ) {x : ℝ}
    (h : (e:ℝ)/660 + x ≤ 23*((n:ℝ)+1)/24) :
    (2:ℝ)^e * r^x ≤ target r n := by
  have h1 : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have h0 := zero_lt_one.trans_le h1
  have ht : (2:ℝ)^e ≤ r^((e:ℝ)/660) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) (two660 hr)
      (by positivity : 0 ≤ (e:ℝ)/660))
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast (2:ℝ) e]
    apply le_of_eq; congr 1;push_cast;ring
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [← Real.rpow_add h0,target]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

set_option maxRecDepth 4096 in
theorem slope_total {r : ℝ} (hr : Huge r) (he : k+m+l = n)
    (hl : 69*(n+1) ≤ 200*l+200) (ht : (t:ℝ) ≤ (l:ℝ)/3+1)
    (hw : n+1 ≤ 11*t+22) :
    ((n:ℝ)+1)^4 * (r^m * (r^k * slopePrice r (n+1) l t)) ≤
      2^15 * r^3 * target r n := by
  have h1 : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have h0 := zero_lt_one.trans_le h1
  have hN : (k:ℝ)+m+l=n := by exact_mod_cast he
  have ha : 69*((n:ℝ)+1) ≤ 200*l+200 := by exact_mod_cast hl
  have hb : (n:ℝ)+1 ≤ 11*t+22 := by exact_mod_cast hw
  have hs := fourth_small (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hs
  have hm : 2*((n:ℝ)+1)+1 ≤ 2*2^(n+1) := by
    have h : (n:ℝ)+1+1 ≤ 2^(n+1) := by exact_mod_cast Nat.lt_two_pow_self (n:=n+1)
    linarith
  have hA := slope_scale hr n (5*(n+1))
    (x:=(m:ℝ)+k+(t+l/2)-1) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hB := slope_scale hr n (2*(n+1)+4*t)
    (x:=(m:ℝ)+k+((l:ℝ)-t/2)) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) t])
  rw [Real.rpow_sub_one h0.ne',Real.rpow_add h0,Real.rpow_add h0,
    Real.rpow_natCast, Real.rpow_natCast,mul_div_assoc',div_le_iff₀ h0] at hA
  rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_natCast, Real.rpow_natCast] at hB
  have ht₀ := target_pos h0 n
  unfold slopePrice
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_add,mul_add]
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2^13 * r^2)
  have hB' := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2^12 * r^2)
  rw [show 5*(n+1)=(n+1)+(n+1)+3*(n+1) by omega, pow_add,pow_add] at hA'
  rw [show 2*(n+1)+4*t = (n+1)+(n+1+4*t) by omega,pow_add] at hB'
  have hX := mul_le_mul hs hm (by positivity) (by positivity)
  have hX' := mul_le_mul_of_nonneg_right hX (by positivity :
    0 ≤ r^m*r^k*r^2 * 2^(3*(n+1))*r^((t:ℝ)+(l:ℝ)/2))
  have hY := mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ r^m*r^k*r^2 * 2^(n+1+4*t)*r^((l:ℝ)-(t:ℝ)/2))
  have hZ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)) ht₀.le
  linarith only [hX',hY,hA',hB',hZ,mul_pos (pow_pos h0 3) ht₀]

omit [DecidableEq F] in
def narrowDerivative (F : Type) [Field F] (n j k : ℕ) : Prop :=
  11 * TgfqtLongProof.width F (GFG.width j (n-k)) + 22 < n+1

def slopeRest (n : ℕ) (N : F[X]) : ℝ :=
  ∑ j ∈ Icc (outerCut n+1) (n+1), ∑ k ∈ Icc (rayCut n+1) n,
    (j:ℝ)*k*(if narrowDerivative F n j k then grid n N j (n-k) true else 0)

set_option maxRecDepth 4096 in
theorem slope_diff (ho : Odd (Fintype.card F)) (hr : Huge (q F))
    (hw : WaveEstimate F) (hn : 2 ≤ n) (hN : N ∈ M F (n+1)) :
    |outerTail n N - slopeRest n N| ≤ 2^15 * q F^3 * target (q F) n := by
  have hp : 3 ≤ ringChar F := by
    have := (CharP.char_is_prime F (ringChar F)).two_le
    have := odd_char ho
    omega
  have hq : 0 < q F := by unfold q;positivity
  have ht := target_pos hq n
  rw [outerTail,secondBlock,slopeRest,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply weighted_grid_estimate (by positivity)
  · rw [Nat.card_Icc]; exact_mod_cast (show n+1-(rayCut n+1) ≤ n+1 by omega)
  · exact fun _ hk => (mem_Icc.mp hk).2
  intro j hj hj' k hk
  split
  · rw [sub_self,abs_zero,mul_zero]; positivity
  rename_i hc
  rw [sub_zero]
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  obtain ⟨_,_,hm,he⟩ := outer_width hj hj' h₁ h₂
  obtain ⟨hl,hd⟩ := outer_positive hn hj hj' h₁ h₂
  have hy := slope_grid ho hw (mem_M.mp hN) hj' h₂ (by omega) hl hd
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans (slope_total hr hm he
    (FqtDerivativeTail.width_bounds _ _ hp).2 (le_of_not_gt hc))

omit [Fintype F] [DecidableEq F] in
theorem slope_support (h : narrowDerivative F n j k) (hp : 3 ≤ ringChar F) :
    11*GFG.width j (n-k) + 22*ringChar F < (n+1)*ringChar F := by
  have hk : 0 < ringChar F := by omega
  have ht := Nat.mul_lt_mul_of_pos_right h hk
  have hu := (FqtDerivativeTail.width_bounds (GFG.width j (n-k)) _ hp).1
  have hp' : 0 < (ringChar F:ℝ) := by exact_mod_cast hk
  have hl : GFG.width j (n-k) ≤ TgfqtLongProof.width F (GFG.width j (n-k)) * ringChar F := by
    exact_mod_cast (div_le_iff₀ hp').mp hu
  rw [add_mul,mul_assoc] at ht
  omega

omit [DecidableEq F] in
set_option maxRecDepth 4096 in
theorem slope_equiv_of_dual (ho : Odd (Fintype.card F)) (hr : Huge (q F))
    (h : Fourier.NonemptyBound F) :
    HasUniformBound F deltaG ↔ HasUniformBound F slopeRest := by
  rw [outerTail_iff ho hr]
  have hw := wave_of_dual ho (show 256 ≤ q F from le_trans (by norm_num : (256:ℝ) ≤ 10^200) hr.le) h
  have hp : 0 < q F := by unfold q;positivity
  have ha : 0 ≤ 2^15 * q F^3 := by positivity
  constructor
  · apply has_bound_of_diff ha
    intro n hn N hN
    rw [abs_sub_comm]
    exact slope_diff ho hr hw hn hN
  · exact has_bound_of_diff ha (fun _ hn _ hN => slope_diff ho hr hw hn hN)

omit [DecidableEq F] in
set_option maxRecDepth 4096 in
theorem slope_iff (ho : Odd (Fintype.card F)) (hr : Huge (q F)) :
    HasUniformBound F deltaG ↔ HasUniformBound F slopeRest :=
  slope_equiv_of_dual ho hr (TgfqtLongProof.Polar.Forms.Glass.nonempty_bound ho)

end
end GFGStep
end

/- ClassGrid -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j k D : ℕ} {B Q N : K[X]}

omit [Fintype K] in
theorem complement_iff (x N : K[X]) :
    IsCoprime (N-x) N ↔ IsCoprime x N := by
  constructor
  · intro h
    refine unit_of_dvd_sub h.neg_left ?_
    rw [sub_neg_eq_add,add_sub_cancel]
  intro h
  refine unit_of_dvd_sub h.neg_left ?_
  rw [sub_neg_eq_add,sub_add_cancel]

theorem trace_condition (hN : N ∈ M K (n+1)) (hj : j ≤ n+1)
    (hB : B ∈ M K (n+1-j)) (hf : f ∈ M K j) :
    N-B*f ∈ M K n ↔ f.nextCoeff = N.nextCoeff-1-B.nextCoeff := by
  have hm := (mem_M.mp hB).mul (mem_M.mp hf)
  rw [Nat.sub_add_cancel hj] at hm
  rw [complementary_coeff hN (mem_M.mpr hm),
    (mem_M.mp hB).monic.nextCoeff_mul (mem_M.mp hf).monic]
  constructor <;> intro h <;> linear_combination h

def qfiber (n k : ℕ) (N B f z : K[X]) : ℝ :=
  ∑ Q ∈ M K (n-k),
    if B*f + Q*z = N ∧ IsCoprime (Q*z) N then GFG.mu f * GFG.mu z else 0

theorem qfiber_eq (hk : k ≤ n) (hz : z ∈ M K k) (N B f : K[X]) :
    qfiber n k N B f z =
      if z ∣ B*f-N ∧ N-B*f ∈ M K n ∧ IsCoprime (B*f) N then GFG.mu f*GFG.mu z else 0 := by
  unfold qfiber
  by_cases h : z ∣ B*f-N ∧ N-B*f ∈ M K n ∧ IsCoprime (B*f) N
  · rw [ite_eq_left h]
    have hd : z ∣ N-B*f := by simpa using dvd_neg.mpr h.1
    obtain ⟨Q,hQ⟩ := hd
    rw [mul_comm z Q] at hQ
    have hq : Q ∈ M K (n-k) := by
      apply mem_M.mpr
      apply (mem_M.mp hz).of_mul_left
      rw [Nat.add_sub_of_le hk,mul_comm,← hQ]
      exact mem_M.mp h.2.1
    have he : B*f + Q*z = N := by rw [← hQ,add_sub_cancel]
    have hc : IsCoprime (Q*z) N := hQ ▸ (complement_iff _ _).mpr h.2.2
    rw [sum_eq_single_of_mem Q hq,ite_eq_left ⟨he,hc⟩]
    intro Q' _ hne
    apply ite_eq_right
    intro h'
    exact hne (mul_right_cancel₀ (mem_M.mp hz).ne_zero (add_left_cancel (h'.1.trans he.symm)))
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro Q hQ
  apply ite_eq_right
  rintro ⟨he,hc⟩
  apply h
  have hd := (mem_M.mp hQ).mul (mem_M.mp hz)
  rw [Nat.sub_add_cancel hk] at hd
  have hy : N-B*f=Q*z := by rw [← he,add_sub_cancel_left]
  rw [← complement_iff,hy,← neg_sub N (B*f),hy]
  exact ⟨dvd_neg.mpr (dvd_mul_left _ _),mem_M.mpr hd,hc⟩

theorem qfiber_sum (hN : N ∈ M K (n+1)) (hj : j ≤ n+1) (hk : k ≤ n)
    (hB : B ∈ M K (n+1-j)) (hz : z ∈ M K k)
    (hu : IsCoprime B N) (he : ∀ f, z ∣ B*f-N ↔ z ∣ f-c) :
    ∑ f ∈ M K j, qfiber n k N B f z =
    gated j z c (N.nextCoeff-1-B.nextCoeff) N * GFG.mu z := by
  rw [gated,classes,sum_filter,sum_mul]
  refine sum_congr rfl fun f hf => ?_
  simp only [qfiber_eq hk hz,trace_condition hN hj hB hf,he,IsCoprime.mul_left_iff,and_iff_right hu]
  split_ifs <;> simp_all

theorem qfiber_coprime (hk : k ≤ n) (hz : z ∈ M K k)
    (h : qfiber n k N B f z ≠ 0) :
    IsCoprime B N ∧ IsCoprime N z ∧ IsCoprime z B ∧ Squarefree z := by
  rw [qfiber_eq hk hz] at h
  split at h
  · rename_i hh
    have he := hh.2.2
    have h' := (complement_iff _ _).mpr he
    have hd : z ∣ N-B*f := by simpa using dvd_neg.mpr hh.1
    have hN := h'.symm.of_isCoprime_of_dvd_right hd
    have hB := unit_of_dvd_sub hN hh.1
    refine ⟨(IsCoprime.mul_left_iff.mp he).1,hN,(IsCoprime.mul_left_iff.mp hB).1.symm,?_⟩
    by_contra hn
    exact h (by simp [GFG.mu,hn])
  exact False.elim (h rfl)

theorem qfiber_grid (N : K[X]) (j : ℕ) (hk : k ≤ n) :
    grid n N j (n-k) true = ∑ B ∈ M K (n+1-j), ∑ z ∈ M K k,
      ∑ f ∈ M K j, qfiber n k N B f z := by
  unfold grid cell qfiber
  rw [Nat.sub_sub_self hk]
  simp only [sideMu,ite_true]
  apply sum_congr rfl
  intro B _
  rw [sum_comm]
  simp_rw [sum_comm (s:=M K (n-k)) (t:=M K k)]
  rw [sum_comm (s:=M K j) (t:=M K k)]

theorem qfiber_bound (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hN : N ∈ M K (n+1)) (hj : j ≤ n+1) (hk : k ≤ n)
    (hB : B ∈ M K (n+1-j)) (hz : z ∈ M K k)
    (hr : 5*(n+1) ≤ 12*k) :
    |∑ f ∈ M K j, qfiber n k N B f z| ≤
      2^28 * 2^(10*(n+1)) * Real.sqrt (q K) ^ (j-k) := by
  by_cases h : ∃ f, qfiber n k N B f z ≠ 0
  · obtain ⟨f,hf⟩ := h
    obtain ⟨hu,hn,hc,hs⟩ := qfiber_coprime hk hz hf
    obtain ⟨c,ha,he⟩ := inverse_class hn hc
    rw [qfiber_sum hN hj hk hB hz hu he,abs_mul]
    have hp : 3 ≤ ringChar K := by
      have := (CharP.char_is_prime K (ringChar K)).two_le
      have := odd_char ho
      omega
    have hd := (mem_M.mp hz).natDegree_eq
    have ht : n+1 < ringChar K * (z.natDegree+1) := by
      have := Nat.mul_le_mul_right (z.natDegree+1) hp
      omega
    refine (mul_le_of_le_one_right (abs_nonneg _) (GFG.mu_abs z)).trans
      ((gated_bound ho hq (by omega) (mem_M.mp hz).monic hs ha _ (mem_M.mp hN).monic
        ht hj (by omega)).trans ?_)
    rw [hd,(mem_M.mp hN).natDegree_eq,← mul_assoc,← pow_add,← pow_add,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  push Not at h
  simp only [h,sum_const_zero,abs_zero]
  positivity

theorem class_grid (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hN : N ∈ M K (n+1)) (hj : j ≤ n+1) (hk : k ≤ n)
    (hr : 5*(n+1) ≤ 12*k) :
    |grid n N j (n-k) true| ≤ q K^(n+1-j) * (q K^k *
      (2^28 * 2^(10*(n+1)) * Real.sqrt (q K) ^ (j-k))) := by
  rw [qfiber_grid N j hk]
  exact abs_monic_sum fun _ hB => abs_monic_sum fun _ hz => qfiber_bound ho hq hN hj hk hB hz hr

set_option maxRecDepth 4096 in
theorem gap_scale {r : ℝ} (hr : Huge r)
    (hj : j ≤ n+1) (hj' : k ≤ j)
    (hc : 60*k + 7*(n+1) ≤ 60*j + 60) :
    ((n:ℝ)+1)^4 * (r^(n+1-j) * (r^k *
      (2^28 * 2^(10*(n+1)) * Real.sqrt r ^ (j-k)))) ≤
      2^40 * r * target r n := by
  have h1 : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have h0 := zero_lt_one.trans_le h1
  have hs := fourth_small (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hs
  have hc' : 60*(k:ℝ) + 7*((n:ℝ)+1) ≤ 60*j + 60 := by exact_mod_cast hc
  have h := slope_scale hr n (11*(n+1))
    (x:= (↑(n+1-j):ℝ)+k+1/2*↑(j-k)-1)
    (by rw [Nat.cast_sub hj,Nat.cast_sub hj'];push_cast;linarith)
  rw [Real.rpow_sub_one h0.ne',Real.rpow_add h0,Real.rpow_add h0,Real.rpow_natCast,
    Real.rpow_natCast,Real.rpow_mul_natCast h0.le,← Real.sqrt_eq_rpow,mul_div_assoc',
    div_le_iff₀ h0] at h
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^40)
  rw [show 11*(n+1) = (n+1)+10*(n+1) by omega,pow_add] at h'
  linarith only [h']

def deepTail (n : ℕ) (N : K[X]) : ℝ :=
  ∑ j ∈ Icc (outerCut n+1) (n+1), ∑ k ∈ Icc (rayCut n+1) n,
    (j:ℝ)*k*(if narrowDerivative K n j k ∧ 60*j+60 < 60*k+7*(n+1)
      then grid n N j (n-k) true else 0)

set_option maxRecDepth 4096 in
theorem deep_diff (ho : Odd (Fintype.card K)) (hr : Huge (q K))
    (hn : 2 ≤ n) (hN : N ∈ M K (n+1)) :
    |slopeRest n N - deepTail n N| ≤ 2^40 * q K * target (q K) n := by
  have hq : 0 < q K := by unfold q;positivity
  have ht := target_pos hq n
  rw [slopeRest,deepTail,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply weighted_grid_estimate (by positivity)
  · rw [Nat.card_Icc]; exact_mod_cast (show n+1-(rayCut n+1) ≤ n+1 by omega)
  · exact fun _ hk => (mem_Icc.mp hk).2
  intro j hj hj' k hk
  by_cases hy : narrowDerivative K n j k
  · rw [ite_eq_left hy]
    split
    · rw [sub_self,abs_zero,mul_zero];positivity
    rename_i he
    rw [sub_zero]
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have h₃ : 5*(n+1) ≤ 12*k := by unfold rayCut at h₁;omega
    have h₄ : 2^24 < q K := lt_trans (by norm_num : (2:ℝ)^24 < 10^200) hr
    have hgap : 60*k + 7*(n+1) ≤ 60*j + 60 := le_of_not_gt fun hx => he ⟨hy,hx⟩
    refine (mul_le_mul_of_nonneg_left (class_grid ho h₄ hN hj' h₂ h₃)
      (by positivity)).trans (gap_scale hr hj' (by omega) hgap)
  simp only [hy,false_and,ite_false,sub_self,abs_zero,mul_zero]
  positivity

set_option maxRecDepth 4096 in
theorem deep_iff (ho : Odd (Fintype.card K)) (hr : Huge (q K)) :
    HasUniformBound K deltaG ↔ HasUniformBound K deepTail := by
  rw [slope_iff ho hr]
  have hp : 0 < q K := by unfold q;positivity
  have ha : 0 ≤ 2^40 * q K := by positivity
  constructor
  · apply has_bound_of_diff ha
    intro n hn N hN
    rw [abs_sub_comm]
    exact deep_diff ho hr hn hN
  exact has_bound_of_diff ha (fun _ hn _ hN => deep_diff ho hr hn hN)

theorem deep_width (hj : outerCut n < j) (hk : k ≤ n)
    (hc : 60*j+60 < 60*k+7*(n+1)) :
    199*(n+1) ≤ 300*GFG.width j (n-k) + 300 := by
  unfold outerCut at hj
  unfold GFG.width
  omega

theorem deep_empty (hp : 3 ≤ ringChar K) (hp' : ringChar K ≤ 7) (n : ℕ) (N : K[X]) :
    deepTail n N = 0 := by
  refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
  split
  · rename_i h
    have hw := deep_width (mem_Icc.mp hj).1 (mem_Icc.mp hk).2 h.2
    have hs := slope_support h.1 hp
    have := Nat.mul_le_mul_left (n+1) hp'
    omega
  exact mul_zero _

set_option maxRecDepth 4096 in
theorem goldbach_char_le_seven (ho : Odd (Fintype.card K)) (hr : Huge (q K))
    (hp : ringChar K ≤ 7) : HasUniformBound K deltaG := by
  have hp' : 3 ≤ ringChar K := by
    have := (CharP.char_is_prime K (ringChar K)).two_le
    have := odd_char ho
    omega
  refine (deep_iff ho hr).mpr ⟨1,by norm_num,fun n _ N _ => ?_⟩
  rw [deep_empty hp' hp,abs_zero,one_mul]
  exact (target_pos (by unfold q;positivity) n).le

end Label

end
end GFGStep
end

/- DeepTrace -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

variable {H : ℝ}

theorem small_linear (n a : ℕ) (ha : 0 < a) :
    (n:ℝ) + 1 ≤ a * 2^(n/a) := by
  have h : (n:ℝ) + 1 ≤ a * ((↑(n/a):ℝ)+1) := by
    have h := Nat.mod_lt n ha
    have h' := Nat.mod_add_div n a
    exact_mod_cast (show n+1 ≤ a*(n/a+1) by rw [mul_add,mul_one];omega)
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self (n:=n/a))
    (by positivity))

theorem mass_tight (l n : ℕ) :
    signMass l n ≤ (2:ℝ)^24 * 2^(5*n+n/2+l) := by
  have hd := small_linear n 6 (by decide)
  norm_num at hd
  have ht : traceCost l n ≤ 131072 * (2:ℝ)^(5*n+n/2+l) := by
    unfold traceCost
    have hp : (16:ℝ)^(7*(n:ℝ)/12) ≤ (2:ℝ)^(2*n) * 2^(n/3+1) := by
      rw [← pow_add,show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_natCast (2:ℝ) (2*n+(n/3+1))]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h : (n:ℝ) ≤ 3*(↑(n/3):ℝ)+2 := by
        exact_mod_cast (show n ≤ 3*(n/3)+2 by omega)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    calc
      _ ≤ (6*2^(n/6)) * (2*2^l*(2^(2*n)*2^(n/3+1))*(4^n*(4096*2^n))) := by gcongr
      _ = 98304 * (2:ℝ)^(n/6+(l+(2*n+n/3)+(2*n+n))) := by
        rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
        simp only [pow_add,pow_one]
        ring
      _ ≤ _ := mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num)
        (by omega)) (by positivity) (by norm_num)
  have hp : 0 ≤ traceCost l n := by unfold traceCost; positivity
  have hq : 1 ≤ (2:ℝ)^(5*n+n/2+l) := one_le_pow₀ (by norm_num)
  unfold signMass
  linarith [(Nat.floor_le hp).trans ht]

theorem sign_product_eq (ho : ringChar F ≠ 2) (hg : Good N B Q)
    (he : B*f + Q*g = N) (hf : f.Monic) (hg' : g.Monic) :
    (if IsCoprime f N then mu f * mu g else 0) = mu (f*g) := by
  have h : IsCoprime f N ↔ IsCoprime f g := by
    have hq := (good_form hg he).1
    have hd : f ∣ N-Q*g := by rw [← he,add_sub_cancel_right];exact dvd_mul_left _ _
    constructor
    · intro hc
      have hc' : IsCoprime (Q*g) f := Label.unit_of_dvd_sub hc.symm (by simpa using dvd_neg.mpr hd)
      exact (IsCoprime.mul_left_iff.mp hc').2.symm
    intro hc
    exact (Label.unit_of_dvd_sub (hq.mul_left hc.symm) hd).symm
  by_cases hc : IsCoprime f g
  · rw [ite_eq_left (h.mpr hc),mu_mul ho hf hg' hc]
  have hs : ¬ Squarefree (f*g) := fun hu => hc (squarefree_mul_iff.mp hu).1.isCoprime
  rw [ite_eq_right (mt h.mp hc),mu,ite_eq_right hs]

def jointProduct (l : ℕ) (c Q z B : F[X]) : ℝ :=
  ∑ w ∈ box F l, mu ((c+Q*w)*(z-B*w))

theorem jointProduct_eq (ho : ringChar F ≠ 2) (hg : Good N B Q)
    (he : B*c + Q*z = N) (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) :
    affineSum l N Q B c z true = jointProduct l c Q z B := by
  unfold affineSum jointProduct
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨t,rfl⟩ := Finset.mem_image.mp hw |>.imp fun t => fun h => h.2
  refine sign_product_eq ho hg (by rw [← he];ring) (hc.stable t).monic ?_
  rw [sub_eq_add_neg,← neg_mul]
  exact (hz.stable t).monic

theorem small_fourth (d : ℕ) :
    (d:ℝ)^4 ≤ (2:ℝ)^16 * 2^(d/4) := by
  have h := small_linear d 16 (by decide)
  have h' : (d:ℝ) ≤ 16*2^(d/16) := by norm_num at h;linarith
  refine (pow_le_pow_left₀ (by positivity) h' 4).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) (by norm_num)

end
end GFGStep
end

/- GwxScreen -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep.GWX
noncomputable section
open GFG UniqueFactorizationMonoid

variable {F E : Type} [Field F] [Field E]
variable {N B Q f g c z P w : F[X]} {l j k n d : ℕ}

theorem common_dvd (he : B*f+Q*g=N) (hf : P ∣ f) (hg : P ∣ g) : P ∣ N :=
  he ▸ dvd_add (dvd_mul_of_dvd_right hf B) (dvd_mul_of_dvd_right hg Q)

theorem dvd_iff (h : Good N B Q) (he : B*f+Q*g=N) (hp : P ∣ N) :
    P ∣ f ↔ P ∣ g := by
  constructor
  · intro hf
    apply (h.2.2.symm.of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_left
    simpa only [← he,add_sub_cancel_left] using dvd_sub hp (dvd_mul_of_dvd_right hf B)
  intro hg
  apply (h.2.1.symm.of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_left
  simpa only [← he,add_sub_cancel_right] using dvd_sub hp (dvd_mul_of_dvd_right hg Q)

theorem screened_iff (h : Good N B Q) (he : B*f+Q*g=N) :
    (IsCoprime f N ∧ IsCoprime g N) ↔ IsCoprime f g := by
  constructor
  · intro hu
    exact (good_of_eq he (h.2.2.mul_left hu.2)).2.2
  intro hu
  constructor
  · apply IsRelPrime.isCoprime
    intro P hf hp
    exact hu.isRelPrime hf ((dvd_iff h he hp).mp hf)
  apply IsRelPrime.isCoprime
  intro P hg hp
  exact hu.isRelPrime ((dvd_iff h he hp).mpr hg) hg

theorem excluded_square (h : Good N B Q) (he : B*f+Q*g=N)
    (hx : ¬ (IsCoprime f N ∧ IsCoprime g N)) :
    ∃ P : F[X], Irreducible P ∧ P ∣ N ∧ P ∣ f ∧ P ∣ g ∧ P^2 ∣ f*g := by
  have hu := mt (screened_iff h he).mpr hx
  have hex : ∃ P : F[X], Irreducible P ∧ P ∣ f ∧ P ∣ g := by
    by_cases hz : f = 0 ∧ g = 0
    · exact ⟨X,irreducible_X,hz.1.symm ▸ dvd_zero X,hz.2.symm ▸ dvd_zero X⟩
    by_contra! hnone
    exact hu (isCoprime_of_irreducible_dvd hz hnone)
  obtain ⟨P,hi,hf,hg⟩ := hex
  exact ⟨P,hi,common_dvd he hf hg,hf,hg,by rw [sq];exact mul_dvd_mul hf hg⟩

theorem mu_zero : mu (0 : F[X]) = 0 := by rw [mu,ite_eq_right not_squarefree_zero]

theorem mu_coprime (hu : IsCoprime f g) : mu (f*g) = mu f * mu g := by
  by_cases hf : f = 0
  · rw [hf,zero_mul,mu_zero,zero_mul]
  by_cases hg : g = 0
  · rw [hg,mul_zero,mu_zero,mul_zero]
  simp only [mu,squarefree_mul_iff,hu.isRelPrime,true_and,
    normalizedFactors_mul hf hg,Multiset.card_add,pow_add]
  split_ifs <;> simp_all

theorem mu_screen (h : Good N B Q) (he : B*f+Q*g=N) :
    mu (f*g) = if IsCoprime f N ∧ IsCoprime g N then mu f * mu g else 0 := by
  split
  · rename_i hx
    exact mu_coprime ((screened_iff h he).mp hx)
  rename_i hx
  obtain ⟨P,hi,_,_,_,hd⟩ := excluded_square h he hx
  rw [sq] at hd
  exact ite_eq_right (fun hs : Squarefree (f*g) => hi.not_isUnit (hs P hd))

variable [Fintype F]

def filtered (l : ℕ) (N c Q z B : F[X]) : ℝ :=
  ∑ w ∈ box F l with IsCoprime (c+Q*w) N ∧ IsCoprime (z-B*w) N,
    mu (c+Q*w) * mu (z-B*w)

theorem joint_eq_filtered (h : Good N B Q) (he : B*c+Q*z=N) (l : ℕ) :
    jointProduct l c Q z B = filtered l N c Q z B := by
  rw [jointProduct,filtered,sum_filter]
  exact sum_congr rfl (fun w _ => mu_screen h (affine_eq he w))

end
end GFGStep.GWX
end

/- PlainLabels -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Equiv
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime] {n d j l : ℕ} [Algebra K (Bar p)]
variable {f : K[X]} {x y : Fin n → Bar p} {σ : Perm (Fin n)}

theorem label_shuffle (he : factor x = factor y) :
    ∃ π : Perm (Fin n), ∀ i, x (π i) = y i := by
  have h (z : Fin n → Bar p) : (factor z).roots = univ.val.map z := by
    rw [← roots_multiset_prod_X_sub_C (univ.val.map z),Multiset.map_map]
    rfl
  have eq := (h x).symm.trans ((congrArg Polynomial.roots he).trans (h y))
  have hh (a : Bar p) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    have heq := congrArg (fun s : Multiset (Bar p) => (s.filter fun b => b = a).card) eq
    simp only [Multiset.filter_map,Multiset.card_map,Function.comp_def] at heq
    rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_def,Finset.card_def,
      Finset.filter_val,Finset.filter_val]
    exact heq.symm
  let e (a : Bar p) := Fintype.equivOfCardEq (hh a)
  let π := (sigmaFiberEquiv y).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv x))
  exact ⟨π,fun i => (e (y i) ⟨i,rfl⟩).property⟩

omit [Fintype K] in
theorem label_exists (hf : f.Monic) (hd : f.natDegree = n) :
    ∃ x : Fin n → Bar p, f.map (algebraMap K (Bar p)) = factor x := by
  let g := f.map (algebraMap K (Bar p))
  let z := g.roots.toList
  have hz : z.length = n := by
    rw [Multiset.length_toList,← (IsAlgClosed.splits g).natDegree_eq_card_roots]
    exact (natDegree_map _).trans hd
  subst n
  have hw : ∃ x : Fin z.length → Bar p, g = factor x := by
    refine ⟨z.get,?_⟩
    have he : (univ : Finset (Fin z.length)).val = ↑(List.finRange z.length) := by
      rw [← List.toFinset_finRange]
      exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr (List.nodup_finRange _))
    have hh : univ.val.map z.get = g.roots := by
      rw [he,Multiset.map_coe,List.map_get_finRange]
      exact Multiset.coe_toList _
    rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic (hf.map _),← hh,Multiset.map_map]
    rfl
  rw [← hz]
  exact hw

variable (hc : Fintype.card K = p^d)

include hc in
theorem turns (he : f.map (algebraMap K (Bar p)) = factor x) :
    ∃ π : Perm (Fin n), invariant π (p^d) x := by
  let g := (FiniteField.frobeniusAlgHom K (Bar p)).toRingHom
  have heq : factor x = factor (g ∘ x) := by
    calc
      _ = (factor x).map g := by
        rw [← he,Polynomial.map_map]
        exact congrArg (fun t : K →+* Bar p => f.map t)
          (show algebraMap K (Bar p) = g.comp (algebraMap K (Bar p)) from
            RingHom.ext fun k => ((FiniteField.frobeniusAlgHom K (Bar p)).commutes k).symm)
      _ = _ := by simp [factor,Polynomial.map_prod,Polynomial.map_sub]
  obtain ⟨π,hπ⟩ := label_shuffle heq
  refine ⟨π,fun i => (hπ i).trans ?_⟩
  rw [← hc];rfl

include hc in
theorem plain_weight (hf : f.Monic) (hx : x ∈ labels p n f) (hy : y ∈ labels p n f) :
    (∑ π : Perm (Fin n), if invariant π (p^d) x then 1 else (0:ℝ)) =
    ∑ π : Perm (Fin n), if x ∘ π = y then 1 else (0:ℝ) := by
  have hex := (mem_labels hf).mp hx
  obtain ⟨π,hπ⟩ := turns hc hex
  obtain ⟨τ,hτ⟩ := label_shuffle (hex.symm.trans ((mem_labels hf).mp hy))
  refine Fintype.sum_equiv (Equiv.mulRight (π⁻¹ * τ)) _ _ fun σ => ?_
  change _ = if x ∘ ⇑(σ * (π⁻¹ * τ)) = y then 1 else 0
  have h : invariant σ (p^d) x ↔ x ∘ ⇑(σ * (π⁻¹ * τ)) = y := by
    constructor
    · intro hσ
      funext i
      change x (σ (π.symm (τ i))) = y i
      rw [hσ,← hπ,Equiv.apply_symm_apply,hτ]
    intro hσ i
    have hh : x (σ (π.symm (τ (τ.symm (π i))))) = y _ :=
      congrFun hσ (τ.symm (π i))
    rwa [← hτ,Equiv.apply_symm_apply,Equiv.symm_apply_apply,hπ] at hh
  split_ifs <;> first | rfl | tauto

variable [NeZero d]

include hc in
theorem plain_labels (hf : f.Monic) (hd : f.natDegree = n) :
    (∑ σ : Perm (Fin n), ((fixedLabels σ d p f).card:ℝ)) =
    (Fintype.card (Perm (Fin n)) : ℝ) := by
  obtain ⟨y,hy⟩ := label_exists (p:=p) hf hd
  have hm := (mem_labels hf).mpr hy
  have he (σ : Perm (Fin n)) : ((fixedLabels σ d p f).card:ℝ) =
      ∑ x ∈ labels p n f, if invariant σ (p^d) x then 1 else (0:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,fixed_card hf,mul_one]
  simp_rw [he]
  rw [sum_comm,sum_congr rfl (fun x hx => plain_weight hc hf hx hm),sum_comm]
  have h (σ : Perm (Fin n)) :
      (∑ x ∈ labels p n f, if x ∘ σ = y then 1 else (0:ℝ)) = 1 := by
    have hy' : y ∘ σ.symm ∈ labels p n f := by
      rw [mem_labels hf,hy,factor,factor]
      exact (Equiv.prod_comp σ.symm (fun i => X - C (y i))).symm
    rw [sum_eq_single_of_mem _ hy']
    · rw [ite_eq_left (by ext i; simp)]
    intro z _ hz
    exact ite_eq_right fun e => hz (funext fun i => by
      simpa [Function.comp] using congrFun e (σ.symm i))
  simp_rw [h]
  simp

end Label
end
end GFGStep
end

/- MixedLabels -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Equiv
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime] {n d j l : ℕ} [Algebra K (Bar p)]
variable {f : K[X]} {x y : Fin n → Bar p} {σ : Perm (Fin n)}

def paired (σ : Perm (Fin j)) (τ : Perm (Fin l)) : Perm (Fin (j+l)) :=
  finSumFinEquiv.permCongr (σ.sumCongr τ)

def unite (x : Fin j → Bar p) (y : Fin l → Bar p) : Fin (j+l) → Bar p :=
  (Sum.elim x y) ∘ finSumFinEquiv.symm

theorem unite_eval (x : Fin j → Bar p) (y : Fin l → Bar p)
    (s : Fin j ⊕ Fin l) : unite x y (finSumFinEquiv s) = Sum.elim x y s := by
  simp [unite]

theorem unite_factor (x : Fin j → Bar p) (y : Fin l → Bar p) :
    factor (unite x y) = factor x * factor y := by
  unfold factor
  rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
  simp only [unite_eval,Sum.elim_inl,Sum.elim_inr]

variable [NeZero d] {π : Perm (Fin j)} {τ : Perm (Fin l)}

theorem paired_eval (π : Perm (Fin j)) (τ : Perm (Fin l)) (s : Fin j ⊕ Fin l) :
    paired π τ (finSumFinEquiv s) = finSumFinEquiv (Sum.map π τ s) := by
  simp [paired,Equiv.permCongr_apply]

def joinRoots (x : V π p d) (y : V τ p d) : V (paired π τ) p d :=
  ⟨unite x.val y.val,by
    intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [paired_eval,unite_eval,unite_eval]
    cases i with
    | inl i => exact x.property i
    | inr i => exact y.property i⟩

omit [NeZero d] in
theorem splitRootsPair (x : V (paired π τ) p d) :
    ∃ u : V π p d, ∃ v : V τ p d, joinRoots u v = x := by
  let a := fun i : Fin j => x.val (finSumFinEquiv (.inl i))
  let b := fun i : Fin l => x.val (finSumFinEquiv (.inr i))
  have ha : invariant π (p^d) a := by
    intro i
    have h := x.property (finSumFinEquiv (.inl i))
    rw [paired_eval] at h
    exact h
  have hb : invariant τ (p^d) b := by
    intro i
    have h := x.property (finSumFinEquiv (.inr i))
    rw [paired_eval] at h
    exact h
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext (funext fun i => ?_)⟩
  change unite a b i = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rw [unite_eval]
  cases i <;> rfl

omit [NeZero d] in
theorem join_inj {x u : V π p d} {y v : V τ p d} (h : joinRoots x y = joinRoots u v) :
    x = u ∧ y = v := by
  have e : unite x.val y.val = unite u.val v.val := congrArg Subtype.val h
  constructor
  · refine Subtype.ext (funext fun i => ?_)
    simpa only [unite_eval,Sum.elim_inl] using congrFun e (finSumFinEquiv (.inl i))
  refine Subtype.ext (funext fun i => ?_)
  simpa only [unite_eval,Sum.elim_inr] using congrFun e (finSumFinEquiv (.inr i))

def cuts (j l : ℕ) (f : K[X]) := ((GFG.M K j) ×ˢ (GFG.M K l)).filter
  fun h => h.1 * h.2 = f

theorem slice_cuts (hf : IsMonicOfDegree f (j+l)) :
    sliceMu j f = ∑ h ∈ cuts j l f, GFG.mu h.1 := by
  symm
  apply sum_bij (fun h _ => h.1)
  · intro h hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨(mem_product.mp h₁).1,⟨h.2,h₂.symm⟩⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' hxx
    change x = x' at hxx
    subst x'
    have hx : x ≠ 0 := (mem_M.mp (mem_product.mp (mem_filter.mp h).1).1).ne_zero
    exact Prod.ext rfl (mul_left_cancel₀ hx
      ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
  · intro x hx
    obtain ⟨hm,y,hy⟩ := mem_filter.mp hx
    exact ⟨⟨x,y⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨hm,mem_M.mpr ((mem_M.mp hm).of_mul_left (hy ▸ hf))⟩,hy.symm⟩,rfl⟩
  exact fun _ _ => rfl

variable (hc : Fintype.card K = p^d)
include hc in
theorem join_count (π : Perm (Fin j)) (τ : Perm (Fin l)) (f : K[X]) :
    (fixedLabels (paired π τ) d p f).card =
      ∑ h ∈ cuts j l f, (fixedLabels π d p h.1).card * (fixedLabels τ d p h.2).card := by
  simp_rw [← card_product]
  rw [← card_sigma]
  symm
  apply card_bij (fun a _ => joinRoots a.snd.1 a.snd.2)
  · rintro ⟨⟨g,h⟩,x,y⟩ hxy
    have he : g*h=f := (mem_filter.mp (mem_sigma.mp hxy).1).2
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hxy).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change f.map _ = factor (unite x.val y.val)
    rw [← he,Polynomial.map_mul,unite_factor]
    exact congrArg₂ (·*·) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · rintro ⟨⟨g,h⟩,x,y⟩ hxy ⟨⟨g',h'⟩,x',y'⟩ hxy' he
    obtain ⟨rfl,rfl⟩ := join_inj he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hxy).2
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_sigma.mp hxy').2
    have hg : g = g' := Polynomial.map_injective _ (algebraMap K (Bar p)).injective
      ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
    have hh : h = h' := Polynomial.map_injective _ (algebraMap K (Bar p)).injective
      ((mem_filter.mp hy).2.trans (mem_filter.mp hy').2.symm)
    cases hg; cases hh; rfl
  intro z hz
  obtain ⟨x,y,rfl⟩ := splitRootsPair z
  obtain ⟨g,hg,hd,eg⟩ := descends hc x
  obtain ⟨h,hh,hn,eh⟩ := descends hc y
  have he : g*h=f := by
    apply Polynomial.map_injective _ (algebraMap K (Bar p)).injective
    rw [Polynomial.map_mul,eg,eh,← unite_factor]
    exact (mem_filter.mp hz).2.symm
  refine ⟨⟨(g,h),(x,y)⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_M.mpr ⟨hd,hg⟩,mem_M.mpr ⟨hn,hh⟩⟩,he⟩
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,eg⟩,mem_filter.mpr ⟨mem_univ _,eh⟩⟩

def mixedWeight (j l : ℕ) (s : Perm (Fin j) × Perm (Fin l)) := parity s.1

include hc in
theorem mixed_labels (ho : ringChar K ≠ 2) (hf : IsMonicOfDegree f (j+l)) :
    (∑ s : Perm (Fin j) × Perm (Fin l), mixedWeight j l s *
      (fixedLabels (paired s.1 s.2) d p f).card) =
    (Fintype.card (Perm (Fin j) × Perm (Fin l)) : ℝ) *
      ((-1)^j * sliceMu j f) := by
  simp only [join_count hc,Nat.cast_sum,Nat.cast_mul,mul_sum,mixedWeight]
  rw [sum_comm,slice_cuts hf,mul_sum,mul_sum]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hh).1
  have hu := mem_M.mp hu
  have hv := mem_M.mp hv
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_assoc,← mul_sum,plain_labels hc hv.monic hv.natDegree_eq,
    ← sum_mul,signed_labels hc ho hu.monic hu.natDegree_eq]
  rw [Fintype.card_prod,Nat.cast_mul];ring

end Label
end
end GFGStep
end

/- MixedSlices -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Equiv
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime] {n d j l : ℕ} [Algebra K (Bar p)]
variable {f : K[X]} {x : Fin n → Bar p} {σ : Perm (Fin n)}

open ProductFiber FqtBezoutUnitsAndProgressionAvgAux
variable {a g : K[X]} {b : K}
variable {J : Type} {α : J → Bar p} (hc : Fintype.card K = p^d)

variable (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hg : g.Monic) (hs : Squarefree g)
variable [NeZero d] [Fintype J]

def mixed (n j : ℕ) (g a : K[X]) (b : K) : ℝ :=
  ∑ f ∈ classes n g a b, sliceMu j f

def mixedResponse (j l d : ℕ) [NeZero d] (α β : J → Bar p) (b : Bar p) : ℝ :=
  ∑ s : Perm (Fin j) × Perm (Fin l), mixedWeight j l s *
    (Board.traced (paired s.1 s.2) d α β b).card

include hc ha he hg hs in
theorem mixed_response (ho : ringChar K ≠ 2) (j l : ℕ) (a : K[X]) (b : K) :
    mixedResponse j l d α (Count.valAt (j+l) a ∘ α) (-algebraMap K (Bar p) b) =
    (Fintype.card (Perm (Fin j) × Perm (Fin l)) : ℝ) *
      ((-1)^j * mixed (j+l) j g a b) := by
  have hh (s : Perm (Fin j) × Perm (Fin l)) :
      mixedWeight j l s *
        (Board.traced (paired s.1 s.2) d α (Count.valAt (j+l) a ∘ α) (-algebraMap K (Bar p) b)).card =
      ∑ f ∈ classes (j+l) g a b, mixedWeight j l s * (fixedLabels (paired s.1 s.2) d p f).card := by
    rw [← mul_sum,← Nat.cast_sum,← word_count hc ha he hg hs]
    rfl
  unfold mixedResponse
  simp_rw [hh]
  rw [sum_comm,mixed,mul_sum,mul_sum]
  exact sum_congr rfl fun f hf => mixed_labels hc ho (mem_classes.mp hf).1

theorem mixed_difference [NeZero (j+l)] [Nontrivial (Fin (j+l))]
    {B : Type} [Fintype B] {τ : Perm J} {β γ : J → Bar p} {t : Bar p}
    (ho : Odd p) (hB : Fintype.card B + 1 = Fintype.card J)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0)
    (r : J) (ha : invariant τ (p^d) α) (ht : t ^ (p^d) = t)
    (hr : ∀ σ : Perm (Fin (j+l)), Board.Ready B (padicResidueLift p) σ τ d α β γ t) :
    |mixedResponse j l d α β t - mixedResponse j l d α γ t| ≤
    (Fintype.card (Perm (Fin j) × Perm (Fin l)) : ℝ) *
    (combined (j+l) B J * Real.sqrt ((p^d:ℕ):ℝ) ^ (j+l - Fintype.card J - 1)) := by
  rw [mixedResponse,mixedResponse,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s _
  rw [← mul_sub,abs_mul,mixedWeight,abs_parity,one_mul]
  have h := Board.traced_difference (0:Fin (j+l)) ho hB hβ hb hγ hg r ha ht (hr (paired s.1 s.2))
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=fun σ => (Board.allowance (0:Fin (j+l)) σ B J : ℝ))
      (fun _ _ => by positivity) (mem_univ _)) (by positivity))

include hc ha he hg hs in
theorem mixed_regular [NeZero n] [Nontrivial (Fin n)]
    {B : Type} [Fintype B] {τ : Perm J} {a' : K[X]}
    (hj : j ≤ n) (ho : Odd p) (hoK : ringChar K ≠ 2) (hB : Fintype.card B + 1 = Fintype.card J)
    (r : J) (ht : invariant τ (p^d) α)
    (hu : IsCoprime a g) (hv : IsCoprime a' g)
    (hr : ∀ σ : Perm (Fin n), Board.Ready B (padicResidueLift p) σ τ d α
      (Count.valAt n a ∘ α) (Count.valAt n a' ∘ α) (-algebraMap K (Bar p) b)) :
    |mixed n j g a b - mixed n j g a' b| ≤ combined n B J *
      Real.sqrt (Fintype.card K) ^ (n - Fintype.card J - 1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  let z := -algebraMap K (Bar p) b
  have hz : z ^ (p^d) = z := by
    rw [← hc]
    change (-algebraMap K (Bar p) b)^Fintype.card K = _
    rw [← map_neg,← map_pow,FiniteField.pow_card,map_neg]
  have h := mixed_difference ho hB
    (Count.values_turn hc ht (j+l) a) (fun i => Count.val_ne (j+l) hu (ha i))
    (Count.values_turn hc ht (j+l) a') (fun i => Count.val_ne (j+l) hv (ha i)) r ht hz hr
  rw [mixed_response hc ha he hg hs hoK,mixed_response hc ha he hg hs hoK,
    ← mul_sub,← mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast] at h
  rw [hc]
  exact (mul_le_mul_iff_right₀ (by positivity :
    (0:ℝ) < Fintype.card (Perm (Fin j) × Perm (Fin l)))).mp h

variable {m H : ℕ} {u : K} {a' : K[X]}
open LiftTrace

include hc hg hs in
theorem mixed_slices [NeZero n] [Nontrivial (Fin n)]
    (hH : ∀ σ : Perm (Fin n), PoorBound (Fin m) (padicResidueLift p)
      σ (none : Option (Fin m)) H)
    (hj : j ≤ n) (ho : Odd p) (hoK : ringChar K ≠ 2) (hm : g.natDegree = m)
    (hu : g.eval u ≠ 0) (h₁ : IsCoprime a g) (h₂ : IsCoprime a' g) (b : K) :
    ∃ T : Finset K, T.card ≤ n.factorial * H + 1 ∧ ∀ v ∉ T,
      |mixed n j (extendG g u) (extendA g a u v) b -
        mixed n j (extendG g u) (extendA g a' u v) b| ≤
      combined n (Fin m) (Option (Fin m)) * Real.sqrt (Fintype.card K) ^ (n - m - 2) := by
  obtain ⟨z,hi,h₀,hz,he⟩ := Count.labels (p:=p) hu hg hs hm
  obtain ⟨τ,ht⟩ := Count.roots_turn hc hz he hi
  have hβ (x : K[X]) (hx : IsCoprime x g) (j : Option (Fin m)) :
      (Count.valAt n (extendA g x u 1) ∘ z) j ≠ 0 :=
    Count.val_ne n (extendA_unit hx hu one_ne_zero) (hz j)
  obtain ⟨T,hT,hgood⟩ := few_all (padicResidueLift p) τ (Fin m) hH
    (Count.newValue (K:=K) p n) (Count.newValue_inj p n) hc.le (NeZero.pos d)
    (Count.fixes_extra hi h₀ hc ht) hi ht (hβ _ h₁) (hβ _ h₂) (-algebraMap K (Bar p) b)
  rw [@Fintype.card_perm (Fin n) (fun a b => Classical.propDecidable (a = b)) _,Fintype.card_fin] at hT
  refine ⟨insert 0 T,(card_insert_le _ _).trans (Nat.add_le_add_right hT 1),?_⟩
  intro v hv
  rw [mem_insert,not_or] at hv
  have hn : Count.newValue p n v ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((map_ne_zero (algebraMap K (Bar p))).mpr hv.1)
  have hr (σ : Perm (Fin n)) := hgood v hv.2 hn σ
  have hb := mixed_regular (n:=n) (B:=Fin m) (b:=b) hc hz he (extendG_monic hg u)
    (extendG_square hs hu) hj ho hoK (by simp) none ht (extendA_unit h₁ hu hv.1)
    (extendA_unit h₂ hu hv.1) (by
      intro σ
      rw [Count.changed hu hi h₀ hz hg n a v,Count.changed hu hi h₀ hz hg n a' v]
      exact hr σ)
  rw [Fintype.card_option,Fintype.card_fin,show n-(m+1)-1=n-m-2 by omega] at hb
  exact hb

def mixedSliceBound (p n m H : ℕ) (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p]
    (g a a' : K[X]) (u b : K) (j : ℕ), j ≤ n → g.Monic → g.natDegree = m → Squarefree g →
    IsCoprime a g → IsCoprime a' g → g.eval u ≠ 0 →
    ∃ T : Finset K, T.card ≤ H ∧ ∀ v ∉ T,
      |mixed n j (extendG g u) (extendA g a u v) b -
        mixed n j (extendG g u) (extendA g a' u v) b| ≤
      C * Real.sqrt (Fintype.card K) ^ (n-m-2)

theorem uniform_mixed (ho : Odd p) (hn : 2 ≤ n) (hm : 1 ≤ m) (ht : n < p * (m+1)) :
    ∃ (H : ℕ) (C : ℝ), 0 ≤ C ∧ mixedSliceBound p n m H C := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];exact hn)
  obtain ⟨H,hH⟩ := uniform_exception (I:=Fin n) (Fin m) (none : Option (Fin m))
    (p:=p) (by simp only [Fintype.card_option,Fintype.card_fin];exact ht)
    (by simp only [Fintype.card_option,Fintype.card_fin];omega) (by simp)
    (padicResidueLift p)
  refine ⟨n.factorial * H + 1,combined n (Fin m) (Option (Fin m)),
    by unfold combined;positivity,?_⟩
  intro F _ _ _ G A A' u b j hj hG hM hS hA hA' hU
  obtain ⟨e,_,he⟩ := FiniteField.card F p
  let f := FiniteField.ringEquivOfCardEq (K:=F) (K':=Toric.Ext p e 1)
    (he.trans (std_card _ e.pos).symm)
  let _ : Algebra F (Bar p) := ((FqSubfield p e 1).subtype.comp f.toRingHom).toAlgebra
  have hoK : ringChar F ≠ 2 := by
    rw [ringChar.eq F p];intro h;rw [h] at ho;norm_num at ho
  exact mixed_slices he hG hS hH hj ho hoK hM hU hA hA' b

end Label
end
end GFGStep
end

/- SliceFactor -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

theorem slice_high (hj : n < j) (hf : IsMonicOfDegree f n) :
    sliceMu j f = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  have := natDegree_le_of_dvd hd hf.ne_zero
  rw [(mem_M.mp hx).natDegree_eq,hf.natDegree_eq] at this
  omega

theorem slice_cap (hf : IsMonicOfDegree f n) (j : ℕ) :
    |sliceMu j f| ≤ (2:ℝ)^n := by
  have he : (GFG.M K j).filter (fun c => c ∣ f) ⊆ monDiv n f := by
    intro a ha
    exact (mem_monDiv hf).mpr ⟨(mem_M.mp (mem_filter.mp ha).1).monic,(mem_filter.mp ha).2⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun c _ => GFG.mu_abs c)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card he).trans (divisor_number hf)

omit [Fintype K] in
theorem new_divisor (hp : GFGSeries.Good P) (hc : c.Monic)
    (hd : c ∣ P*f) (hf : ¬c ∣ f) (hu : GFG.mu c ≠ 0) :
    P ∣ c ∧ ¬P ∣ f ∧ P.natDegree ≤ c.natDegree := by
  have h : P ∣ c := by
    by_contra he
    exact hf ((hp.2.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hd)
  refine ⟨h,?_,natDegree_le_of_dvd h hc.ne_zero⟩
  intro hpf
  obtain ⟨w,rfl⟩ := h
  have hw : IsCoprime w P := by
    rw [mu_mul_prime hp (hp.1.of_mul_monic_left hc)] at hu
    exact of_not_not (fun he => hu (ite_eq_right he))
  have hwd : w ∣ f := (mul_dvd_mul_iff_left hp.1.ne_zero).mp hd
  exact hf (hw.symm.mul_dvd hpf hwd)

theorem slice_step (hp : GFGSeries.Good P) (j : ℕ) (f : K[X]) :
    sliceMu j (P*f) = sliceMu j f -
      if ¬ P ∣ f ∧ P.natDegree ≤ j then sliceMu (j-P.natDegree) f else 0 := by
  have he : (GFG.M K j).filter (· ∣ f) ⊆ (GFG.M K j).filter (· ∣ P*f) :=
    (fun c hc =>
      mem_filter.mpr ⟨(mem_filter.mp hc).1,dvd_mul_of_dvd_right (mem_filter.mp hc).2 _⟩)
  rw [sub_eq_add_neg,← sub_eq_iff_eq_add',sliceMu,sliceMu,← sum_sdiff he,add_sub_cancel_right]
  by_cases h : ¬ P ∣ f ∧ P.natDegree ≤ j
  · rw [ite_eq_left h,sliceMu,← sum_neg_distrib]
    symm
    apply sum_bij (fun w _ => P*w)
    · intro w hw
      obtain ⟨hw,hd⟩ := mem_filter.mp hw
      have hm := (show IsMonicOfDegree P P.natDegree from ⟨rfl,hp.1⟩).mul (mem_M.mp hw)
      rw [Nat.add_sub_of_le h.2] at hm
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_M.mpr hm,mul_dvd_mul_left _ hd⟩,fun he =>
        h.1 (dvd_trans (dvd_mul_right P w) (mem_filter.mp he).2)⟩
    · exact fun _ _ _ _ he => mul_left_cancel₀ hp.1.ne_zero he
    · intro c hc
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hc
      obtain ⟨h₁,hd⟩ := mem_filter.mp h₁
      have hd' : P ∣ c := by
        by_contra he
        exact h₂ (mem_filter.mpr ⟨h₁,(hp.2.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hd⟩)
      obtain ⟨w,rfl⟩ := hd'
      refine ⟨w,mem_filter.mpr ⟨mem_M.mpr ?_,(mul_dvd_mul_iff_left hp.1.ne_zero).mp hd⟩,rfl⟩
      exact (show IsMonicOfDegree P P.natDegree from ⟨rfl,hp.1⟩).of_mul_left
        (by rw [Nat.add_sub_of_le h.2];exact mem_M.mp h₁)
    intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    rw [mu_mul_prime hp (mem_M.mp hw).monic,ite_eq_left
      (hp.2.coprime_iff_not_dvd.mpr (fun he => h.1 (dvd_trans he hd))).symm]
  rw [ite_eq_right h,neg_zero]
  apply sum_eq_zero
  intro c hc
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hc
  obtain ⟨h₁,hd⟩ := mem_filter.mp h₁
  by_contra hu
  have ht := (new_divisor hp (mem_M.mp h₁).monic hd
    (fun hf => h₂ (mem_filter.mpr ⟨h₁,hf⟩)) hu).2
  rw [(mem_M.mp h₁).natDegree_eq] at ht
  exact h ht

end Label
end
end GFGStep
end

/- MixedInduction -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

def mixedZero (n j : ℕ) (g a : K[X]) (u b : K) :=
  mixed n j (extendG g u) (extendA g a u 0) b

theorem mixed_split (hu : g.eval u ≠ 0) (n j : ℕ) (a : K[X]) (b : K) :
    mixed n j g a b = ∑ v, mixed n j (extendG g u) (extendA g a u v) b := by
  unfold mixed
  rw [← sum_fiberwise (classes n g a b) (fun f => f.eval u)]
  refine sum_congr rfl fun v _ => sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_filter,mem_classes,mem_classes,extend_dvd hu]
  tauto

theorem mixed_zero (hu : g.eval u ≠ 0) (n j : ℕ) (a : K[X]) (b : K) :
    mixedZero n j g a u b =
      ∑ f ∈ classes n g a b with (X - C u) ∣ f, sliceMu j f := by
  unfold mixedZero mixed
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_filter,mem_classes,mem_classes,extend_dvd hu,dvd_iff_isRoot,IsRoot]
  tauto

theorem mixed_reduce (hu : g.eval u ≠ 0)
    (he : ∀ f, g ∣ (X-C u) * f - a ↔ g ∣ f - c) (n j : ℕ) (b : K) :
    mixedZero (n+1) j g a u b = mixed n j g c (b+u) -
      if 1 ≤ j then mixed n (j-1) g c (b+u) - mixedZero n (j-1) g c u (b+u) else 0 := by
  have h := mul_fiber (monic_X_sub_C u) he n b (sliceMu j)
  rw [natDegree_X_sub_C,add_comm 1,nextCoeff_X_sub_C,sub_neg_eq_add] at h
  have hp : GFGSeries.Good (X-C u) := ⟨monic_X_sub_C _,irreducible_X_sub_C _⟩
  rw [mixed_zero hu,h,mixed_zero hu,mixed,mixed,sum_filter,← sum_sub_distrib,ite_sum_zero,
    ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [slice_step hp,natDegree_X_sub_C]
  by_cases h : X - C u ∣ f <;> simp [h]

theorem class_last (hn : 0 < n) (hm : n ≤ g.natDegree + 1)
    (a : K[X]) (b : K) : (classes n g a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro f hf c hc
  obtain ⟨hf,hu,hx⟩ := mem_classes.mp hf
  obtain ⟨hc,hv,hy⟩ := mem_classes.mp hc
  by_contra he
  have ht : g ∣ f-c := by simpa using dvd_sub hu hv
  have h1 := natDegree_le_of_dvd ht (sub_ne_zero.mpr he)
  have h2 := hf.natDegree_sub_lt hn.ne' hc
  have hz := hx.trans hy.symm
  simp only [Polynomial.nextCoeff,hf.natDegree_eq,hc.natDegree_eq,ite_eq_right hn.ne'] at hz
  have hw : (f-c).coeff (n-1) = 0 := by rw [coeff_sub,hz,sub_self]
  rw [show n-1=(f-c).natDegree by omega,coeff_natDegree] at hw
  exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr he) hw

theorem mixed_cap (n j : ℕ) (g a : K[X]) (b : K) :
    |mixed n j g a b| ≤ (classes n g a b).card * (2:ℝ)^n := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_card_nsmul (classes n g a b) (fun f => |sliceMu j f|) ((2:ℝ)^n)
    (fun f hf => slice_cap (mem_classes.mp hf).1 j))

theorem mixed_trivial (n j : ℕ) (g a : K[X]) (b : K) :
    |mixed n j g a b| ≤ (Fintype.card K : ℝ)^n * 2^n := by
  apply (mixed_cap _ _ _ _ _).trans
  have he := card_le_card (filter_subset (s:=GFG.M K n)
    (fun f => g ∣ f-a ∧ f.nextCoeff=b))
  rw [card_M] at he
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

theorem mixed_last (hn : 0 < n) (hm : n ≤ g.natDegree + 1)
    (j : ℕ) (a : K[X]) (b : K) : |mixed n j g a b| ≤ 2^n := by
  exact (mixed_cap _ _ _ _ _).trans (mul_le_of_le_one_left (by positivity)
    (by exact_mod_cast class_last hn hm a b))

theorem mixed_high (hj : n < j) (g a : K[X]) (b : K) : mixed n j g a b = 0 :=
  sum_eq_zero fun _ hf => slice_high hj (mem_classes.mp hf).1

def MixPair (p n m : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a a' : K[X]) (b : K) (j : ℕ),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g → IsCoprime a' g →
    |mixed n j g a b - mixed n j g a' b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m)

def MixZeroPair (p n m : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a a' : K[X]) (b u : K) (j : ℕ),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g → IsCoprime a' g → g.eval u ≠ 0 →
    |mixedZero n j g a u b - mixedZero n j g a' u b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m-1)

theorem mix_last (p : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hd : n ≤ m+1) :
    MixPair p n m (2^n+2^n) ∧ MixZeroPair p n m (2^n+2^n) := by
  have hw {F : Type} [Field F] [Fintype F] {G : F[X]} (A B : F[X]) (b : F) (j : ℕ)
      (h : n ≤ G.natDegree+1) (k : ℕ) :
      |mixed n j G A b - mixed n j G B b| ≤ (2^n+2^n) * Real.sqrt (Fintype.card F) ^ k := by
    refine (abs_sub _ _).trans ((add_le_add (mixed_last (by omega) h j A b)
      (mixed_last (by omega) h j B b)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sqrt_ge_one _) (n:=k))
  constructor
  · intro F _ _ _ G A B b j _ h _ _ _
    exact hw _ _ _ _ (by omega) _
  intro F _ _ _ G A B b u j hg h _ _ _ _
  exact hw _ _ _ _ (by rw [extendG_degree hg];omega) _

variable {A B C₀ : ℝ} {H : ℕ}

theorem mix_zero_pair (hn : m ≤ n)
    (hA : 0 ≤ A) (h₁ : MixPair p n m A) (h₂ : MixZeroPair p n m A) :
    MixZeroPair p (n+1) m (3*A) := by
  intro F _ _ _ G a a' b u j hg hdeg hs ha ha' hu
  obtain ⟨c,hc,ec⟩ := inverse_class ha (linear_unit hu)
  obtain ⟨c',hc',ec'⟩ := inverse_class ha' (linear_unit hu)
  rw [mixed_reduce hu ec,mixed_reduce hu ec',sub_sub_sub_comm,show n+1-m-1=n-m by omega]
  have h (t) := h₁ F G c c' (b+u) t hg hdeg hs hc hc'
  have hz := (h₂ F G c c' (b+u) u (j-1) hg hdeg hs hc hc' hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (sqrt_ge_one F)
      (show n-m-1 ≤ n-m by omega)) hA)
  refine (abs_sub _ _).trans (le_trans (add_le_add (h j) ?_)
    (le_of_eq (by ring : A * Real.sqrt (Fintype.card F) ^ (n-m) +
      (A * Real.sqrt (Fintype.card F) ^ (n-m) + A * Real.sqrt (Fintype.card F) ^ (n-m)) =
        3*A * Real.sqrt (Fintype.card F) ^ (n-m))))
  split
  · rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (h _) hz)
  rw [sub_self,abs_zero]; positivity

theorem next_mix (hn : n = m + (d + 2))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (h₁ : MixPair p n (m+1) A) (h₂ : MixZeroPair p n m B) (h₃ : mixedSliceBound p n m H C₀) :
    MixPair p n m (2*((m:ℝ)^n*2^n) + ((H:ℝ)*(A+B+1)+C₀)) := by
  intro F _ _ _ G a a' b j hg hdeg hs ha ha'
  have hpos : 0 ≤ (H:ℝ)*(A+B+1)+C₀ := by positivity
  rw [show n-m=d+2 by omega]
  by_cases hj : n < j
  · rw [mixed_high hj,mixed_high hj,sub_self,abs_zero];positivity
  by_cases hq : G.natDegree < Fintype.card F
  · obtain ⟨u,hu⟩ := fresh hg hq
    obtain ⟨T,hT,ht⟩ := h₃ F G a a' u b j (by omega) hg hdeg hs ha ha' hu
    rw [mixed_split hu n j a,mixed_split hu n j a',← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2*((m:ℝ)^n*2^n))) (by positivity))
    apply scale_split (add_nonneg hA hB) hC hT
    · intro v _
      by_cases hv : v = 0
      · subst v
        have h := h₂ F G a a' b u j hg hdeg hs ha ha' hu
        rw [show n-m-1=d+1 by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h := h₁ F _ _ _ b j (extendG_monic hg u) ((extendG_degree hg _).trans (by omega))
        (extendG_square hs hu) (extendA_unit ha hu hv) (extendA_unit ha' hu hv)
      rw [show n-(m+1)=d+1 by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro v hv
    have h := ht v hv
    rwa [show n-m-2=d by omega] at h
  have hc : (Fintype.card F:ℝ) ≤ m := by exact_mod_cast (show Fintype.card F ≤ m by omega)
  refine (abs_sub _ _).trans ((add_le_add (mixed_trivial _ _ _ _ _)
    (mixed_trivial _ _ _ _ _)).trans ?_)
  rw [← two_mul]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc n) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_right hpos)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sqrt_ge_one _) (n:=d+2)))

theorem all_mixed [Fact p.Prime] (ho : Odd p) (d : ℕ) (hm : 1 ≤ m)
    (hd : m + d = n) (ht : n < p*(m+1)) :
    ∃ A : ℝ, 0 ≤ A ∧ MixPair p n m A ∧ MixZeroPair p n m A := by
  induction d generalizing n m with
  | zero =>
    obtain ⟨h₁,h₂⟩ := mix_last p hm (n:=n) (by omega) (by omega)
    exact ⟨2^n+2^n,by positivity,h₁,h₂⟩
  | succ d ih =>
    cases d with
    | zero =>
      obtain ⟨h₁,h₂⟩ := mix_last p hm (n:=n) (by omega) (by omega)
      exact ⟨2^n+2^n,by positivity,h₁,h₂⟩
    | succ d =>
      obtain ⟨A,hA,h₁,_⟩ := ih (n:=n) (m:=m+1) (by omega) (by omega) (by
        rw [Nat.mul_add p (m+1) 1];omega)
      obtain ⟨B,hB,h₂,h₃⟩ := ih (n:=n-1) (m:=m) hm (by omega) (by omega)
      have hz := mix_zero_pair (by omega) hB h₂ h₃
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hz
      obtain ⟨H,T,hT,hs⟩ := uniform_mixed ho (by omega) hm ht
      have hr := next_mix (d:=d) (by omega) hA (by positivity) hT h₁ hz hs
      let R := 2*((m:ℝ)^n*2^n) + ((H:ℝ)*(A+3*B+1)+T)
      have hp : 0 ≤ R := by unfold R;positivity
      refine ⟨R+3*B,by positivity,?_,?_⟩
      · intro F _ _ _ G a a' b j h₁ h₂ h₃ h₄ h₅
        exact (hr F G a a' b j h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))
      intro F _ _ _ G a a' b u j h₁ h₂ h₃ h₄ h₅ h₆
      exact (hz F G a a' b u j h₁ h₂ h₃ h₄ h₅ h₆).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hp) (by positivity))

end Label
end
end GFGStep
end

/- MixedAbsolute -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

theorem mixed_test (j l : ℕ) (V : K[X] → ℝ) :
    ∑ f ∈ GFG.M K (j+l), sliceMu j f * V f =
      ∑ B ∈ GFG.M K l, ∑ c ∈ GFG.M K j, GFG.mu c * V (c*B) := by
  let s := GFG.M K j ×ˢ GFG.M K l
  have ht (x : K[X] × K[X]) (hx : x ∈ s) : x.1*x.2 ∈ GFG.M K (j+l) := by
    obtain ⟨hc,hB⟩ := mem_product.mp hx
    exact mem_M.mpr ((mem_M.mp hc).mul (mem_M.mp hB))
  let W (x : K[X] × K[X]) := GFG.mu x.1 * V (x.1*x.2)
  rw [sum_comm (s:=GFG.M K l),← sum_product']
  change _ = ∑ x ∈ s, W x
  rw [← sum_fiberwise_of_maps_to (g:=fun x : K[X] × K[X] => x.1*x.2) ht]
  apply sum_congr rfl
  intro f hf
  rw [slice_cuts (mem_M.mp hf),sum_mul]
  exact sum_congr rfl fun h hh =>
    congrArg (fun z => GFG.mu h.1 * V z) (mem_filter.mp hh).2.symm

def mixedTrace (n j : ℕ) (g : K[X]) (b : K) : ℝ :=
  ∑ f ∈ GFG.M K n with IsCoprime f g ∧ f.nextCoeff = b, sliceMu j f

theorem mixed_trace_estimate (hg : g.Monic) (j l : ℕ) (b : K) :
    |mixedTrace (j+l) j g b| ≤ q K^l * (2^g.natDegree * q K * 2^j) := by
  let V := fun f : K[X] => if IsCoprime f g ∧ f.nextCoeff = b then (1:ℝ) else 0
  have he : mixedTrace (j+l) j g b = ∑ f ∈ GFG.M K (j+l), sliceMu j f * V f := by
    simp [mixedTrace,V,sum_filter]
  rw [he,mixed_test]
  apply abs_monic_sum
  intro B hB
  by_cases hb : IsCoprime B g
  · refine le_trans (le_of_eq ?_) (trace_estimate j hg (b-B.nextCoeff))
    rw [traceSum,sum_filter]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    simp only [V,IsCoprime.mul_left_iff,hb,and_true,
      (mem_M.mp hf).monic.nextCoeff_mul (mem_M.mp hB).monic,eq_sub_iff_add_eq,mul_ite,
      mul_one,mul_zero]
  simp only [V,IsCoprime.mul_left_iff,hb,and_false,false_and,ite_false,mul_zero,sum_const_zero,abs_zero]
  unfold q; positivity

theorem phi_residues (hg : g.Monic) :
    GFGSeries.phi g = (residues g).card := by
  have he : {a : K[X] | a.degree < g.degree ∧ IsCoprime a g} = ↑(residues g) := by
    ext f
    simp only [residues,Set.mem_ofPred_eq,mem_coe,mem_filter,mem_box,degree_eq_natDegree hg.ne_zero]
  rw [GFGSeries.phi,he,Set.ncard_coe_finset]

theorem mixed_residues (n j : ℕ) (hg : g.Monic) (b : K) :
    ∑ r ∈ residues g, mixed n j g r b = mixedTrace n j g b := by
  let s := (GFG.M K n).filter fun f => IsCoprime f g ∧ f.nextCoeff = b
  have h (f) (hf : f ∈ s) : f %ₘ g ∈ residues g :=
    rem_mem hg (mem_filter.mp hf).2.1
  unfold mixedTrace
  rw [← sum_fiberwise_of_maps_to (g:=fun f => f %ₘ g) h]
  refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
  obtain ⟨hr,hc⟩ := mem_filter.mp hr
  have he : r %ₘ g = r := (modByMonic_eq_self_iff hg).mpr (by
    rw [degree_eq_natDegree hg.ne_zero];exact mem_box.mp hr)
  ext f
  rw [mem_classes,mem_filter,show s = _ from rfl]
  constructor
  · rintro ⟨hf,hd,hb⟩
    exact ⟨mem_filter.mpr ⟨mem_M.mpr hf,unit_of_dvd_sub hc hd,hb⟩,
      (modByMonic_eq_of_dvd_sub hg hd).trans he⟩
  rintro ⟨hf,hr⟩
  obtain ⟨hm,_,hb⟩ := mem_filter.mp hf
  exact ⟨mem_M.mp hm,hr ▸ mod_dvd f g,hb⟩

theorem residue_estimate (hg : g.Monic) (hs : Squarefree g) (b : K)
    (hl : l+1 ≤ g.natDegree) :
    |mixedTrace (j+l) j g b| ≤ (residues g).card * (2:ℝ)^(2*g.natDegree+j) := by
  have hp : 1 ≤ q K := by unfold q;exact_mod_cast Fintype.card_pos
  refine (mixed_trace_estimate hg _ _ _).trans ?_
  have hd := (pow_le_pow_right₀ hp hl).trans (phi_lower hg hs)
  rw [phi_residues hg,pow_succ] at hd
  rw [show q K^l * (2^g.natDegree * q K * 2^j) =
    (q K^l*q K)*(2:ℝ)^g.natDegree*2^j by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity))
    (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_
  rw [two_mul,pow_add,pow_add]
  ring

theorem single_mixed (hg : g.Monic) (hsq : Squarefree g) (n j : ℕ) (a : K[X]) (b : K)
    (hj : j ≤ n) (hl : n-j+1 ≤ g.natDegree)
    {R : ℝ} (h : ∀ r, IsCoprime r g → |mixed n j g a b - mixed n j g r b| ≤ R) :
    |mixed n j g a b| ≤ R + 2^(2*g.natDegree+j) := by
  let s := residues g
  have hs : 0 < s.card := lt_of_lt_of_le (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (enough_units (by omega))
  have hx : |mixedTrace n j g b| ≤ (s.card:ℝ) * 2^(2*g.natDegree+j) := by
    simpa [s,Nat.add_sub_of_le hj] using (residue_estimate (j:=j) hg hsq b hl)
  have he : (s.card:ℝ) * mixed n j g a b =
      (∑ r ∈ s, (mixed n j g a b - mixed n j g r b)) + mixedTrace n j g b := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mixed_residues _ _ hg,sub_add_cancel]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card),← abs_mul,he,abs_of_nonneg
    (Nat.cast_nonneg (α:=ℝ) s.card),mul_add]
  refine (abs_add_le ..).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hx)
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
    (fun r => |mixed n j g a b - mixed n j g r b|) R (fun r hr => h r (mem_filter.mp hr).2)

def MixAbsolute (p n m j : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a : K[X]) (b : K),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g →
    |mixed n j g a b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m)

theorem mix_absolute [Fact p.Prime] (ho : Odd p)
    (hj : j ≤ n) (hl : n-j+1 ≤ m) (hn : m ≤ n) (ht : n < p * (m+1)) :
    ∃ A : ℝ, 0 ≤ A ∧ MixAbsolute p n m j A := by
  obtain ⟨A,hA,h₁,_⟩ := all_mixed ho (n-m) (by omega) (Nat.add_sub_of_le hn) ht
  refine ⟨A+2^(2*m+j),by positivity,?_⟩
  intro F _ _ _ G a b hg hd hs ha
  apply (single_mixed hg hs n j a b hj (by omega)
    (fun r hr => h₁ F G a r b j hg hd hs ha hr)).trans
  rw [hd,add_mul]
  exact add_le_add_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (sqrt_ge_one _))) _

end Label
end
end GFGStep
end

/- SliceZeta -/
section
open Finset Polynomial
open scoped Classical BigOperators Topology

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field E] [Fintype E]
variable {D f g N c z B Q P a b : F[X]} {j k l m n r t d s p A : ℕ}
variable {J I H : Type}

namespace Label

def sliceZ (j : ℕ) (f : F[X]) : ℤ :=
  ∑ c ∈ GFG.M F j with c ∣ f, muZ c

theorem sliceZ_cast (j : ℕ) (f : F[X]) : (sliceZ j f:ℝ) = sliceMu j f := by
  simp [sliceZ,sliceMu,muZ_cast]

def signs (f : F[X]) := ∏ P ∈ primesOf f, (1-X^P.natDegree : ℤ[X])

omit [Fintype F] in
theorem sign_step (hp : GFGSeries.Good P) (hf : f.Monic) :
    signs (P*f) = if P ∣ f then signs f else (1-X^P.natDegree) * signs f := by
  have h : primesOf (P*f) = insert P (primesOf f) := by
    ext c
    rw [in_primes (hp.1.mul hf),mem_insert,in_primes hf]
    constructor
    · rintro ⟨hc,hd⟩
      exact (hc.2.prime.dvd_mul.mp hd).imp (hc.eq hp) (fun h => ⟨hc,h⟩)
    rintro (rfl|⟨hc,hd⟩)
    · exact ⟨hp,dvd_mul_right _ _⟩
    exact ⟨hc,dvd_mul_of_dvd_right hd _⟩
  unfold signs
  rw [h]
  by_cases hd : P ∣ f
  · rw [ite_eq_left hd,insert_eq_of_mem ((in_primes hf).mpr ⟨hp,hd⟩)]
  rw [ite_eq_right hd,prod_insert (fun hm => hd ((in_primes hf).mp hm).2)]

theorem signs_coeff (hf : f.Monic) (j : ℕ) :
    ((signs f).coeff j : ℝ) = sliceMu j f := by
  induction f using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf
      generalizing j with
  | h f ih =>
    by_cases h : IsUnit f
    · rw [hf.eq_one_of_isUnit h]
      have h1 : primesOf (1:F[X]) = ∅ := by
        ext z
        simp only [in_primes monic_one,notMem_empty,iff_false]
        exact fun hh => hh.1.2.not_isUnit (isUnit_of_dvd_one hh.2)
      rw [signs,h1,prod_empty,coeff_one]
      by_cases hj : j = 0
      · simp [hj,sliceMu,GFG.mu,sum_filter]
      rw [slice_high (by omega) (show IsMonicOfDegree (1:F[X]) 0 from
        ⟨natDegree_one,monic_one⟩)]
      simp [hj]
    obtain ⟨P,hP,hpi,w,rfl⟩ := exists_monic_irreducible_factor f h
    have hp : GFGSeries.Good P := ⟨hP,hpi⟩
    have hw := hP.of_mul_monic_left hf
    have hl : w.natDegree < (P*w).natDegree := by
      rw [hP.natDegree_mul hw]; have := hp.pos;omega
    have hi := ih w hl hw
    rw [sign_step hp hw,slice_step hp]
    by_cases hd : P ∣ w
    · simp [hd,hi]
    rw [ite_eq_right hd,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',Int.cast_sub,hi]
    simp [hd,hi]

theorem sliceZ_coeff (hf : f.Monic) (j : ℕ) :
    (signs f).coeff j = sliceZ j f := by
  apply Int.cast_injective (α:=ℝ)
  rw [signs_coeff hf,sliceZ_cast]

theorem sliceZ_series [DecidableEq F] (hf : f.Monic) (ha : a ∈ distinct f) (j : ℕ) :
    (lambdaPoly f a).coeff (j+1) - (lambdaPoly f a).coeff j = sliceZ (j+1) f := by
  have he : signs f = (1-X)*lambdaPoly f a := by
    rw [signs,← distinct_support hf,← Finset.mul_prod_erase _ _ ha,lambdaPoly,← mul_assoc,
      mul_comm (1-X),geom_sum_mul_neg]
  rw [← sliceZ_coeff hf,he,sub_mul,one_mul,coeff_sub,coeff_X_mul]

variable [Fact p.Prime] [Fintype J]

theorem sub_cap {T U : ℕ → ℂ_[p]} {a b : ℝ} (ha : 1 ≤ a)
    (h : realCap T a b) (h' : realCap U a b) : realCap (fun s => T s - U s) a (2*b) := by
  let S := fun i : Bool => if i then T else fun s => (-1:ℂ_[p])^1 * U s
  have he (i) (_ : i ∈ univ) : realCap (S i) a b := by
    cases i
    · exact h'.sign 1
    exact h
  have hs := realCap.sum _ _ (fun _ => b) ha he
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at hs
  apply hs.congr
  intro s _
  simp [S,sub_eq_add_neg]

def sliceTrace (j : ℕ) (U : LocalSystem p d J k) (s : ℕ) :=
  ∑ t : J → FExt p d s, (PowerSeries.coeff (j+1) (U.series t) -
    PowerSeries.coeff j (U.series t))

theorem sliceTrace_cap [NeZero d] (U : LocalSystem p d J k)
    (h : k ≤ n) (hj : j+1 ≤ n) :
    realCap (sliceTrace j U) (((p:ℝ)^(7*(n:ℝ)/12))^d) (traceCost (Fintype.card J) n) := by
  let a := (n+1:ℝ) * Frame.allowance J n (U.positive.bound * U.negative.bound)
  have h₁ : 0 < U.positive.bound := U.positive.bound_pos
  have h₂ : 0 < U.negative.bound := U.negative.bound_pos
  have hz {r} (hr : r ≤ n) : realCap (fun s => ∑ t : J → FExt p d s,
      PowerSeries.coeff r (U.series t)) (((p:ℝ)^(7*(n:ℝ)/12))^d) a := by
    refine (single_coeff_cap U.positive U.negative hr).mono ?_
    unfold a Frame.allowance
    gcongr
  have he := sub_cap (Frame.radius_one p n d) (hz hj) (hz (r:=j) (by omega))
  refine (he.congr (U:=sliceTrace j U) (fun s _ => by rw [sliceTrace,sum_sub_distrib])).mono ?_
  have hb := U.estimate.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) h) (by norm_num))
  unfold traceCost a Frame.allowance
  rw [mul_left_comm 2 ((n:ℝ)+1),mul_left_comm 2 ((2:ℝ)*2^Fintype.card J*_),
    mul_left_comm 2 ((4:ℝ)^n)]
  gcongr _ * (_ * (_ * ?_))
  linarith [pow_pos (by norm_num : (0:ℝ)<2) n]

def sliceTotal (j : ℕ) (f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X])
    (s : ℕ) : ℤ := ∑ t : J → FExt p d s, sliceZ j (f s t)

theorem sliceTotal_cap [NeZero d] {Y : Family p d J k}
    {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hk : k ≤ n) (hj : j+1 ≤ n) :
    capped (fun s => (sliceTotal (j+1) f s:ℂ_[p])) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      ((((p:ℝ)^(7*(n:ℝ)/12))^d)^⌊traceCost (Fintype.card J) n⌋₊) := by
  choose U hU using Y.system
  apply realCap.limit (Frame.radius_one p n d) (fun i => sliceTrace_cap (U i) hk hj)
  intro s hs
  unfold sliceTrace sliceTotal
  rw [Int.cast_sum]
  refine tendsto_finsetSum _ fun t _ => ?_
  obtain ⟨hf,he,hw⟩ := hY.2 s hs t
  obtain ⟨a,ha⟩ := distinct_ne hf (he.symm ▸ hY.1)
  have hz := zeta_limit (fun r => (U r).series_good (NeZero.pos d) hs Y (hU r) t)
    (localSeries_zeta p hf ha) (fun i hi => tendsto_const_nhds.sub (Y.approx_limit hw hf hi))
  rw [← sliceZ_series hf ha,Int.cast_sub]
  have ht := (hz (j+1)).sub (hz j)
  simp only [localSeries,PowerSeries.coeff_map,Polynomial.coeff_coe,Int.coe_castRingHom] at ht
  exact ht

theorem sliceTotal_arch [NeZero d]
    {Y : Family p d J k}
    {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hk : k ≤ n) (j : ℕ) (hq : (2:ℝ)^24 < (p:ℝ)^d) (hL : 2 * Fintype.card J ≤ n) (hs : 1 ≤ s) :
    |(sliceTotal j f s:ℝ)| ≤ ((archBase ((p:ℝ)^d)^n)^13)^s := by
  have hcard : (Fintype.card (J → FExt p d s) : ℝ) =
      (((p:ℝ)^d)^(Fintype.card J))^s := by
    rw [Fintype.card_fun,card_fqSubfield p d s (NeZero.pos d) hs,Nat.cast_pow,Nat.cast_pow,
      ← pow_mul,← pow_mul,← pow_mul]
    congr 1; ring
  have ha : 1 < archBase ((p:ℝ)^d) := lt_trans (by norm_num) (archBase_lb hq)
  have hp : 0 < (p:ℝ)^d := lt_trans (by norm_num) hq
  have he : archBase ((p:ℝ)^d) ^ 24 = (p:ℝ)^d := by
    rw [show 24 = 12*2 by decide,pow_mul,archBase_pow hp,Real.sq_sqrt hp.le]
  rw [sliceTotal,Int.cast_sum]
  simp_rw [sliceZ_cast]
  apply (abs_sum_card (by positivity : (0:ℝ) ≤ 2^k)
    (show ((univ : Finset (J → FExt p d s)).card:ℝ) ≤ Fintype.card (J → FExt p d s)
      by simp) _).trans
  · rw [hcard]
    have hh : (2:ℝ)^k ≤ (2^k:ℝ)^s :=
      le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (archBase_lb hq).le k) (by positivity)).trans ?_
    nth_rw 1 [← he]
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ ha.le (by omega)
  intro t _
  exact slice_cap ⟨(hY.2 s hs t).2.1,(hY.2 s hs t).1⟩ j

theorem sliceTotal_mass [NeZero d]
    {Y : Family p d J k}
    {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hn : 2 ≤ n)
    (hk : k ≤ n) (hj : j+1 ≤ n) (hL : 2*Fintype.card J ≤ n) (hq : (2:ℝ)^24 < (p:ℝ)^d)
    (ht : IntegralTrace (sliceTotal (j+1) f)) :
    expansion (fun s => (sliceTotal (j+1) f s:ℝ)) (signMass (Fintype.card J) n) := by
  have hs : 4 < archBase ((p:ℝ)^d)^n := by
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ < archBase ((p:ℝ)^d)^2 :=
        pow_lt_pow_left₀ (archBase_lb hq) (by norm_num) (by norm_num)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [archBase_lb hq]) hn
  have he : (archBase ((p:ℝ)^d)^n)^14 = ((p:ℝ)^(7*(n:ℝ)/12))^d := by
    change aptRadius _ n = _
    rw [aptRadius_eq (by positivity),← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm (d:ℝ)]
  apply quantitative_expansion (p:=p) ht hs (fun _ hi => sliceTotal_arch hY hk (j+1) hq hL hi)
  rw [he]
  exact sliceTotal_cap hY hk hj

end Label
end
end GFGStep
end

/- WeightedCover -/
section
open Finset Polynomial
open scoped Classical BigOperators Topology

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field E] [Fintype E]
variable {D f g N c z B Q P a b : F[X]} {j k l m n r t d s p A : ℕ}
variable {J I H : Type}

namespace Label

variable [Fintype J]

def coverWith {R : Type} [CommRing R] (A : I → MvPolynomial J R) (P : MvPolynomial J R) :
    Option I → MvPolynomial (Option J) R
  | none => MvPolynomial.X none ^ 2 - MvPolynomial.rename some P
  | some i => MvPolynomial.rename some (A i)

omit [Fintype F] in
theorem cover_count [DecidableEq K] (ι : F →+* K) (A : I → MvPolynomial J F)
    (P : MvPolynomial J F) (hK : ringChar K ≠ 2) :
    (Nat.card (solutionSet ι (coverWith A P)) : ℤ) =
      (∑ t : J → K, if ∀ i, MvPolynomial.eval₂Hom ι t (A i) = 0 then
        quadraticChar K (MvPolynomial.eval₂Hom ι t P) else 0) +
        (Nat.card (solutionSet ι A):ℤ) := by
  let e : (Option J → K) ≃ K × (J → K) := Equiv.piOptionEquivProd
  let f := fun z : K × (J → K) =>
    if (∀ i, MvPolynomial.eval₂Hom ι z.2 (A i) = 0) ∧
      z.1^2 = MvPolynomial.eval₂Hom ι z.2 P then (1:ℤ) else 0
  unfold solutionSet
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole,
    Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  have he (x : Option J → K) :
      (if (∀ i : Option I, MvPolynomial.eval₂Hom ι x (coverWith A P i) = 0)
        then (1:ℤ) else 0) = f (e x) := by
    simp [f,e,coverWith,MvPolynomial.eval₂_rename,sub_eq_zero,Function.comp_def,Option.forall,
      and_comm]
  rw [Fintype.sum_equiv e _ _ he,Fintype.sum_prod_type,Finset.sum_comm,
    ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : ∀ i, MvPolynomial.eval₂Hom ι t (A i) = 0
  · rw [ite_eq_left h,ite_eq_left h,← quadraticChar_card_sqrts hK]
    simp only [f,h,forall_true_iff,true_and,Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter,mem_univ,true_and, Set.mem_toFinset,Set.mem_ofPred_eq]
  simp only [f,h,false_and,ite_false,sum_const_zero,add_zero]

variable [Fact p.Prime]

theorem cover_integral (hd : 1 ≤ d) (ho : p ≠ 2)
    (A : I → MvPolynomial J (FExt p d 1)) (P : MvPolynomial J (FExt p d 1)) :
    IntegralTrace (fun s => ∑ t : J → FExt p d s,
      if ∀ i, MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t (A i) = 0 then
        quadraticChar (FExt p d s) (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t P) else 0) := by
  have h1 : IntegralTrace (geoCount (coverWith A P)) := integral_zeta (geo_orbits _ hd)
  have h2 : IntegralTrace (geoCount A) := integral_zeta (geo_orbits _ hd)
  refine (h1.sub h2).congr (fun s _ => ?_)
  have hc : ringChar (FExt p d s) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  rw [geoCount,geoCount,cover_count _ _ _ hc,add_sub_cancel_right]

def tuplePoly (F : Type) [Field F] (i : Fin j → I) :
    Polynomial (MvPolynomial I F) :=
  X^j + ∑ v : Fin j, Polynomial.monomial v.val (MvPolynomial.X (i v))

omit [Fintype F] [Fintype K] in
theorem tuple_map (i : Fin j → I) (ι : F →+* K) (z : I → K) :
    (tuplePoly F i).map (MvPolynomial.eval₂Hom ι z) = GFG.monicOf j (z ∘ i) := by
  simp only [tuplePoly,GFG.monicOf,GFG.polyOf,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_sum,Polynomial.map_monomial,MvPolynomial.eval₂Hom_X',
    Function.comp_def]

omit [Fintype F] [Fintype K] in
theorem tuple_delta (i : Fin j → I) (ι : F →+* K) (z : I → K) :
    MvPolynomial.eval₂Hom ι z (deltaPoly j (tuplePoly F i)) =
      delta (GFG.monicOf j (z ∘ i)) := by
  have hm := exists_monicOf.mp (show ∃ x, GFG.monicOf j x = GFG.monicOf j (z ∘ i) from ⟨_,rfl⟩)
  rw [deltaPoly_map _ _ (by rw [tuple_map];exact hm.monic)
    (by rw [tuple_map];exact hm.natDegree_eq),tuple_map]

omit [Fintype F] [Fintype K] in
theorem coefficient_eq (P : Polynomial (MvPolynomial I F)) (ι : F →+* K) (z : I → K) :
    (∀ i, MvPolynomial.eval₂Hom ι z (P.coeff i) = 0) ↔ P.map (MvPolynomial.eval₂Hom ι z) = 0 := by
  rw [AddMonoidAlgebra.ext_iff,Finsupp.ext_iff]
  simp only [coeff_map,Polynomial.coeff_zero]

theorem alt_integral {T : ℕ → ℤ} (h : IntegralTrace T) (j : ℕ) :
    IntegralTrace (fun s => (-1)^j * T s) := by
  rcases sq_eq_one_iff.mp (show ((-1:ℤ)^j)^2 = 1 by
      rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]) with e|e
  · simp only [e,one_mul];exact h
  · simp only [e,neg_one_mul];exact h.neg

theorem muZ_quadratic {f' : K[X]} [i : DecidableEq K] (hc : ringChar K ≠ 2) (hf : f'.Monic)
    (hj : f'.natDegree = j) :
    muZ f' = (-1:ℤ)^j * quadraticChar K (delta f') := by
  have hi : i = Classical.typeDecidableEq K := Subsingleton.elim _ _
  subst i
  apply Int.cast_injective (α:=ℝ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,muZ_cast]
  rw [pellet hc hf,hj];rfl

theorem cuts_integral {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hd : 1 ≤ d) (ho : p ≠ 2) (h : DefinedFamily f) (j l : ℕ) :
    IntegralTrace (fun s => ∑ t : J → FExt p d s, ∑ x : Fin j → FExt p d s,
      ∑ y : Fin l → FExt p d s, if GFG.monicOf j x * GFG.monicOf l y = f s t then
        muZ (GFG.monicOf j x) else 0) := by
  obtain ⟨Y,hY⟩ := h
  let T := J ⊕ (Fin j ⊕ Fin l)
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let i : J → T := Sum.inl
  let a : Fin j → T := Sum.inr ∘ Sum.inl
  let b : Fin l → T := Sum.inr ∘ Sum.inr
  let Y' := Y.map (MvPolynomial.rename i).toRingHom
  let X := tuplePoly (FExt p d 1) a
  let Z := tuplePoly (FExt p d 1) b
  let A := (X * Z - Y').coeff
  have ht := cover_integral hd ho (fun r : ℕ => A r) (deltaPoly j X)
  refine (alt_integral ht j).congr ?_
  intro s hs
  let K₀ := FExt p d s
  let ι := fqSubfieldIncl p d s
  let e : (T → K₀) ≃ (J → K₀) × (Fin j → K₀) × (Fin l → K₀) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  let W := fun z : (J → K₀) × (Fin j → K₀) × (Fin l → K₀) =>
    if GFG.monicOf j z.2.1 * GFG.monicOf l z.2.2 = f s z.1 then muZ (GFG.monicOf j z.2.1) else 0
  rw [show (∑ t : J → FExt p d s, ∑ x : Fin j → FExt p d s,
      ∑ y : Fin l → FExt p d s, if GFG.monicOf j x * GFG.monicOf l y = f s t then
        muZ (GFG.monicOf j x) else 0) = ∑ z, W z by
          simp only [W,Fintype.sum_prod_type];rfl,mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have hc : ringChar K₀ ≠ 2 := by rw [ringChar.eq _ p];exact ho
  have he : (MvPolynomial.eval₂Hom ι z).comp (MvPolynomial.rename i).toRingHom =
      MvPolynomial.eval₂Hom ι (z ∘ i) :=
    RingHom.ext (MvPolynomial.eval₂Hom_rename ι i z)
  have hy : Y'.map (MvPolynomial.eval₂Hom ι z) = f s (z ∘ i) := by
    unfold Y'
    rw [Polynomial.map_map,he,hY _ hs]
  have hm := exists_monicOf.mp (show ∃ x, GFG.monicOf j x = GFG.monicOf j (z ∘ a) from ⟨_,rfl⟩)
  change (-1:ℤ)^j * (if ∀ r, MvPolynomial.eval₂Hom ι z ((X*Z-Y').coeff r) = 0 then
      quadraticChar K₀ (MvPolynomial.eval₂Hom ι z (deltaPoly j X)) else 0) =
      if GFG.monicOf j (z ∘ a) * GFG.monicOf l (z ∘ b) = f s (z ∘ i) then
        muZ (GFG.monicOf j (z ∘ a)) else 0
  rw [coefficient_eq,Polynomial.map_sub,Polynomial.map_mul,hy,sub_eq_zero,tuple_map,tuple_map,
    tuple_delta,muZ_quadratic hc hm.monic hm.natDegree_eq,mul_ite,mul_zero]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end Label
end
end GFGStep
end

/- MixedSpectra -/
section
open Finset Polynomial
open scoped Classical BigOperators Topology

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field E] [Fintype E]
variable {D f g N c z B Q P a b : F[X]} {j k l m n r t d s p A : ℕ}
variable {J I H : Type}

namespace Label

variable [Fact p.Prime] [Fintype J]

theorem cuts_formula (hf : IsMonicOfDegree f (j+l)) :
    sliceZ j f = ∑ x : Fin j → F, ∑ y : Fin l → F,
      if GFG.monicOf j x * GFG.monicOf l y = f then muZ (GFG.monicOf j x) else 0 := by
  apply Int.cast_injective (α:=ℝ)
  rw [sliceZ_cast,slice_cuts hf,cuts,sum_filter,sum_product]
  simp only [GFG.M,sum_image (monicOf_inj _).injOn,Int.cast_sum,Int.cast_ite,Int.cast_zero,muZ_cast]

theorem sliceTotal_integral [NeZero d] (ho : p ≠ 2)
    {Y : Family p d J k} {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hf : DefinedFamily f) (hj : j ≤ k) :
    IntegralTrace (sliceTotal j f) := by
  refine (cuts_integral (NeZero.pos d) ho hf j (k-j)).congr ?_
  intro s hs
  unfold sliceTotal
  refine sum_congr rfl fun t _ => ?_
  have ht : IsMonicOfDegree (f s t) (j + (k-j)) :=
    ⟨(hY.2 s hs t).2.1.trans (Nat.add_sub_of_le hj).symm,(hY.2 s hs t).1⟩
  refine Eq.trans (cuts_formula (j:=j) (l:=k-j) ht) ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem sliceTotal_expansion [NeZero d] (ho : p ≠ 2)
    {Y : Family p d J k} {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hf : DefinedFamily f) (hn : 2 ≤ n)
    (hk : k ≤ n) (hj : 1 ≤ j) (hj' : j ≤ k) (hL : 2*Fintype.card J ≤ n)
    (hq : (2:ℝ)^24 < (p:ℝ)^d) :
    expansion (fun s => (sliceTotal j f s:ℝ)) (signMass (Fintype.card J) n) := by
  cases j with
  | zero => omega
  | succ j =>
    exact sliceTotal_mass hY hn hk (hj'.trans hk) hL hq
      (sliceTotal_integral ho hY hf hj')

end Label
end
end GFGStep
end
