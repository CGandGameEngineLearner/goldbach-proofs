import Mathlib
/- Spherical logarithmic products. Proof written with OpenAI GPT-6 via Codex. -/

section
namespace Edge

abbrev V := ℂ × ℂ
abbrev X := Fin 3 → ℝ

def det (x y:V) := x.1*y.2 - x.2*y.1
def normSq (x:V) := Complex.normSq x.1 + Complex.normSq x.2
def UnitV (x:V) := normSq x = 1
def ortho (x:V):V := (-star x.2,star x.1)
def project (x:V):X :=
  ![2*(x.1 * star x.2).re,2*(x.1 * star x.2).im,
    Complex.normSq x.1 - Complex.normSq x.2]
noncomputable def chord (x y:X) := Real.sqrt (∑ i,(x i-y i)^2)
def sphere (x:X) := (∑ i,x i*x i) = 1
noncomputable def cd (x y:V) := 2*‖det x y‖

theorem sphere_project {x:V} (hx:UnitV x):sphere (project x) := by
  unfold sphere
  calc
    _ = (normSq x)^2 := by
      simp [Fin.sum_univ_succ,project,normSq,Complex.normSq_apply]
      ring
    _ = 1 := by rw [show normSq x = 1 from hx,one_pow]

private theorem sq_chord_proj (x y:V) :
    (∑ i,(project x i - project y i)^2) =
      (2*‖det x y‖)^2 + (normSq x - normSq y)^2 := by
  rw [mul_pow,Complex.sq_norm]
  simp [Fin.sum_univ_succ,project,normSq,det,Complex.normSq_apply]
  ring

theorem chord_project {x y:V} (hx:UnitV x) (hy:UnitV y) :
    chord (project x) (project y) = cd x y := by
  unfold UnitV at hx hy
  unfold chord cd
  rw [sq_chord_proj,hx,hy]
  simp [Real.sqrt_sq (by positivity:0 ≤ 2*‖det x y‖)]

private theorem chord_dist (x y:X) :
    chord x y = dist (WithLp.toLp 2 x:EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) := by
  simp [chord,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]

theorem chord_triangle (x y z:X):chord x z ≤ chord x y + chord y z := by
  simp only [chord_dist]
  exact dist_triangle _ _ _

theorem cd_triangle {x y z:V} (hx:UnitV x) (hy:UnitV y) (hz:UnitV z) :
    cd x z ≤ cd x y + cd y z := by
  rw [← chord_project hx hy,← chord_project hy hz,← chord_project hx hz]
  exact chord_triangle _ _ _

theorem exists_project {y:X} (hy:sphere y):∃ x,UnitV x ∧ project x = y := by
  simp only [sphere,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at hy
  have hsq:y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ,sq,add_assoc] using hy
  by_cases ht:y 2 = -1
  · have h0:y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
    have h1:y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
    refine ⟨(0,1),by simp [UnitV,normSq],?_⟩
    funext i
    fin_cases i <;> simp [project,h0,h1,ht]
  have ht0: -1 ≤ y 2 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (1+y 2)]
  have ht':0 < (1+y 2)/2 := by linarith [ht0.lt_of_ne (Ne.symm ht)]
  let a := Real.sqrt ((1+y 2)/2)
  have ha:0 < a := Real.sqrt_pos.2 ht'
  have ha2:a^2 = (1+y 2)/2 := Real.sq_sqrt ht'.le
  let A:ℂ := ⟨a,0⟩
  let B:ℂ := ⟨y 0 / (2*a),- y 1 / (2*a)⟩
  have hA:Complex.normSq A = (1+y 2)/2 := by
    simpa [A,Complex.normSq_apply,sq] using ha2
  have hB:Complex.normSq B = (1-y 2)/2 := by
    simp only [B,Complex.normSq_apply]
    field_simp
    nlinarith [congrArg (fun t:ℝ => t*(1-y 2)) ha2]
  refine ⟨(A,B),?_,?_⟩
  · change Complex.normSq A + Complex.normSq B = 1
    rw [hA,hB]
    ring
  · funext i
    fin_cases i
    · change 2 * (A * star B).re = y 0
      simp [A,B]
      field_simp
    · change 2 * (A * star B).im = y 1
      simp [A,B]
      field_simp
    · change Complex.normSq A - Complex.normSq B = y 2
      rw [hA,hB]
      ring

def ip (x y:V):ℂ := star x.1 * y.1 + star x.2 * y.2

theorem normSq_det_add_normSq_ip {x y:V} (hx:UnitV x) (hy:UnitV y) :
    Complex.normSq (det x y) + Complex.normSq (ip x y) = 1 := by
  calc
    _ = normSq x * normSq y := by
      simp [det,ip,normSq,Complex.normSq_apply]
      ring
    _ = _ := by rw [show normSq x = 1 from hx,show normSq y = 1 from hy,mul_one]

theorem unit_ortho {x:V} (hx:UnitV x):UnitV (ortho x) := by
  simpa [UnitV,normSq,ortho,add_comm] using hx

theorem ip_self {x:V} (hx:UnitV x):ip x x = 1 := by
  apply Complex.ext
  · simpa [ip,UnitV,normSq,Complex.normSq_apply] using hx
  · simp [ip]
    ring

theorem det_ortho_self {x:V} (hx:UnitV x):det x (ortho x) = 1 := by
  rw [← ip_self hx]
  simp [ortho,ip,det]
  ring

theorem cd_comm (x y:V):cd x y = cd y x := by
  have h:det x y = -det y x := by unfold det; ring
  rw [cd,cd,h,norm_neg]

theorem cd_nonneg (x y:V):0 ≤ cd x y := by unfold cd; positivity

theorem cd_le_two {x y:V} (hx:UnitV x) (hy:UnitV y):cd x y ≤ 2 := by
  have h := normSq_det_add_normSq_ip hx hy
  have hle:‖det x y‖ ≤ 1 := by
    nlinarith [Complex.normSq_nonneg (ip x y),Complex.sq_norm (det x y)]
  unfold cd
  linarith

theorem chord_pos {x y:X} (hxy:x ≠ y):0 < chord x y := by
  rw [chord_dist,dist_pos]
  intro e
  exact hxy (congrArg (fun v:EuclideanSpace ℝ (Fin 3) => WithLp.ofLp v) e)

end Edge
end

section
open scoped ComplexConjugate Nat
open Finset
noncomputable section
namespace Edge

theorem avg_beta {i n:ℕ} (hi:i ≤ n) :
    (n.choose i:ℝ) * (∫ t:ℝ in 0..1,t^i * (1-t)^(n-i)) = 1 / (n+1:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast]
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s:=(i:ℂ)+1) (t:= ((n-i:ℕ):ℂ) + 1) (by simp; positivity) (by simp; positivity)
  have e:(i:ℂ)+1+(((n-i:ℕ):ℂ)+1) = ((n+1:ℕ):ℂ)+1 := by rw [Nat.cast_sub hi];push_cast;ring
  rw [e,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial,Complex.betaIntegral] at h
  simp only [add_sub_cancel_right,Complex.cpow_natCast] at h
  have hf:(n.choose i:ℂ) * (i.factorial:ℂ) * ((n-i).factorial:ℂ) = (n.factorial:ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n:(n:ℂ)+1 ≠ 0)).2
  apply mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n:(n.factorial:ℂ) ≠ 0)
  linear_combination (n.choose i:ℂ) * -h + hf

theorem avg_char {M:ℕ} {z:ℂ} (hz:IsPrimitiveRoot z M) {i j:ℕ}
    (hi:i < M) (hj:j < M) :
    ∑ r ∈ range M,(z^r)^i * conj ((z^r)^j) = if i = j then (M:ℂ) else 0 := by
  have un := hz.norm'_eq_one (by omega)
  have n0:z ≠ 0 := norm_ne_zero_iff.mp (by rw [un]; exact one_ne_zero)
  simp_rw [← pow_mul,mul_comm _ i,mul_comm _ j,pow_mul,map_pow,← Complex.inv_eq_conj un,inv_pow,
    ← div_eq_mul_inv,← div_pow]
  split
  next h => simp [h,div_self (pow_ne_zero j n0)]
  next h =>
    apply (mul_eq_zero.mp ((geom_sum_mul (z^i / z^j) M).trans (by
      rw [div_pow,← pow_mul,← pow_mul,mul_comm i M,mul_comm j M,pow_mul,pow_mul,hz.pow_eq_one]
      simp))).resolve_right
    exact sub_ne_zero.mpr (fun he => h (hz.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero j n0)).mp he)))

theorem avg_sq {M k:ℕ} {z:ℂ} (hz:IsPrimitiveRoot z M) (hk:k < M) (c:ℕ → ℂ) :
    (∑ r ∈ range M,Complex.normSq (∑ i ∈ range (k+1),c i * (z^r)^i)) =
      (M:ℝ) * ∑ i ∈ range (k+1),Complex.normSq (c i) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.mul_conj,Complex.ofReal_mul,Complex.ofReal_natCast,
    map_sum,map_mul,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · have h (r:ℕ):c i * (z^r)^i * (conj (c i) * conj ((z^r)^i)) =
        c i * conj (c i) * ((z^r)^i * conj ((z^r)^i)) := by ring
    simp_rw [h]
    rw [← mul_sum,avg_char hz (by simp at hi;omega) (by simp at hi;omega),ite_eq_left rfl,mul_comm]
  · intro j hj ne
    have h (r:ℕ):c i * (z^r)^i * (conj (c j) * conj ((z^r)^j)) =
        c i * conj (c j) * ((z^r)^i * conj ((z^r)^j)) := by ring
    simp_rw [h]
    rw [← mul_sum,avg_char hz (by simp at hi; omega) (by simp at hj;omega),ite_eq_right (Ne.symm ne),mul_zero]

theorem avg_binom {M k:ℕ} {z:ℂ} (hz:IsPrimitiveRoot z M) (hk:k < M) (a b:ℂ) :
    (∑ r ∈ range M,Complex.normSq (a*z^r+b)^k) =
    (M:ℝ) * ∑ i ∈ range (k+1),Complex.normSq a ^ i * Complex.normSq b ^ (k-i) *
      (k.choose i:ℝ)^2 := by
  let c := fun i:ℕ => a^i * b^(k-i) * (k.choose i:ℂ)
  have h (r:ℕ):(a*z^r + b)^k = ∑ i ∈ range (k+1),c i * (z^r)^i := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    dsimp [c]
    ring
  simp_rw [← map_pow Complex.normSq,h,avg_sq hz hk]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [c,map_mul,map_pow,Complex.normSq_eq_norm_sq,Complex.norm_natCast]

def testV (z:ℂ) (r:ℕ) (t:ℝ):V := (↑(Real.sqrt t) * z^r,↑(Real.sqrt (1-t)))

theorem testV_unit {M:ℕ} {z:ℂ} (hz:IsPrimitiveRoot z M) (hM:0 < M) (r:ℕ)
    {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1):UnitV (testV z r t) := by
  simp only [UnitV,normSq,testV,map_mul,map_pow,Complex.normSq_ofReal,Real.mul_self_sqrt ht.1,
    Real.mul_self_sqrt (sub_nonneg.mpr ht.2),show Complex.normSq z = 1 by rw [Complex.normSq_eq_norm_sq,hz.norm'_eq_one hM.ne',one_pow],
    one_pow,mul_one]
  ring

theorem avg_moment {M k:ℕ} {z:ℂ} (hz:IsPrimitiveRoot z M) (hk:k < M)
    {x:V} (hx:UnitV x) :
    (∫ t:ℝ in 0..1,(∑ r ∈ range M,Complex.normSq (det (testV z r t) x)^k)) =
      (M:ℝ) / (k+1:ℝ) := by
  let c := fun i:ℕ => Complex.normSq x.2 ^ i * Complex.normSq x.1 ^ (k-i) * (k.choose i:ℝ)
  let f := fun i:ℕ => fun t:ℝ => (c i * (k.choose i:ℝ)) * (t^i*(1-t)^(k-i))
  have h (t:ℝ) (ht:t ∈ Set.Icc (0:ℝ) 1) :
      (∑ r ∈ range M,Complex.normSq (det (testV z r t) x)^k) =
        (M:ℝ) * (∑ i ∈ range (k+1),f i t) := by
    have E (r:ℕ):det (testV z r t) x =
        (↑(Real.sqrt t)*x.2)*z^r + -(↑(Real.sqrt (1-t))*x.1) := by
      simp only [det,testV]; ring
    simp_rw [E,avg_binom hz hk]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [c,f,map_mul,Complex.normSq_neg,Complex.normSq_ofReal,Real.mul_self_sqrt ht.1,
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2),mul_pow]
    ring
  rw [intervalIntegral.integral_congr (f := fun t:ℝ =>
       ∑ r ∈ range M,Complex.normSq (det (testV z r t) x)^k)
        (g := fun t => (M:ℝ) * (∑ i ∈ range (k+1),f i t)) (by
         rw [Set.uIcc_of_le zero_le_one]; exact fun t ht => h t ht),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f:=f)
        (fun i _ => (by unfold f;fun_prop:Continuous (f i)).intervalIntegrable _ _)]
  have ec:(∑ i ∈ range (k+1),c i) = 1 := by
    dsimp [c]
    rw [← add_pow,add_comm,show Complex.normSq x.1 + Complex.normSq x.2 = 1 from hx,one_pow]
  have ei (i:ℕ) (hi:i ∈ range (k+1)):(∫ t in (0:ℝ)..1,f i t) = c i * (1/(k+1:ℝ)) := by
    unfold f
    rw [intervalIntegral.integral_const_mul,mul_assoc,avg_beta (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [sum_congr rfl ei,← sum_mul,ec,one_mul,mul_one_div]

end Edge
end
end

section
open Finset
noncomputable section
namespace Edge

def rot (M:ℕ):ℂ := Complex.exp (2*↑Real.pi*Complex.I / (M:ℂ))

def mean (M:ℕ) (f:V → ℝ):ℝ :=
  (∫ t:ℝ in 0..1,(∑ r ∈ range M,f (testV (rot M) r t))) / M

theorem cont_test (z:ℂ) (r:ℕ):Continuous (testV z r) := by
  unfold testV
  fun_prop

theorem cont_ring (M:ℕ) {f:V → ℝ} (hf:Continuous f) :
    Continuous (fun t => ∑ r ∈ range M,f (testV (rot M) r t)) := by
  exact continuous_finsetSum _ fun i _ => hf.comp (cont_test _ i)

theorem mean_mono {M:ℕ} (hM:0 < M) {f g:V → ℝ}
    (hf:Continuous f) (hg:Continuous g) (hle:∀ x,UnitV x → f x ≤ g x) :
    mean M f ≤ mean M g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((cont_ring M hf).intervalIntegrable _ _) ((cont_ring M hg).intervalIntegrable _ _) ?_
  exact fun _ ht => sum_le_sum fun r _ =>
    hle _ (testV_unit (Complex.isPrimitiveRoot_exp M hM.ne') hM r ht)

theorem mean_sum {ι:Type*} (M:ℕ) (s:Finset ι) (f:ι → V → ℝ)
    (hf:∀ i ∈ s,Continuous (f i)) :
    mean M (fun y => ∑ i ∈ s,f i y) = ∑ i ∈ s,mean M (f i) := by
  unfold mean
  rw [← Finset.sum_div,← intervalIntegral.integral_finsetSum (f:=fun i t =>
      ∑ r ∈ range M,f i (testV (rot M) r t)) (fun i hi =>
      (cont_ring M (hf i hi)).intervalIntegrable _ _)]
  simp_rw [sum_comm (s:=range M) (t:=s)]

theorem mean_const {M:ℕ} (hM:0 < M) (b:ℝ):mean M (fun _ => b) = b := by
  simp [mean,intervalIntegral.integral_const,mul_div_cancel_left₀,hM.ne']

theorem mean_mul (M:ℕ) (c:ℝ) (f:V → ℝ) :
    mean M (fun x => c*f x) = c*mean M f := by
  simp only [mean,← mul_sum,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem mean_moment {M k:ℕ} (hk:k < M) {x:V} (hx:UnitV x) :
    mean M (fun v => Complex.normSq (det v x)^k) = 1 / (k+1:ℝ) := by
  have hM:0 < M := by omega
  have h:(M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold mean rot
  rw [avg_moment (Complex.isPrimitiveRoot_exp M hM.ne') hk hx]
  field_simp

theorem mean_ip {M k:ℕ} (hk:k < M) {x:V} (hx:UnitV x) :
    mean M (fun v => Complex.normSq (ip x v)^k) = 1 / (k+1:ℝ) := by
  have he (v:V):det v (ortho x) = ip x v := by
    simp only [det,ortho,ip];ring
  simpa only [he] using mean_moment hk (unit_ortho hx)

theorem cont_ip (x:V):Continuous (ip x) := by unfold ip; fun_prop
theorem cont_dual (x:V):Continuous (fun v => Complex.normSq (ip x v)) :=
  Complex.continuous_normSq.comp (cont_ip x)

end Edge
end
end

section
open Finset Real Filter Topology
noncomputable section
namespace Edge

def T (k:ℕ) (u:ℝ):ℝ := ∑ j ∈ range k,u^(j+1)/((j:ℝ)+1)

theorem T_nonneg (k:ℕ) {u:ℝ} (h:0 ≤ u):0 ≤ T k u :=
  sum_nonneg fun i _ => by positivity

theorem T_inc (k:ℕ) {u:ℝ} (h:0 ≤ u):T k u ≤ T (k+1) u := by
  unfold T; rw [sum_range_succ]; exact le_add_of_nonneg_right (by positivity)

theorem T_one (k:ℕ):T k 1 = harmonic k := by
  simp [T,harmonic,one_div]

theorem T_upper (k:ℕ) {u:ℝ} (h:0 ≤ u) (h1:u ≤ 1):T k u ≤ 1 + log k := by
  refine le_trans (b := T k 1) ?_ (by rw [T_one]; exact harmonic_le_one_add_log k)
  unfold T
  exact sum_le_sum fun i _ => by gcongr

theorem T_log (k:ℕ) {u:ℝ} (h:0 ≤ u) (h1:u < 1):T k u ≤ -log (1-u) := by
  have a := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h]:|u| < 1)
  rw [← a.tsum_eq]
  exact a.summable.sum_le_tsum (range k) (fun _ _ => by positivity)

theorem T_tail (k:ℕ) {u:ℝ} (h:0 ≤ u) (h1:u < 1) :
    -log (1-u) ≤ T k u + 1 / (((k:ℝ)+1)*(1-u)) := by
  have a := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h]:|u| < 1)
  rw [← a.tsum_eq,← a.summable.sum_add_tsum_nat_add k]
  apply add_le_add (le_refl _)
  have b := (hasSum_geometric_of_lt_one h h1).mul_left (1/((k:ℝ)+1))
  rw [show 1 / (((k:ℝ)+1)*(1-u)) = 1 / ((k:ℝ)+1)*(1-u)⁻¹ by rw [one_div,one_div,mul_inv],← b.tsum_eq]
  refine ((summable_nat_add_iff k).2 a.summable).tsum_le_tsum ?_ b.summable
  intro i
  rw [div_mul_eq_mul_div,one_mul]
  apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one h h1.le (show i ≤ i+k+1 by omega)) (by positivity)
  simp

def pot {n:ℕ} (x:Fin n → V) (k:ℕ) (v:V):ℝ :=
  ∑ i,T k (Complex.normSq (ip (x i) v))

theorem cont_pot {n:ℕ} (x:Fin n → V) (k:ℕ):Continuous (pot x k) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun _j _ =>
    ((cont_dual (x i)).pow _).div_const _

theorem mean_T {x:V} (hx:UnitV x) (k:ℕ) :
    mean (k+1) (fun v => T k (Complex.normSq (ip x v))) = 1 - 1/((k:ℝ)+1) := by
  let f := fun (i:ℕ) (v:V) => (1 / ((i:ℝ)+1)) * Complex.normSq (ip x v)^(i+1)
  have he:(fun v => T k (Complex.normSq (ip x v))) =
      (fun v => ∑ i ∈ range k,f i v) := by
    ext v; simp only [T,f,div_mul_eq_mul_div,one_mul]
  rw [he,mean_sum (k+1) (range k) f (fun i _ => continuous_const.mul ((cont_dual x).pow (i+1)))]
  let g (i:ℕ) := 1 / ((i:ℝ)+1)
  have eg (i:ℕ) (hi:i ∈ range k):mean (k+1) (f i) = g i - g (i+1) := by
    unfold f g
    rw [mean_mul,mean_ip (Nat.succ_lt_succ (mem_range.mp hi)) hx]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl eg,sum_range_sub']
  simp [g]

theorem mean_pot {n:ℕ} {x:Fin n → V} (hx:∀ i,UnitV (x i)) (k:ℕ) :
    mean (k+1) (pot x k) = (n:ℝ)*(1-1/((k:ℝ)+1)) := by
  let f := fun (i:Fin n) (v:V) => T k (Complex.normSq (ip (x i) v))
  change mean (k+1) (fun v => ∑ i,f i v) = _
  have hf (i):Continuous (f i) := continuous_finsetSum _ fun _j _ =>
    ((cont_dual (x i)).pow _).div_const _
  rw [mean_sum _ _ _ (fun i _ => hf i)]
  have ef (i):mean (k+1) (f i) = 1-1/((k:ℝ)+1) := mean_T (hx i) k
  simp [ef];ring

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset Polynomial

def lag {n:ℕ} (x:Fin n → V) (i:Fin n) (w:V):ℂ :=
  ∏ j ∈ Finset.univ.erase i,det w (x j) / det (x i) (x j)

private def intScale (c:ℂ) (y:V):ℂ := y.1 + c * y.2

private def intCoord (c:ℂ) (y:V):ℂ := y.2 / intScale c y

private theorem intScale_nz {c:ℂ} {v:V} (hv:v ≠ 0) (hc: -v.1 / v.2 ≠ c) :
    intScale c v ≠ 0 := by
  unfold intScale
  intro h
  by_cases h2:v.2 = 0
  · exact hv (Prod.ext (by simpa [h2] using h) h2)
  · exact hc ((div_eq_iff h2).2 (by linear_combination -h))

private theorem intCoord_sub {c:ℂ} {v w:V}
    (hv:intScale c v ≠ 0) (hw:intScale c w ≠ 0) :
    intCoord c v - intCoord c w = -det v w / (intScale c v * intScale c w) := by
  unfold intCoord
  field_simp
  unfold intScale det
  ring

private theorem intCoord_lag {c:ℂ} {v w z:V}
    (hv:intScale c v ≠ 0) (hw:intScale c w ≠ 0) (hz:intScale c z ≠ 0)
    (hd:det v z ≠ 0) :
    (intCoord c w - intCoord c z) / (intCoord c v - intCoord c z) =
    (intScale c v / intScale c w) * (det w z / det v z) := by
  rw [intCoord_sub hw hz,intCoord_sub hv hz]
  field_simp

private theorem intCoord_linear {c:ℂ} {v:V} (h:intScale c v ≠ 0)
    (u:V →ₗ[ℂ] ℂ) :
    u (1,0) + u (-c,1) * intCoord c v = u v / intScale c v := by
  have heq:v = intScale c v • ((1,0):V) + v.2 • ((-c,1):V) := by
    apply Prod.ext <;> simp [intScale]
    ring
  have hu := congrArg u heq
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hu
  rw [hu]
  unfold intCoord
  field_simp

private theorem intPoly_eval {n:ℕ} (hn:2 ≤ n) (z:Fin n → ℂ)
    (hz:Function.Injective z) (a b w:ℂ) :
    (a + b*w)^(n-1) =
    ∑ i,(a + b*z i)^(n-1) * ∏ j ∈ univ.erase i,(w-z j)/(z i-z j) := by
  let p := C a + C b * Polynomial.X
  have hp:p.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd:(p^(n-1)).degree < ↑(univ:Finset (Fin n)).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [natDegree_pow,card_univ,Fintype.card_fin]
    norm_cast
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (by omega)
  have he := congrArg (Polynomial.eval w)
    (Lagrange.eq_interpolate (hz.injOn (s := (univ:Finset (Fin n)))) hd)
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,p,Polynomial.eval_add,Polynomial.eval_X,
    Lagrange.basis,Polynomial.eval_prod,Lagrange.basisDivisor,Polynomial.eval_sub] at he
  simpa only [div_eq_mul_inv,mul_comm] using he

private theorem intPoly_scaled {a b c d:ℂ} (hb:b ≠ 0) (hc:c ≠ 0) (k:ℕ) :
    c^k * ((a / b)^k * ((b / c)^k * d)) = a^k * d := by
  rw [div_pow,div_pow]
  field_simp

/-- Projective interpolation of a power of a linear form at distinct spinor lines. -/
theorem lag_interp {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (u:V →ₗ[ℂ] ℂ) (w:V) :
    (u w)^(n-1) = ∑ i,(u (x i))^(n-1) * lag x i w := by
  by_cases hw:w = 0
  · rw [hw,map_zero,zero_pow (by omega:n-1 ≠ 0)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hpos:0 < (univ.erase i).card := by simp; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    rw [lag,Finset.prod_eq_zero hj (by simp [det]),mul_zero]
  obtain ⟨c,hc⟩ := ((Set.finite_range fun i => -(x i).1 / (x i).2).insert
    (-w.1 / w.2)).exists_notMem
  have hw':intScale c w ≠ 0 :=
    intScale_nz hw fun he => hc (Or.inl he.symm)
  have hx' (i:Fin n):intScale c (x i) ≠ 0 := by
    apply intScale_nz
    · intro he
      have hi := hx i
      simp [UnitV,normSq,he] at hi
    · exact fun he => hc (Or.inr ⟨i,he⟩)
  let z:Fin n → ℂ := fun i => intCoord c (x i)
  have hz:Function.Injective z := by
    intro i j he
    by_contra hij
    have h := sub_eq_zero.mpr he
    unfold z at h
    rw [intCoord_sub (hx' i) (hx' j)] at h
    exact (div_ne_zero (neg_ne_zero.mpr (hs i j hij)) (mul_ne_zero (hx' i) (hx' j))) h
  have he := intPoly_eval hn z hz (u (1,0)) (u (-c,1)) (intCoord c w)
  rw [intCoord_linear hw' u,div_pow,div_eq_iff (pow_ne_zero _ hw')] at he
  rw [he,mul_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hfac:(∏ j ∈ univ.erase i,(intCoord c w-z j)/(z i-z j)) =
      (intScale c (x i)/intScale c w)^(n-1) * lag x i w := by
    calc
      _ = ∏ j ∈ univ.erase i,(intScale c (x i)/intScale c w) *
          (det w (x j) / det (x i) (x j)) := by
        exact Finset.prod_congr rfl fun j hj =>
          intCoord_lag (hx' i) hw' (hx' j) (hs i j (Finset.mem_erase.mp hj).1.symm)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]; simp [lag]
  rw [hfac,show z i = intCoord c (x i) from rfl,intCoord_linear (hx' i) u]
  exact intPoly_scaled (hx' i) hw' _

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

theorem normSq_smul (a:ℂ) (v:V):normSq (a • v) = ‖a‖^2 * normSq v := by
  simp [normSq,Complex.sq_norm,mul_add]

theorem normSq_axis {v:V} (hv:UnitV v) (a b:ℂ) :
    normSq (a • v + b • ortho v) = ‖a‖^2 + ‖b‖^2 := by
  calc
    _ = (‖a‖^2 + ‖b‖^2) * normSq v := by
      simp [normSq,ortho,Complex.sq_norm,Complex.normSq_apply]
      ring
    _ = _ := by rw [show normSq v = 1 from hv,mul_one]

theorem axis_decomp {v:V} (hv:UnitV v) (w:V) :
    ip v w • v + det v w • ortho v = w := by
  calc
    _ = ip v v • w := by
      apply Prod.ext <;> simp [ip,ortho,det] <;> ring
    _ = w := by rw [ip_self hv,one_smul]

theorem lag_smul {n:ℕ} (x:Fin n → V) (i:Fin n) (a:ℂ) (v:V) :
    lag x i (a • v) = a^(n-1) * lag x i v := by
  have h (w:V):det (a • v) w = a * det v w := by simp [det]; ring
  simp_rw [lag,h,mul_div_assoc,Finset.prod_mul_distrib,Finset.prod_const]
  simp

theorem lag_norm_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n) (w:V) :
    ‖lag x i w‖ ≤ (Real.sqrt (normSq w))^(n-1) := by
  have h0:0 ≤ normSq w := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rcases h0.eq_or_lt with he|he
  · have w0:w = 0 := by
      have h1 := Complex.normSq_nonneg w.1
      have h2 := Complex.normSq_nonneg w.2
      unfold normSq at he
      apply Prod.ext <;> apply Complex.normSq_eq_zero.mp <;> linarith
    have hh := lag_smul x i 0 w
    rw [zero_smul,zero_pow (by omega:n-1 ≠ 0),zero_mul] at hh
    rw [w0,hh,norm_zero]
    positivity
  let r := Real.sqrt (normSq w)
  have hr:0 < r := Real.sqrt_pos.mpr he
  have hnrm:‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hu:UnitV ((r:ℂ)⁻¹ • w) := by
    unfold UnitV
    rw [normSq_smul,norm_inv,hnrm,inv_pow,show r^2 = normSq w from Real.sq_sqrt he.le]
    exact inv_mul_cancel₀ he.ne'
  have b := hl i _ hu
  rw [lag_smul,norm_mul,norm_pow,norm_inv,hnrm,inv_pow,inv_mul_le_iff₀
    (pow_pos hr _),mul_one] at b
  exact b

private theorem diff_lag_line {n:ℕ} (x:Fin n → V) (i:Fin n) (v:V) (a:ℂ) :
    Differentiable ℂ (fun z:ℂ => lag x i (a • v + z • ortho v)) := by
  unfold lag
  refine Differentiable.fun_finsetProd ?_
  intro j _
  simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  fun_prop

private theorem sqrt_pow_bound {n:ℕ} (hn:2 ≤ n) :
    (Real.sqrt (1 + (n:ℝ)⁻¹))^(n-1) ≤ 2 := by
  have ht:(1 + (n:ℝ)⁻¹)^(n-1) ≤ 3 :=
    (pow_le_pow_right₀ (by simp:1 ≤ 1 + (n:ℝ)⁻¹) (Nat.sub_le n 1)).trans
      (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le)
  have hb:((Real.sqrt (1 + (n:ℝ)⁻¹))^(n-1))^2 ≤ 3 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
    exact ht
  nlinarith

private theorem axis_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n)
    {v:V} (hv:UnitV v) {a z:ℂ} {p:ℝ} (hp:0 ≤ p) (ha:‖a‖ ≤ p)
    (hz:‖z‖ ≤ p / Real.sqrt n) :
    ‖lag x i (a • v + z • ortho v)‖ ≤ 2 * p^(n-1) := by
  have hsq:‖a‖^2 + ‖z‖^2 ≤ p^2 * (1 + (n:ℝ)⁻¹) := by
    calc
      _ ≤ p^2 + (p / Real.sqrt n)^2 := by gcongr
      _ = _ := by rw [div_pow,Real.sq_sqrt (by positivity)]; ring
  have hs:Real.sqrt (‖a‖^2 + ‖z‖^2) ≤ p * Real.sqrt (1 + (n:ℝ)⁻¹) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,hsq⟩
  apply (lag_norm_bound hn x hl i _).trans
  rw [normSq_axis hv]
  calc
    _ ≤ (p * Real.sqrt (1 + (n:ℝ)⁻¹))^(n-1) := by gcongr
    _ = p^(n-1) * (Real.sqrt (1 + (n:ℝ)⁻¹))^(n-1) := mul_pow _ _ _
    _ ≤ _ := by rw [mul_comm 2]; gcongr; exact sqrt_pow_bound hn

theorem lag_local {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n)
    {v:V} (hv:UnitV v) (a b:ℂ) :
    ‖lag x i (a • v + b • ortho v) - a^(n-1) * lag x i v‖ ≤
      3 * Real.sqrt n * ‖b‖ * (Real.sqrt (‖a‖^2 + ‖b‖^2))^(n-2) := by
  let p := Real.sqrt (‖a‖^2 + ‖b‖^2)
  let f:ℂ → ℂ := fun z => lag x i (a • v + z • ortho v)
  have rpos:0 < Real.sqrt (n:ℝ) := by positivity
  have hp:0 ≤ p := Real.sqrt_nonneg _
  have ha:‖a‖ ≤ p := by
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_right (sq_nonneg _)
  have f0:f 0 = a^(n-1) * lag x i v := by simp [f,lag_smul]
  have f0le:‖f 0‖ ≤ p^(n-1) := by
    rw [f0,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hl _ _ hv)).trans
      (pow_le_pow_left₀ (norm_nonneg _) ha _)
  rw [← f0,← dist_eq_norm_sub]
  change dist (f b) (f 0) ≤ 3 * Real.sqrt (n:ℝ) * ‖b‖ * p^(n-2)
  have he:n-1 = n-2+1 := by omega
  by_cases small:‖b‖ < p / Real.sqrt (n:ℝ)
  · have pp:0 < p := (div_pos_iff_of_pos_right rpos).mp
      (lt_of_le_of_lt (norm_nonneg _) small)
    have maps:Set.MapsTo f (Metric.ball 0 (p / Real.sqrt n))
        (Metric.closedBall (f 0) (3 * p^(n-1))) := by
      intro z hz
      rw [Metric.mem_closedBall,dist_eq_norm_sub]
      apply (norm_sub_le _ _).trans
      have hz':‖f z‖ ≤ 2 * p^(n-1) :=
        axis_bound hn x hl i hv hp ha (mem_ball_zero_iff.mp hz).le
      linarith
    have dif:Differentiable ℂ f := diff_lag_line x i v a
    apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball dif.differentiableOn maps
      (mem_ball_zero_iff.mpr small)).trans
    rw [dist_zero_right,he,pow_succ]
    apply le_of_eq
    field_simp
  · have bf:‖f b‖ ≤ p^(n-1) := by
      simpa only [normSq_axis hv] using lag_norm_bound hn x hl i (a • v + b • ortho v)
    have big:p ≤ Real.sqrt (n:ℝ) * ‖b‖ := by
      rw [mul_comm]
      exact (div_le_iff₀ rpos).mp (le_of_not_gt small)
    rw [dist_eq_norm_sub]
    apply (norm_sub_le _ _).trans
    calc
      _ ≤ 3 * p^(n-1) := by linarith [show 0 ≤ p^(n-1) by positivity]
      _ = 3 * p * p^(n-2) := by rw [he,pow_succ]; ring
      _ ≤ 3 * (Real.sqrt (n:ℝ) * ‖b‖) * p^(n-2) := by gcongr
      _ = _ := by ring

theorem lag_local_unit {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n)
    {v w:V} (hv:UnitV v) (hw:UnitV w) :
    ‖lag x i w - (ip v w)^(n-1) * lag x i v‖ ≤
      3 * Real.sqrt n * ‖det v w‖ := by
  have h := lag_local hn x hl i hv (ip v w) (det v w)
  have hu:‖ip v w‖^2 + ‖det v w‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.sq_norm,add_comm]
    exact normSq_det_add_normSq_ip hv hw
  rwa [axis_decomp hv,hu,Real.sqrt_one,one_pow,mul_one] at h

theorem lag_at_other {n:ℕ} (x:Fin n → V) {i j:Fin n} (h:i ≠ j) :
    lag x i (x j) = 0 := by
  unfold lag
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩) (by simp [det,mul_comm])

theorem lag_at_self {n:ℕ} (x:Fin n → V)
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (i:Fin n) :
    lag x i (x i) = 1 := by
  exact Finset.prod_eq_one fun j hj => div_self (hs i j (Finset.mem_erase.mp hj).1.symm)

theorem lag_sep {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i)) (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i j:Fin n) (h:i ≠ j) :
    1 ≤ 3 * Real.sqrt n * ‖det (x i) (x j)‖ := by
  have b := lag_local_unit hn x hl j (hx i) (hx j)
  rwa [lag_at_self x hs,lag_at_other x h.symm,mul_zero,sub_zero,norm_one] at b

end Edge
end
end

section
open Finset Real Filter Topology
noncomputable section
namespace Edge

def prodAway {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V):ℝ :=
  ∏ j ∈ univ.erase i,cd z (x j)

def totalProd {n:ℕ} (x:Fin n → V) (z:V):ℝ := ∏ j,cd z (x j)

def expected (n:ℕ):ℝ := exp (-(n:ℝ)*(1/2-log 2))

theorem expected_pos (n:ℕ):0 < expected n := exp_pos _

theorem prodAway_pos {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V)
    (h:∀ j,j ≠ i → 0 < cd z (x j)):0 < prodAway x i z :=
  prod_pos fun j hj => h j (mem_erase.mp hj).1

theorem prodAway_mul {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V) :
    prodAway x i z * cd z (x i) = totalProd x z :=
  prod_erase_mul univ (fun j => cd z (x j)) (mem_univ i)

theorem lag_eq_ratio {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V) :
    ‖lag x i z‖ = prodAway x i z / prodAway x i (x i) := by
  rw [lag,norm_prod,prodAway,prodAway,← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [norm_div,cd,cd,mul_div_mul_left _ _ (by norm_num)]

theorem det_pos_iff (x y:V):0 < cd x y ↔ det x y ≠ 0 := by
  rw [cd,mul_pos_iff_of_pos_left (by norm_num:(0:ℝ) < 2),norm_pos_iff]

theorem log_pair {x y:V} (hx:UnitV x) (hy:UnitV y) (h:0 < cd y x) :
    -log (1-Complex.normSq (ip x y)) = 2*log 2 - 2*log (cd y x) := by
  rw [cd_comm] at h ⊢
  have he:1-Complex.normSq (ip x y) = ‖det x y‖^2 := by
    rw [Complex.sq_norm]; linarith [normSq_det_add_normSq_ip hx hy]
  have hp:0 < ‖det x y‖ := norm_pos_iff.mpr ((det_pos_iff x y).mp h)
  rw [he,cd,log_mul (by norm_num) hp.ne',log_pow]
  norm_num
  ring

theorem ip_lt {x y:V} (hx:UnitV x) (hy:UnitV y) (h:0 < cd y x) :
    Complex.normSq (ip x y) < 1 := by
  rw [cd_comm] at h
  have hp:0 < ‖det x y‖ := norm_pos_iff.mpr ((det_pos_iff x y).mp h)
  have e := normSq_det_add_normSq_ip hx hy
  rw [Complex.normSq_eq_norm_sq (det x y)] at e
  nlinarith

theorem compact_unit:IsCompact {v:V | UnitV v} := by
  have hc:Continuous normSq :=
    (Complex.continuous_normSq.comp continuous_fst).add
      (Complex.continuous_normSq.comp continuous_snd)
  refine (isCompact_closedBall (0:V) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro v hv
  change normSq v = 1 at hv
  simp only [normSq,Complex.normSq_eq_norm_sq] at hv
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖v.1‖,sq_nonneg ‖v.2‖]

theorem pot_point {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i)) (hn:0 < n) :
    ∃ y,UnitV y ∧ ∀ k,pot x k y ≤ (n:ℝ) := by
  let s (k:ℕ) := {y | UnitV y ∧ pot x k y ≤ (n:ℝ)}
  have closed (k):IsClosed (s k) :=
    compact_unit.isClosed.inter (isClosed_le (cont_pot x k) continuous_const)
  have mono (k):s (k+1) ⊆ s k := by
    intro y hy
    exact ⟨hy.1,le_trans (sum_le_sum fun i _ => T_inc k (Complex.normSq_nonneg _)) hy.2⟩
  have nonempty (k):(s k).Nonempty := by
    by_contra hf
    have H := mean_mono (M:=k+1) (by omega) (f:=fun _ => (n:ℝ))
      continuous_const (cont_pot x k) (fun y hy =>
        le_of_not_ge fun h => hf ⟨y,hy,h⟩)
    rw [mean_const (by omega),mean_pot hx] at H
    exact (not_lt_of_ge H) (by nlinarith [show 0 < (n:ℝ)*(1/((k:ℝ)+1)) by positivity])
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s mono nonempty (compact_unit.of_isClosed_subset (closed 0) fun _ h => h.1) closed
  exact ⟨y,(Set.mem_iInter.mp hy 0).1,fun k => (Set.mem_iInter.mp hy k).2⟩

end Edge
end
end

section
open Finset Real Filter Topology
noncomputable section
namespace Edge

theorem large_product {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i)) (hn:0 < n) :
    ∃ y,UnitV y ∧ expected n ≤ totalProd x y := by
  obtain ⟨y,hy,hk⟩ := pot_point x hx hn
  have hp (i):0 < cd y (x i) := by
    by_contra hf
    rw [det_pos_iff,not_not] at hf
    have E:Complex.normSq (ip (x i) y) = 1 := by
      have H := normSq_det_add_normSq_ip (hx i) hy
      rw [show det (x i) y = 0 by unfold det at *;linear_combination -hf] at H
      simpa using H
    obtain ⟨k,h⟩ := exists_nat_gt (exp (n:ℝ))
    have h1 := (lt_log_iff_exp_lt (show 0 < (k:ℝ) + 1 by positivity)).2
      (show exp (n:ℝ) < (k:ℝ)+1 by linarith)
    have h2 := single_le_sum (s := (univ:Finset (Fin n)))
      (f := fun j => T k (Complex.normSq (ip (x j) y)))
      (fun j _ => T_nonneg _ (Complex.normSq_nonneg _)) (mem_univ i)
    have h3 := h2.trans (hk k)
    rw [E,T_one] at h3
    exact (not_lt_of_ge ((log_add_one_le_harmonic k).trans h3)) (by simpa using h1)
  have hi (i):Tendsto (fun k => T k (Complex.normSq (ip (x i) y))) atTop
        (𝓝 (2*log 2 - 2*log (cd y (x i)))) := by
    rw [← log_pair (hx i) hy (hp i)]
    exact (hasSum_pow_div_log_of_abs_lt_one (by
      rw [abs_of_nonneg (Complex.normSq_nonneg _)];exact ip_lt (hx i) hy (hp i))).tendsto_sum_nat
  have ht:Tendsto (fun k => pot x k y) atTop
        (𝓝 (∑ i,(2*log 2 - 2*log (cd y (x i))))) :=
    tendsto_finsetSum univ (fun i _ => hi i)
  have hu := le_of_tendsto ht (Eventually.of_forall hk)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hu
  have hprod:0 < totalProd x y := prod_pos (fun i _ => hp i)
  refine ⟨y,hy,(Real.le_log_iff_exp_le hprod).mp ?_⟩
  rw [totalProd,Real.log_prod (fun i _ => (hp i).ne')]
  linarith

theorem pot_upper {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i)) (i:Fin n)
    (y:V) (hy:UnitV y) (hp:∀ j,j ≠ i → 0 < cd y (x j)) :
    pot x n y ≤ 1 + log n + ((n:ℝ)-1)*(2*log 2) - 2 * log (prodAway x i y) := by
  let f := fun j => T n (Complex.normSq (ip (x j) y))
  have E := normSq_det_add_normSq_ip (hx i) hy
  have hi:f i ≤ 1 + log n :=
    T_upper n (Complex.normSq_nonneg _) (by linarith [Complex.normSq_nonneg (det (x i) y)])
  have h:(∑ j ∈ univ.erase i,f j) ≤ ∑ j ∈ univ.erase i,(2*log 2-2*log (cd y (x j))) := by
    refine sum_le_sum fun j hj => ?_
    have hpos := hp j (mem_erase.mp hj).1
    rw [← log_pair (hx j) hy hpos]
    exact T_log _ (Complex.normSq_nonneg _) (ip_lt (hx j) hy hpos)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,Nat.cast_sub (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt),
    Nat.cast_one,← mul_sum] at h
  change (∑ j,f j) ≤ _
  rw [← sum_erase_add _ _ (mem_univ i),prodAway,Real.log_prod (fun j hj => (hp j (mem_erase.mp hj).1).ne')]
  linarith

theorem min_away_le {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i)) (hn:0 < n)
    {P:ℝ} (hP:0 < P)
    (hl:∀ y,UnitV y → ∃ i,(∀ j,j ≠ i → 0 < cd y (x j)) ∧ P ≤ prodAway x i y) :
    P ≤ exp 1 * Real.sqrt n * expected n := by
  have ub:∀ y,UnitV y → pot x n y ≤
      1 + log n + ((n:ℝ)-1)*(2*log 2) - 2 * log P := by
    intro y hy
    obtain ⟨i,hp,h⟩ := hl y hy
    linarith [pot_upper x hx i y hy hp,log_le_log hP h]
  have H := mean_mono (M:=n+1) (by omega) (cont_pot x n) continuous_const ub
  rw [mean_const (by omega),mean_pot hx] at H
  have hn':(0:ℝ) < n := by positivity
  have hs:(n:ℝ)*(1-1/((n:ℝ)+1)) ≥ n - 1 := by
    have := (div_le_iff₀ (by positivity:0 < (n:ℝ)+1)).2
      (show (n:ℝ) ≤ 1*((n:ℝ)+1) by linarith)
    rw [mul_sub,mul_one,mul_one_div]
    linarith
  unfold expected
  apply (log_le_log_iff hP (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_sqrt hn'.le,log_exp]
  linarith [Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2)]

end Edge
end
end

section
namespace Edge

noncomputable def energy {n:ℕ} (x:Fin n → V):ℝ :=
  ∑ i,∑ j,if i=j then 0 else Real.log (cd (x i) (x j))

def best {n:ℕ} (x:Fin n → V):Prop :=
  ∀ y:Fin n → V,(∀ i,UnitV (y i)) →
    (∀ i j,i ≠ j → 0 < cd (y i) (y j)) → energy y ≤ energy x

end Edge
end

section
namespace Edge
open Finset

theorem energy_replace {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V) :
    energy (Function.update x i z) - energy x =
      2 * ∑ j ∈ Finset.univ.erase i,(Real.log (cd (x j) z) - Real.log (cd (x j) (x i))) := by
  let y := Function.update x i z
  let a (j k:Fin n) := if j=k then (0:ℝ) else Real.log (cd (y j) (y k))
  let b (j k:Fin n) := if j=k then (0:ℝ) else Real.log (cd (x j) (x k))
  let f (j:Fin n) := Real.log (cd (x j) z) - Real.log (cd (x j) (x i))
  change (∑ j,∑ k,a j k) - (∑ j,∑ k,b j k) = 2 * ∑ j ∈ univ.erase i,f j
  rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i),two_mul]
  congr 1
  · rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i)]
    have h:a i i - b i i = 0 := by simp [a,b]
    rw [h,zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp hj).1
    simp [a,b,f,y,hji,Ne.symm hji,cd_comm z (x j),cd_comm (x i) (x j)]
  · refine sum_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp hj).1
    rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i)]
    have h0:(∑ k ∈ univ.erase i,(a j k - b j k)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hki := (mem_erase.mp hk).1
      simp [a,b,y,hji,hki]
    rw [h0]
    simp [a,b,f,y,hji]

end Edge
end

section
open Finset Real
noncomputable section
namespace Edge

theorem node_pos {n:ℕ} {x:Fin n → V}
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (i:Fin n) :
    0 < prodAway x i (x i) :=
  prodAway_pos _ _ _ fun j hj => (det_pos_iff _ _).2 (hs i j hj.symm)

theorem log_prodAway {n:ℕ} (x:Fin n → V) (i:Fin n) (z:V)
    (h:∀ j,j ≠ i → 0 < cd z (x j)) :
    log (prodAway x i z) = ∑ j ∈ univ.erase i,log (cd (x j) z) := by
  rw [prodAway,log_prod (fun j hj => (h j (mem_erase.mp hj).1).ne')]
  exact sum_congr rfl fun j _ => by rw [cd_comm]

theorem best_lag {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (hb:best x)
    (i:Fin n) (z:V) (hz:UnitV z):‖lag x i z‖ ≤ 1 := by
  have hp := node_pos hs i
  rw [lag_eq_ratio,div_le_iff₀ hp,one_mul]
  by_cases ha:∀ j,j ≠ i → 0 < cd z (x j)
  · have hy:∀ j,UnitV (Function.update x i z j) := by
      intro j
      by_cases h:j = i
      · simpa [h] using hz
      · simpa [h] using hx j
    have hc:∀ j k,j ≠ k → 0 < cd (Function.update x i z j) (Function.update x i z k) := by
      intro j k h
      by_cases hj:j = i
      · subst j
        simpa [Ne.symm h] using ha k (Ne.symm h)
      by_cases hk:k = i
      · subst k
        rw [cd_comm]
        simpa [hj] using ha j hj
      simpa [hj,hk] using (det_pos_iff _ _).2 (hs j k h)
    have H := sub_nonpos.mpr (hb _ hy hc)
    rw [energy_replace,sum_sub_distrib,← log_prodAway x i z ha,← log_prodAway x i (x i)
      (fun j h => (det_pos_iff _ _).2 (hs i j h.symm))] at H
    exact (log_le_log_iff (prodAway_pos x i z ha) hp).mp (by linarith)
  · push Not at ha
    obtain ⟨j,hj,h⟩ := ha
    calc
      _ = 0 := prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (le_antisymm h (cd_nonneg _ _))
      _ ≤ _ := hp.le

def score {n:ℕ} (x:Fin n → X) :=
  ∑ i,∑ j,if i = j then (0:ℝ) else -log (chord (x i) (x j))

theorem score_project {n:ℕ} (x:Fin n → V) (hx:∀ i,UnitV (x i)) :
    score (project ∘ x) = -energy x := by
  unfold score energy
  simp only [Function.comp_apply,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [chord_project (hx i) (hx j)]
  split <;> simp

theorem opt_lift {n:ℕ} (a:Fin n → X) (ha:∀ i,sphere (a i))
    (hi:Function.Injective a)
    (ho:∀ b:Fin n → X,(∀ i,sphere (b i)) ∧ Function.Injective b → score a ≤ score b) :
    ∃ x:Fin n → V,(∀ i,UnitV (x i)) ∧ (∀ i j,i ≠ j → det (x i) (x j) ≠ 0) ∧
      best x ∧ project ∘ x = a := by
  choose x hx he using fun i => exists_project (ha i)
  have eq:project ∘ x = a := funext he
  refine ⟨x,hx,?_,?_,eq⟩
  · intro i j hij
    apply (det_pos_iff _ _).1
    rw [← chord_project (hx i) (hx j),he,he]
    exact chord_pos (hi.ne hij)
  · intro y hy hp
    have hin:Function.Injective (project ∘ y) := by
      intro i j h
      by_contra hne
      have H := hp i j hne
      change project (y i) = project (y j) at h
      rw [←chord_project (hy i) (hy j),h] at H
      simp [chord] at H
    have H := ho (project ∘ y) ⟨fun i => sphere_project (hy i),hin⟩
    rw [←eq,score_project x hx,score_project y hy] at H
    exact neg_le_neg_iff.mp H
end Edge
end
end

section
noncomputable section
namespace Edge
open Finset MeasureTheory

private theorem pack_ball_real (a:ℂ) (r:ℝ) (hr:0 ≤ r) :
    volume.real (Metric.ball a r) = r^2 * Real.pi := by
  simp [measureReal_def,Complex.volume_ball,ENNReal.toReal_ofReal hr,NNReal.coe_real_pi]

private theorem pack_complex {n:ℕ} (S:Finset (Fin n)) (z:Fin n → ℂ) (R:ℝ)
    (hR:1 ≤ R) (hz:∀ i ∈ S,‖z i‖ ≤ 6*R)
    (hd:∀ i ∈ S,∀ j ∈ S,i ≠ j → 2 ≤ dist (z i) (z j)) :
    (S.card:ℝ) ≤ 49*R^2 := by
  have hp:Set.PairwiseDisjoint (↑S:Set (Fin n)) (fun i => Metric.ball (z i) 1) := by
    intro i hi j hj hij
    exact Metric.ball_disjoint_ball (by linarith [hd i hi j hj hij])
  have hsub:(⋃ i ∈ S,Metric.ball (z i) 1) ⊆ Metric.ball 0 (7*R) := by
    refine Set.iUnion₂_subset fun i hi u hu => ?_
    have h := dist_triangle u (z i) 0
    rw [dist_zero_right] at h
    rw [Metric.mem_ball,dist_zero_right]
    rw [Metric.mem_ball] at hu
    have hi' := hz i hi
    rw [dist_zero_right] at h
    linarith
  have hm := measureReal_mono (μ := volume) hsub
  rw [measureReal_biUnion_finset hp (fun _ _ => measurableSet_ball),
      pack_ball_real _ _ (by linarith)] at hm
  simp only [pack_ball_real _ 1 zero_le_one,one_pow,one_mul,sum_const,nsmul_eq_mul] at hm
  apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
  linarith

private def pack_aff (y x:V):ℂ := det y x / ip y x

private theorem pack_aff_sub {y:V} (hy:UnitV y) {v w:V}
    (hv:ip y v ≠ 0) (hw:ip y w ≠ 0) :
    pack_aff y v - pack_aff y w = -det v w / (ip y v * ip y w) := by
  have h:det y v * ip y w - det y w * ip y v = -det v w * ip y y := by
    unfold ip det
    ring
  rw [ip_self hy,mul_one] at h
  rw [pack_aff,pack_aff,← h]
  field_simp

private theorem pack_ip_le {y v:V} (hy:UnitV y) (hv:UnitV v) :
    ‖ip y v‖ ≤ 1 := by
  nlinarith [Complex.normSq_nonneg (det y v),Complex.sq_norm (ip y v),
    normSq_det_add_normSq_ip hy hv]

private theorem pack_ip_ge {y v:V} (hy:UnitV y) (hv:UnitV v)
    (hd:2 * ‖det y v‖ ≤ 1):1/2 ≤ ‖ip y v‖ := by
  have h := normSq_det_add_normSq_ip hy hv
  rw [← Complex.sq_norm,← Complex.sq_norm] at h
  nlinarith [norm_nonneg (det y v),norm_nonneg (ip y v)]

private theorem pack_aff_sep {y v w:V} (hy:UnitV y) (hv:UnitV v) (hw:UnitV w)
    (hv':ip y v ≠ 0) (hw':ip y w ≠ 0) :
    ‖det v w‖ ≤ ‖pack_aff y v - pack_aff y w‖ := by
  rw [pack_aff_sub hy hv' hw',norm_div,norm_neg,norm_mul]
  have hle := mul_le_mul (pack_ip_le hy hv) (pack_ip_le hy hw)
    (norm_nonneg _) zero_le_one
  rw [one_mul] at hle
  exact le_div_iff₀ (mul_pos (norm_pos_iff.mpr hv') (norm_pos_iff.mpr hw')) |>.mpr
    (mul_le_of_le_one_right (norm_nonneg _) hle)

private theorem pack_aff_rad {y v:V} (hip:1/2 ≤ ‖ip y v‖) :
    ‖pack_aff y v‖ ≤ 2*‖det y v‖ := by
  rw [pack_aff,norm_div,div_le_iff₀ (by linarith:0 < ‖ip y v‖)]
  nlinarith [norm_nonneg (det y v)]

theorem pack {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {y:V} (hy:UnitV y) (R:ℝ) (hR:1 ≤ R) :
    ((Finset.univ.filter fun i => Real.sqrt n * cd (x i) y ≤ R).card:ℝ) ≤ 1000*R^2 := by
  let S := univ.filter fun i => Real.sqrt n * cd (x i) y ≤ R
  have hn':0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have hn0:0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  change (S.card:ℝ) ≤ _
  by_cases hlarge:Real.sqrt n ≤ R
  · have hc:(S.card:ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (show S.card ≤ n by simpa using (card_le_univ S))
    nlinarith [Real.sq_sqrt hn'.le]
  have hr (i:Fin n) (hi:i ∈ S):Real.sqrt n * (2 * ‖det y (x i)‖) ≤ R := by
    have h := (mem_filter.mp hi).2
    rwa [cd_comm,cd] at h
  have hip (i:Fin n) (hi:i ∈ S):1/2 ≤ ‖ip y (x i)‖ := by
    apply pack_ip_ge hy (hx i)
    exact (mul_le_mul_iff_right₀ hn0).mp (by rw [mul_one]; exact (hr i hi).trans (le_of_not_ge hlarge))
  have hip' (i:Fin n) (hi:i ∈ S):ip y (x i) ≠ 0 :=
    norm_pos_iff.mp (by linarith [hip i hi])
  let a := 6 * Real.sqrt n
  have ha:0 < a := by unfold a; positivity
  let z := fun i => (a:ℂ) * pack_aff y (x i)
  have hz (i:Fin n) (hi:i ∈ S):‖z i‖ ≤ 6*R := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left (pack_aff_rad (hip i hi)) ha.le).trans ?_
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr i hi) (by norm_num)
  have hd (i:Fin n) (hi:i ∈ S) (j:Fin n) (hj:j ∈ S) (hij:i ≠ j) :
      2 ≤ dist (z i) (z j) := by
    unfold z
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pack_aff_sep hy (hx i) (hx j) (hip' i hi) (hip' j hj)) ha.le)
    unfold a
    linarith [hs i j hij]
  exact (pack_complex S z R hR hz hd).trans (by nlinarith [sq_nonneg R])

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

private theorem cube_count {n:ℕ} (d:Fin n → ℝ)
    (hp:∀ r:ℝ,1 ≤ r → ((univ.filter fun i => d i ≤ r).card:ℝ) ≤ 1000*r^2)
    (R:ℝ) (hR:1/3 ≤ R) (S:Finset (Fin n)) (hS:∀ i ∈ S,d i ≤ 2*R) :
    (S.card:ℝ) ≤ 9000*R^2 := by
  have hsub:S ⊆ univ.filter fun i => d i ≤ 3*R := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by linarith [hS i hi]⟩
  have h := hp (3*R) (by linarith)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  linarith

private theorem cube_outer {n:ℕ} (d:Fin n → ℝ)
    (hp:∀ r:ℝ,1 ≤ r → ((univ.filter fun i => d i ≤ r).card:ℝ) ≤ 1000*r^2)
    (N:ℕ) (R:ℝ) (hR:1/3 ≤ R) (S:Finset (Fin n))
    (hS:∀ i ∈ S,R ≤ d i) (hN:∀ i ∈ S,d i < 2^N * R) :
    (∑ i ∈ S,(d i)⁻¹ ^ 3) ≤ 100000/R := by
  have hpos:0 < R := by linarith
  induction N generalizing R S with
  | zero =>
    have he:S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_lt.mpr (hS i hi)) (by simpa using (hN i hi))
    rw [he,sum_empty]
    positivity
  | succ N ih =>
    let T := S.filter fun i => d i ≤ 2*R
    let U := S.filter fun i => ¬ d i ≤ 2*R
    have hT:(∑ i ∈ T,(d i)⁻¹ ^ 3) ≤ 9000 / R := by
      calc
        _ ≤ ∑ _i ∈ T,R⁻¹ ^ 3 := by
          refine sum_le_sum fun i hi => ?_
          have hiR := hS i (mem_filter.mp hi).1
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hiR))
            (inv_anti₀ hpos hiR) 3
        _ = (T.card:ℝ) * R⁻¹ ^ 3 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (9000*R^2) * R⁻¹ ^ 3 := by
          exact mul_le_mul_of_nonneg_right (cube_count d hp R hR T fun _ hi =>
            (mem_filter.mp hi).2) (by positivity)
        _ = 9000 / R := by field_simp
    have hU:(∑ i ∈ U,(d i)⁻¹ ^ 3) ≤ 100000/(2*R) := by
      refine ih (2*R) (by linarith) U ?_ ?_ (by positivity)
      · intro i hi
        exact (lt_of_not_ge (mem_filter.mp hi).2).le
      · intro i hi
        simpa only [pow_succ,mul_assoc] using hN i (mem_filter.mp hi).1
    rw [← sum_filter_add_sum_filter_not S (fun i => d i ≤ 2*R)]
    refine (add_le_add hT hU).trans ?_
    field_simp
    norm_num

theorem inv_cube_sum {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {y:V} (hy:UnitV y) (R:ℝ) (hR:1/3 ≤ R) (S:Finset (Fin n))
    (hS:∀ i ∈ S,R ≤ Real.sqrt n * cd (x i) y) :
    (∑ i ∈ S,(Real.sqrt n * cd (x i) y)⁻¹ ^ 3) ≤ 100000/R := by
  have hpos:0 < R := by linarith
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (Real.sqrt n * 2 / R) (by norm_num:(1:ℝ) < 2)
  refine cube_outer (fun i => Real.sqrt n * cd (x i) y) (pack hn x hx hs hy) N R hR S hS ?_
  intro i _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cd_le_two (hx i) hy) (Real.sqrt_nonneg _))
    ((div_lt_iff₀ hpos).mp hN)

private theorem cube_inner {n:ℕ} (d:Fin n → ℝ)
    (hp:∀ r:ℝ,1 ≤ r → ((univ.filter fun i => d i ≤ r).card:ℝ) ≤ 1000*r^2)
    (N:ℕ) (R:ℝ) (hR:0 < R) (hN:3*R < 2^N)
    (S:Finset (Fin n)) (hS:∀ i ∈ S,1/3 ≤ d i ∧ d i ≤ R) :
    (∑ i ∈ S,(d i)⁻¹) ≤ 100000*R := by
  induction N generalizing R S with
  | zero =>
    rw [pow_zero] at hN
    have he:S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      linarith [(hS i hi).1,(hS i hi).2]
    rw [he,sum_empty]
    positivity
  | succ N ih =>
    by_cases hlow:1/3 ≤ R
    · let T := S.filter fun i => d i ≤ R/2
      let U := S.filter fun i => ¬ d i ≤ R/2
      have hT:(∑ i ∈ T,(d i)⁻¹) ≤ 100000*(R/2) := by
        refine ih (R/2) (by positivity) ?_ T ?_
        · rw [pow_succ] at hN
          linarith
        · intro i hi
          exact ⟨(hS i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
      have hU:(∑ i ∈ U,(d i)⁻¹) ≤ 18000*R := by
        calc
          _ ≤ ∑ _i ∈ U,(R/2)⁻¹ := by
            refine sum_le_sum fun i hi => ?_
            exact inv_anti₀ (by positivity) (lt_of_not_ge (mem_filter.mp hi).2).le
          _ = (U.card:ℝ)*(R/2)⁻¹ := by rw [sum_const,nsmul_eq_mul]
          _ ≤ (9000*R^2)*(R/2)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply cube_count d hp R hlow U
            intro i hi
            linarith [(hS i (mem_filter.mp hi).1).2]
          _ = 18000*R := by field_simp; ring
      rw [← sum_filter_add_sum_filter_not S (fun i => d i ≤ R/2)]
      exact (add_le_add hT hU).trans (by linarith)
    · have he:S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hlow ((hS i hi).1.trans (hS i hi).2)
      rw [he,sum_empty]
      positivity

theorem inv_sum {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {y:V} (hy:UnitV y) (R:ℝ) (hR:1 ≤ R) (S:Finset (Fin n))
    (hS:∀ i ∈ S,1/3 ≤ Real.sqrt n * cd (x i) y ∧ Real.sqrt n * cd (x i) y ≤ R) :
    (∑ i ∈ S,(Real.sqrt n * cd (x i) y)⁻¹) ≤ 100000*R := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (3*R) (by norm_num:(1:ℝ) < 2)
  exact cube_inner (fun i => Real.sqrt n * cd (x i) y) (pack hn x hx hs hy) N R
    (by linarith) hN S hS

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

private theorem peak_decay {a d:ℝ} {n:ℕ} (hn:2 ≤ n)
    (ha:0 ≤ a) (hd:1 ≤ d) (he:d^2 = 4*n*(1-a^2)) :
    a^(n-1) ≤ 512 * d⁻¹^3 := by
  have hn':2 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha1:a ≤ 1 := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (by linarith:(0:ℝ) < 4*n)
      (by nlinarith:1-a^2 < 0)
    nlinarith
  let u := ((n-1:ℕ):ℝ) * (1-a)
  have hu:0 ≤ u := mul_nonneg (by positivity) (by linarith)
  have hdu:d^2 ≤ 16*u := by
    unfold u
    rw [Nat.cast_sub (by omega),Nat.cast_one,he]
    calc
      _ ≤ 4*n*(2*(1-a)) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (1-a)]) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr ha1)]
  have hpow:d^3 ≤ 512 * Real.exp u := by
    have hu2 := Real.pow_div_factorial_le_exp u hu 2
    norm_num [Nat.factorial] at hu2
    calc
      d^3 ≤ d^4 := pow_le_pow_right₀ hd (by decide)
      _ = (d^2)^2 := by ring
      _ ≤ (16*u)^2 := by gcongr
      _ ≤ _ := by nlinarith
  have hlog:a^(n-1) ≤ (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg,show -u = ((n-1:ℕ):ℝ)*(a-1) by unfold u; ring,
        Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (a-1)]) _
  refine hlog.trans ?_
  rw [inv_pow]
  have hd':0 < d := by linarith
  have hexp := Real.exp_pos u
  field_simp
  linarith

private theorem peak_sq {n:ℕ} {x z:V} (hx:UnitV x) (hz:UnitV z) :
    (Real.sqrt n * cd x z)^2 = 4*n*(1-‖ip z x‖^2) := by
  have e := normSq_det_add_normSq_ip hz hx
  rw [cd_comm,cd,mul_pow,Real.sq_sqrt (by positivity),mul_pow,Complex.sq_norm,
      Complex.sq_norm,← eq_sub_of_add_eq e]
  ring

theorem peak_sum {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hsep:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {z:V} (hz:UnitV z):(∑ j,‖ip z (x j)‖^(n-1)) ≤ (10:ℝ)^12 := by
  let d (i:Fin n) := Real.sqrt n * cd (x i) z
  let S := univ.filter fun i => d i ≤ 1
  let T := univ.filter fun i => ¬ d i ≤ 1
  have hlo:(∑ j ∈ S,‖ip z (x j)‖^(n-1)) ≤ 1000 := by
    calc
      _ ≤ ∑ _j ∈ S,(1:ℝ) := by
        refine sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) ?_
        nlinarith [Complex.normSq_nonneg (det z (x j)),
          normSq_det_add_normSq_ip hz (hx j),Complex.sq_norm (ip z (x j))]
      _ ≤ _ := by simpa [S,d] using pack hn x hx hsep hz 1 le_rfl
  have hhi:(∑ j ∈ T,‖ip z (x j)‖^(n-1)) ≤ 512*100000 := by
    calc
      _ ≤ ∑ j ∈ T,512 * (d j)⁻¹ ^ 3 := by
        refine sum_le_sum fun j hj => peak_decay hn (norm_nonneg _) ?_ (peak_sq (hx j) hz)
        exact (lt_of_not_ge (mem_filter.mp hj).2).le
      _ ≤ _ := by
        rw [← mul_sum]
        have hT (i:Fin n) (hi:i ∈ T):1 ≤ d i := (lt_of_not_ge (mem_filter.mp hi).2).le
        exact mul_le_mul_of_nonneg_left
          (by simpa [d] using inv_cube_sum hn x hx hsep hz 1 (by norm_num) T hT)
          (by norm_num)
  rw [← sum_filter_add_sum_filter_not univ (fun i => d i ≤ 1)]
  exact (add_le_add hlo hhi).trans (by norm_num)

private def peak_form (z:V):V →ₗ[ℂ] ℂ where
  toFun := ip z
  map_add' := by intro v w; simp [ip]; ring
  map_smul' := by intro a v; simp [ip]; ring

theorem peak_lower {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {z:V} (hz:UnitV z) (B:ℝ) (hB:0 ≤ B)
    (h:∀ j,‖lag x j z‖ ≤ B):1 ≤ (10:ℝ)^12 * B := by
  have hi:(ip z z)^(n-1) = ∑ i,(ip z (x i))^(n-1) * lag x i z :=
    lag_interp hn x hx hs (peak_form z) z
  rw [ip_self hz,one_pow] at hi
  calc
    (1:ℝ) = ‖∑ i,(ip z (x i))^(n-1) * lag x i z‖ := by rw [← hi,norm_one]
    _ ≤ ∑ i,‖(ip z (x i))^(n-1) * lag x i z‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖ip z (x i)‖^(n-1) * B := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (peak_sum hn x hx (lag_sep hn x hx hs hl) hz) hB

end Edge
end
end

section
open Finset Real
noncomputable section
namespace Edge

theorem peak_away {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    (y:V) (hy:UnitV y) :
    ∃ i,(∀ j,j ≠ i → 0 < cd y (x j)) ∧
      prodAway x i (x i) ≤ 10^12 * prodAway x i y := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ:Finset (Fin n))
    (fun j => ‖lag x j y‖) ⟨⟨0,by omega⟩,mem_univ _⟩
  have h := peak_lower hn x hx hs hl hy ‖lag x i y‖ (norm_nonneg _)
    (fun j => hi j (mem_univ j))
  rw [lag_eq_ratio,← mul_div_assoc,le_div_iff₀ (node_pos hs i),one_mul] at h
  refine ⟨i,?_,h⟩
  intro j hj
  by_contra b
  have E:prodAway x i y = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩)
      (le_antisymm (le_of_not_gt b) (cd_nonneg _ _))
  rw [E,mul_zero] at h
  exact (node_pos hs i).not_ge h

theorem small_node {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) :
    ∃ i,prodAway x i (x i) ≤ 10^12 * exp 1 * Real.sqrt n * expected n := by
  obtain ⟨i,_,hi⟩ := exists_min_image (univ:Finset (Fin n))
    (fun j => prodAway x j (x j)) ⟨⟨0,by omega⟩,mem_univ _⟩
  have H := min_away_le x hx (by omega)
    (show 0 < prodAway x i (x i)/10^12 by have := node_pos hs i; positivity) (by
      intro y hy
      obtain ⟨j,hj,h⟩ := peak_away hn x hx hs hl y hy
      exact ⟨j,hj,(div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm];exact (hi j (mem_univ j)).trans h)⟩)
  refine ⟨i,?_⟩
  linarith

theorem bounded_away {n:ℕ} (x:Fin n → V)
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n)
    (z:V) (hz:UnitV z):prodAway x i z ≤ prodAway x i (x i) := by
  have h := hl i z hz
  rwa [lag_eq_ratio,div_le_iff₀ (node_pos hs i),one_mul] at h

def comparison {n:ℕ} (x:Fin n → V) (K:ℝ) :=
  ∀ i z,UnitV z → Real.sqrt n * totalProd x z ≤ K * prodAway x i (x i)

theorem prod_global {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {K:ℝ} (hK:0 < K) (H:comparison x K) :
    ∀ z,UnitV z → totalProd x z ≤ K * (10^12 * exp 1) * expected n := by
  intro z hz
  obtain ⟨i,hi⟩ := small_node hn x hx hs hl
  have hp:0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  apply le_of_mul_le_mul_left _ hp
  exact (H i z hz).trans ((mul_le_mul_of_nonneg_left hi hK.le).trans_eq (by ring))

theorem prod_node_lower {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    {K:ℝ} (H:comparison x K) (i:Fin n) :
    Real.sqrt n * expected n ≤ K * prodAway x i (x i) := by
  obtain ⟨z,hz,h⟩ := large_product x hx (by omega)
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (H i z hz)

end Edge
end
end

section
noncomputable section
namespace Edge

private theorem near_value {n:ℕ} (hn:2 ≤ n) {a b:ℝ}
    (ha:0 ≤ a) (he:a^2+b^2 = 1) (hb:(n:ℝ)*b^2 = 1/100) :
    9/10 ≤ a^(n-1) := by
  have h: -2 ≤ -(b^2) := by nlinarith [sq_nonneg a]
  have hp := one_add_mul_le_pow h (n-1)
  rw [show 1 + -(b^2) = a^2 by linarith,
      ← pow_mul,Nat.mul_comm,pow_mul,Nat.cast_sub (by omega),Nat.cast_one] at hp
  nlinarith [sq_nonneg b,pow_nonneg ha (n-1)]

private theorem near_cd {v:V} (hv:UnitV v) (a b:ℂ) :
    cd (a • v + b • ortho v) v = 2 * ‖b‖ := by
  have e:det v (a • v + b • ortho v) = b * det v (ortho v) := by
    simp [det]
    ring
  rw [cd_comm,cd,e,det_ortho_self hv,mul_one]

theorem near_point {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i)) (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1) (i:Fin n) :
    ∃ z,UnitV z ∧ prodAway x i (x i) ≤ 100 * Real.sqrt n * totalProd x z := by
  let r := Real.sqrt n
  have hn':2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr:0 < r := Real.sqrt_pos.mpr (by linarith)
  let b := 1 / (10*r)
  let a := Real.sqrt (1-b^2)
  have hb:0 < b := by unfold b; positivity
  have hbr:r * b = 1/10 := by unfold b; field_simp
  have hn2:(n:ℝ)*b^2 = 1/100 := by
    rw [← show r^2 = (n:ℝ) from Real.sq_sqrt (by positivity),← mul_pow,hbr]
    norm_num
  have hba:0 ≤ 1-b^2 := by nlinarith [sq_nonneg b]
  have ha:0 ≤ a := Real.sqrt_nonneg _
  have he:a^2+b^2 = 1 := by rw [show a^2 = _ from Real.sq_sqrt hba]; ring
  have hna:‖(a:ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hnb:‖(b:ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  let z := (a:ℂ) • x i + (b:ℂ) • ortho (x i)
  have hz:UnitV z := by
    unfold UnitV z
    rw [normSq_axis (hx i),hna,hnb,he]
  have hcd:cd z (x i) = 2*b := by unfold z; rw [near_cd (hx i),hnb]
  refine ⟨z,hz,?_⟩
  have hloc := lag_local hn x hl i (hx i) (a:ℂ) (b:ℂ)
  rw [lag_at_self x hs,mul_one,hna,hnb,he,Real.sqrt_one,one_pow,mul_one] at hloc
  have hbnd:1/2 ≤ ‖lag x i z‖ := by
    have ht := norm_sub_norm_le (lag x i z) ((a:ℂ)^(n-1))
    have ht' := norm_sub_norm_le ((a:ℂ)^(n-1)) (lag x i z)
    rw [norm_sub_rev,norm_pow,hna] at ht'
    change ‖lag x i z - (a:ℂ)^(n-1)‖ ≤ 3*r*b at hloc
    linarith [near_value hn ha he hn2]
  have hp:0 < prodAway x i (x i) :=
    prodAway_pos x i _ fun j hj => (det_pos_iff _ _).mpr (hs i j hj.symm)
  rw [lag_eq_ratio,le_div_iff₀ hp] at hbnd
  rw [← prodAway_mul x i,hcd]
  change prodAway x i (x i) ≤ 100*r * (prodAway x i z * (2*b))
  rw [show 100*r * (prodAway x i z * (2*b)) = 200 * (r*b) * prodAway x i z by ring,hbr]
  linarith

end Edge
end
end

section
open Finset Real
noncomputable section
namespace Edge

def smallC (K:ℝ) := 1 / (K * 10^12)
def bigC (K:ℝ) := 100 * (K * (10^12 * exp 1))

theorem prod_bounds {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {K:ℝ} (hK:0 < K) (H:comparison x K) :
    (∀ i,smallC K * Real.sqrt n * expected n ≤ prodAway x i (x i) ∧
      prodAway x i (x i) ≤ bigC K * Real.sqrt n * expected n) ∧
    ∀ z,UnitV z →
      let a := min 1 (Real.sqrt n * sInf (Set.range fun j => cd z (x j)))
      smallC K * expected n * a ≤ totalProd x z ∧
      totalProd x z ≤ bigC K * expected n * a := by
  have he := expected_pos n
  have hub := prod_global hn x hx hs hl hK H
  have hnode (i:Fin n):prodAway x i (x i) ≤ bigC K * Real.sqrt n * expected n := by
    obtain ⟨z,hz,h⟩ := near_point hn x hx hs hl i
    exact h.trans ((mul_le_mul_of_nonneg_left (hub z hz) (by positivity :
      0 ≤ 100 * Real.sqrt n)).trans_eq (by unfold bigC;ring))
  have hlo (i:Fin n):smallC K * Real.sqrt n * expected n ≤ prodAway x i (x i) := by
    have h := prod_node_lower hn x hx H i
    unfold smallC
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [h,show 0 < K*prodAway x i (x i) from mul_pos hK (node_pos hs i)]
  refine ⟨fun i => ⟨hlo i,hnode i⟩,?_⟩
  intro z hz a
  obtain ⟨i,_,hi⟩ := exists_min_image (univ:Finset (Fin n)) (fun j => cd z (x j))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  have es:sInf (Set.range fun j => cd z (x j)) = cd z (x i) := by
    exact IsLeast.csInf_eq ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩;exact hi j (mem_univ j)⟩
  have ea:a = min 1 (Real.sqrt n * cd z (x i)) := by unfold a;rw [es]
  rw [ea]
  have hc := cd_nonneg z (x i)
  have hcK:0 < smallC K := by unfold smallC; positivity
  have hCK:0 < bigC K := by unfold bigC; positivity
  constructor
  · obtain ⟨j,_,hj⟩ := peak_away hn x hx hs hl z hz
    calc
      _ ≤ smallC K * expected n * (Real.sqrt n * cd z (x j)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos hcK he).le
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          (hi j (mem_univ j)) (Real.sqrt_nonneg _))
      _ = (Real.sqrt n * expected n / (K*10^12)) * cd z (x j) := by unfold smallC;ring
      _ ≤ prodAway x j z * cd z (x j) := by
        apply mul_le_mul_of_nonneg_right _ (cd_nonneg _ _)
        rw [div_le_iff₀ (by positivity)]
        exact (prod_node_lower hn x hx H j).trans
          ((mul_le_mul_of_nonneg_left hj hK.le).trans_eq (by ring))
      _ = _ := prodAway_mul x j z
  · rw [mul_min_of_nonneg _ _ (mul_pos hCK he).le,mul_one]
    refine le_min ((hub z hz).trans ?_) ?_
    · unfold bigC
      have := mul_pos (mul_pos hK (show (0:ℝ) < 10^12 * exp 1 by positivity)) he
      linarith
    · rw [← prodAway_mul x i]
      exact (mul_le_mul_of_nonneg_right ((bounded_away x hs hl i z hz).trans (hnode i))
        hc).trans_eq (by ring)

theorem prod_ite {n:ℕ} {x:Fin n → V} (hx:∀ i,UnitV (x i)) (i:Fin n) :
    (∏ j,if j=i then (1:ℝ) else chord (project (x i)) (project (x j))) =
      prodAway x i (x i) := by
  rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
  exact prod_congr rfl fun j hj => by
    rw [ite_eq_right (mem_erase.mp hj).1,chord_project (hx i) (hx j)]

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

def shrink (y:V) (t:ℝ) (v:V):V := v - (t:ℂ) • (det y v • ortho y)

theorem ip_shrink (y:V) (t:ℝ) (v:V) :
    ip y (shrink y t v) = ip y v := by
  simp [ip,shrink,ortho]
  ring

theorem det_shrink {y:V} (hy:UnitV y) (t:ℝ) (v:V) :
    det y (shrink y t v) = (1-(t:ℂ)) * det y v := by
  calc
    _ = det y v - (t:ℂ) * det y v * det y (ortho y) := by
      simp [det,shrink]
      ring
    _ = _ := by rw [det_ortho_self hy]; ring

private theorem trace_det_expand {y:V} (hy:UnitV y) (z w:V) (d:ℂ) :
    det w z / d = (-ip y z / d) * det y w + (det y z / d) * ip y w := by
  have e:det w z * ip y y = -ip y z * det y w + det y z * ip y w := by
    unfold det ip
    ring
  rw [ip_self hy,mul_one] at e
  rw [e]
  ring

private def trace_coeff {n:ℕ} (x:Fin n → V) (y:V) (i:Fin n) (k:ℕ):ℂ :=
  ∑ s ∈ Finset.powersetCard k (univ.erase i),
    (∏ j ∈ s,-ip y (x j) / det (x i) (x j)) *
    (∏ j ∈ univ.erase i \ s,det y (x j) / det (x i) (x j))

private def trace_mono {n:ℕ} (y w:V) (k:Fin n):ℂ :=
  (det y w)^k.val * (ip y w)^(n-1-k.val)

private theorem trace_lag_expand {n:ℕ} (x:Fin n → V) {y:V} (hy:UnitV y)
    (i:Fin n) (w:V) :
    lag x i w = ∑ k:Fin n,trace_coeff x y i k.val * trace_mono y w k := by
  have hn := i.isLt
  have hcard:(univ.erase i).card = n-1 := by simp
  have hsucc:(univ.erase i).card + 1 = n := by omega
  unfold trace_mono lag
  rw [Fin.sum_univ_eq_sum_range
      (fun k => trace_coeff x y i k * (det y w ^ k * ip y w ^ (n-1-k)))]
  have hex:(∏ j ∈ univ.erase i,det w (x j) / det (x i) (x j)) =
      ∏ j ∈ univ.erase i,((-ip y (x j) / det (x i) (x j)) * det y w +
          (det y (x j) / det (x i) (x j)) * ip y w) :=
    prod_congr rfl fun _ _ => trace_det_expand hy _ _ _
  rw [hex]
  rw [Finset.prod_add,Finset.sum_powerset,hsucc]
  refine sum_congr rfl fun k _ => ?_
  rw [trace_coeff,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hsub,hsk⟩ := mem_powersetCard.mp hs
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    card_sdiff_of_subset hsub,hcard,hsk]
  ring

private theorem trace_lag_node {n:ℕ} (x:Fin n → V)
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (i j:Fin n) :
    lag x i (x j) = if i = j then 1 else 0 := by
  unfold lag
  split_ifs with h
  · subst j
    exact prod_eq_one fun k hk => div_self (hs i k (mem_erase.mp hk).1.symm)
  · exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩) (by simp [det,mul_comm])

private theorem trace_mono_shrink {n:ℕ} {y:V} (hy:UnitV y) (w:V)
    (t:ℝ) (k:Fin n) :
    trace_mono y (shrink y t w) k = (1-(t:ℂ))^k.val * trace_mono y w k := by
  rw [trace_mono,trace_mono,det_shrink hy,ip_shrink,mul_pow,mul_assoc]

/-- Trace of the homogeneous action in the interpolation basis. -/
theorem lag_trace {n:ℕ} (_hn:2 ≤ n) (x:Fin n → V) (_hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) {y:V} (hy:UnitV y) (t:ℝ) :
    ∑ i,lag x i (shrink y t (x i)) = ∑ k ∈ Finset.range n,(1-(t:ℂ))^k := by
  let A:Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => trace_coeff x y i k.val
  let B:Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k i => trace_mono y (x i) k
  have hab:A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← trace_lag_node x hs]
    exact (trace_lag_expand x hy i (x j)).symm
  have hba:B * A = 1 := mul_eq_one_comm.mp hab
  calc
    _ = ∑ i,∑ k:Fin n,(1-(t:ℂ))^k.val * (B k i * A i k) := by
      refine sum_congr rfl fun i _ => ?_
      rw [trace_lag_expand x hy]
      refine sum_congr rfl fun k _ => ?_
      rw [trace_mono_shrink hy]
      simp only [A,B,Matrix.of_apply]
      ring
    _ = ∑ k:Fin n,(1-(t:ℂ))^k.val := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum,← Matrix.mul_apply,hba,Matrix.one_apply_eq,mul_one]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => (1-(t:ℂ))^k) n

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

def H (n:ℕ) (δ u:ℝ):ℝ :=
  ∫ t in δ..1,(1-t) * (1 - (2*t-t^2)*u)^((n-1)/2)

theorem normSq_shrink {y v:V} (hy:UnitV y) (hv:UnitV v) (t:ℝ) :
    normSq (shrink y t v) = 1 - (2*t-t^2) * Complex.normSq (det y v) := by
  have h := normSq_axis hy (ip y (shrink y t v)) (det y (shrink y t v))
  rw [axis_decomp hy,ip_shrink,det_shrink hy,norm_mul,mul_pow,Complex.sq_norm (ip y v),
    Complex.sq_norm (det y v),← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [h]
  linear_combination normSq_det_add_normSq_ip hy hv

theorem lag_shrink_le {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i)) (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y:V} (hy:UnitV y) {t:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1) (i:Fin n) :
    ‖lag x i (shrink y t (x i))‖ ≤
      (1 - (2*t-t^2) * Complex.normSq (det y (x i)))^((n-1)/2) := by
  rw [← normSq_shrink hy (hx i)]
  apply (lag_norm_bound hn x hl i _).trans
  let v := shrink y t (x i)
  have h0:0 ≤ normSq v := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have h1:normSq v ≤ 1 := by
    rw [show v = shrink y t (x i) from rfl,normSq_shrink hy (hx i)]
    exact sub_le_self _ (mul_nonneg (by nlinarith) (Complex.normSq_nonneg _))
  have hs:Real.sqrt (normSq v) ≤ 1 := Real.sqrt_le_one.mpr h1
  have he := pow_le_pow_of_le_one (Real.sqrt_nonneg (normSq v)) hs
    (show 2*((n-1)/2) ≤ n-1 by omega)
  rwa [pow_mul,Real.sq_sqrt h0] at he

theorem lag_trace_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y:V} (hy:UnitV y) {t:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1) :
    (∑ k ∈ range n,(1-t)^k) ≤
      ∑ i,(1 - (2*t-t^2) * Complex.normSq (det y (x i)))^((n-1)/2) := by
  have tr:(↑(∑ k ∈ range n,(1-t)^k):ℂ) = ∑ i,lag x i (shrink y t (x i)) := by
    rw [lag_trace hn x hx hs hy]
    push_cast
    rfl
  have eq := congrArg Complex.re tr
  rw [Complex.ofReal_re,Complex.re_sum] at eq
  rw [eq]
  exact Finset.sum_le_sum fun i _ =>
    (Complex.re_le_norm _).trans (lag_shrink_le hn x hx hl hy ht ht1 i)

private theorem trace_power_integral (δ:ℝ) (k:ℕ) :
    (∫ t in δ..1,(1-t)^(k+1)) = (1-δ)^(k+2)/((k:ℝ)+2) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t:ℝ => t^(k+1)) 1,
    integral_pow,sub_self,zero_pow (by omega:k+1+1 ≠ 0),sub_zero]
  push_cast
  ring

theorem lag_trace_integral {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y:V} (hy:UnitV y) {δ:ℝ} (hd:0 ≤ δ) (hd1:δ ≤ 1) :
    (∑ k ∈ range n,(1-δ)^(k+2)/((k:ℝ)+2)) ≤
      ∑ i,H n δ (Complex.normSq (det y (x i))) := by
  let f:ℕ → ℝ → ℝ := fun k t => (1-t)^(k+1)
  let g:Fin n → ℝ → ℝ := fun i t =>
    (1-t) * (1 - (2*t-t^2) * Complex.normSq (det y (x i)))^((n-1)/2)
  have cf (k:ℕ):Continuous (f k) := by unfold f; fun_prop
  have cg (i:Fin n):Continuous (g i) := by unfold g; fun_prop
  calc
    _ = ∑ k ∈ range n,∫ t in δ..1,f k t :=
      Finset.sum_congr rfl fun k _ => (trace_power_integral δ k).symm
    _ = ∫ t in δ..1,∑ k ∈ range n,f k t :=
      (intervalIntegral.integral_finsetSum (f := f)
        (fun k _ => (cf k).intervalIntegrable _ _)).symm
    _ ≤ ∫ t in δ..1,∑ i,g i t := by
      apply intervalIntegral.integral_mono_on hd1
      · exact (continuous_finsetSum _ fun k _ => cf k).intervalIntegrable _ _
      · exact (continuous_finsetSum _ fun i _ => cg i).intervalIntegrable _ _
      intro t ht
      have b := mul_le_mul_of_nonneg_left
        (lag_trace_bound hn x hx hs hl hy (hd.trans ht.1) ht.2) (sub_nonneg.mpr ht.2)
      simpa only [f,g,pow_succ',Finset.mul_sum] using b
    _ = _ := intervalIntegral.integral_finsetSum (f := g)
      (fun i _ => (cg i).intervalIntegrable _ _)

end Edge
end
end

section
noncomputable section
namespace Edge

private theorem H_base {t u:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1) (hu:0 ≤ u) (hu1:u ≤ 1) :
    0 ≤ 1 - (2*t-t^2)*u ∧ 1 - (2*t-t^2)*u ≤ 1-t*u := by
  constructor
  · have h:2*t-t^2 ≤ 1 := by nlinarith [sq_nonneg (1-t)]
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_right h hu).trans (by simpa)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by nlinarith) hu) _

theorem H_nonneg (n:ℕ) {δ u:ℝ} (hd:0 ≤ δ) (hd1:δ ≤ 1) (hu:0 ≤ u) (hu1:u ≤ 1) :
    0 ≤ H n δ u := by
  apply intervalIntegral.integral_nonneg hd1
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg
    (H_base (hd.trans ht.1) ht.2 hu hu1).1 _)

theorem H_le_one (n:ℕ) {δ u:ℝ} (hd:0 ≤ δ) (hd1:δ ≤ 1) (hu:0 ≤ u) (hu1:u ≤ 1) :
    H n δ u ≤ 1 := by
  calc
    H n δ u ≤ ∫ _t in δ..(1:ℝ),(1:ℝ) := by
      unfold H
      apply intervalIntegral.integral_mono_on hd1
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable continuous_const _ _
      intro t ht
      obtain ⟨h,h'⟩ := H_base (hd.trans ht.1) ht.2 hu hu1
      have hp := pow_le_one₀ h (h'.trans (sub_le_self _ (mul_nonneg (hd.trans ht.1) hu)))
        (n := (n-1)/2)
      exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hp).trans
        (sub_le_self _ (hd.trans ht.1))
    _ ≤ _ := by simp [hd]

private theorem H_formula (k:ℕ) (δ u:ℝ) :
    2 * ((k+1:ℕ):ℝ) * u * (∫ t in δ..1,(1-t) * (1 - (2*t-t^2)*u)^k) =
      (1 - (2*δ-δ^2)*u)^(k+1) - (1-u)^(k+1) := by
  let f:ℝ → ℝ := fun t => -(1 - (2*t-t^2)*u)^(k+1)
  let g:ℝ → ℝ := fun t => 2 * ((k+1:ℕ):ℝ) * u * ((1-t) * (1 - (2*t-t^2)*u)^k)
  have hf (t:ℝ):HasDerivAt f (g t) t := by
    have idt := hasDerivAt_id' t
    have diff := ((((idt.const_mul 2).sub (idt.pow 2)).mul_const u).const_sub 1).pow (k+1)
    unfold f g
    convert diff.neg using 1
    simp only [Nat.add_sub_cancel,Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.sub_apply,Pi.pow_apply]
    ring
  rw [← intervalIntegral.integral_const_mul]
  change (∫ t in δ..1,g t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun t _ => hf t)
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)]
  simp only [f,one_pow,mul_one,show (2:ℝ) - 1 = 1 by norm_num,one_mul]
  ring

private theorem H_step {n:ℕ} (hn:2 ≤ n) {δ u:ℝ}
    (hd:0 ≤ δ) (hd1:δ ≤ 1) (hu:0 < u) (hu1:u ≤ 1) :
    (n:ℝ) * u * H n δ u ≤ (1-δ*u)^((n-1)/2+1) := by
  let k := (n-1)/2
  have hk:(n:ℝ) ≤ 2 * ((k+1:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2 * (k+1) by unfold k; omega)
  have ha := H_base hd hd1 hu.le hu1
  calc
    _ ≤ 2 * ((k+1:ℕ):ℝ) * u * H n δ u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hu.le)
        (H_nonneg n hd hd1 hu.le hu1)
    _ = _ := H_formula k δ u
    _ ≤ (1 - (2*δ-δ^2)*u)^(k+1) := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu1) _)
    _ ≤ _ := pow_le_pow_left₀ ha.1 ha.2 _

theorem H_le_inv {n:ℕ} (hn:2 ≤ n) {δ u:ℝ}
    (hd:0 ≤ δ) (hd1:δ ≤ 1) (hu:0 < u) (hu1:u ≤ 1) :
    H n δ u ≤ 1 / ((n:ℝ)*u) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have ha := H_base hd hd1 hu.le hu1
  exact (H_step hn hd hd1 hu hu1).trans
    (pow_le_one₀ (ha.1.trans ha.2) (sub_le_self _ (mul_nonneg hd hu.le)))

private theorem H_decay (m:ℕ) {a:ℝ} (ha:0 ≤ a) (ha1:a ≤ 1) :
    (1-a)^m * ((m:ℝ) * a) ≤ 1 := by
  have h1:(m:ℝ) * a ≤ (1+a)^m :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) m)
  have h2 := sub_nonneg.mpr ha1
  calc
    _ ≤ (1-a)^m * (1+a)^m := mul_le_mul_of_nonneg_left h1 (pow_nonneg h2 _)
    _ = ((1-a) * (1+a))^m := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_one₀ (mul_nonneg h2 (by positivity)) (by nlinarith [sq_nonneg a])

theorem H_le_sq_inv {n:ℕ} (hn:2 ≤ n) {δ u:ℝ}
    (hd:0 < δ) (hd1:δ ≤ 1) (hu:0 < u) (hu1:u ≤ 1) :
    H n δ u ≤ 2 / (((n:ℝ)*u)^2*δ) := by
  rw [le_div_iff₀ (by positivity)]
  let m := (n-1)/2+1
  have hm:(n:ℝ) ≤ 2 * (m:ℝ) := by exact_mod_cast (show n ≤ 2*m by unfold m; omega)
  have h0:0 ≤ 1-δ*u := (H_base hd.le hd1 hu.le hu1).1.trans (H_base hd.le hd1 hu.le hu1).2
  have hstep:(n:ℝ)*u*H n δ u ≤ (1-δ*u)^m := H_step hn hd.le hd1 hu hu1
  calc
    _ = ((n:ℝ)*u*H n δ u) * ((n:ℝ)*(δ*u)) := by ring
    _ ≤ (1-δ*u)^m * ((n:ℝ)*(δ*u)) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    _ ≤ (1-δ*u)^m * ((2 * (m:ℝ))*(δ*u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (pow_nonneg h0 _)
    _ = 2 * ((1-δ*u)^m * ((m:ℝ)*(δ*u))) := by ring
    _ ≤ _ := by linarith only [H_decay m (mul_nonneg hd.le hu.le) (sub_nonneg.mp h0)]

private theorem H_inv_convert {d δ:ℝ} (hd:0 < δ)
    (hfar:1 / Real.sqrt δ / 4 ≤ d) :
    2 / ((d^2/4)^2*δ) ≤ 128 * (1 / Real.sqrt δ) * (d⁻¹)^3 := by
  have hr:0 < Real.sqrt δ := Real.sqrt_pos.mpr hd
  have hd':0 < d := lt_of_lt_of_le (by positivity) hfar
  have h:1 ≤ 4 * d * Real.sqrt δ := by
    field_simp at hfar
    linarith
  calc
    _ = (128 * (1 / Real.sqrt δ) * (d⁻¹)^3) / (4 * d * Real.sqrt δ) := by
      field_simp
      nlinarith [Real.sq_sqrt hd.le]
    _ ≤ _ := div_le_self (by positivity) h

theorem H_le_cube {n:ℕ} (hn:2 ≤ n) {δ:ℝ} (hd:0 < δ) (hd1:δ ≤ 1)
    {x y:V} (hx:UnitV x) (hy:UnitV y)
    (hfar:1 / Real.sqrt δ / 4 ≤ Real.sqrt n * cd x y) :
    H n δ (Complex.normSq (det y x)) ≤
      128 * (1 / Real.sqrt δ) * ((Real.sqrt n * cd x y)⁻¹)^3 := by
  have hu1:Complex.normSq (det y x) ≤ 1 := by
    linarith only [normSq_det_add_normSq_ip hy hx,Complex.normSq_nonneg (ip y x)]
  have he:(n:ℝ) * Complex.normSq (det y x) = (Real.sqrt n * cd x y)^2 / 4 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),cd_comm x y,cd,mul_pow,Complex.sq_norm]
    ring
  have hu:0 < Complex.normSq (det y x) := by
    have hpos:0 < Real.sqrt n * cd x y := lt_of_lt_of_le (by positivity) hfar
    have hp:0 < (n:ℝ) * Complex.normSq (det y x) := by rw [he]; positivity
    exact pos_of_mul_pos_right hp (Nat.cast_nonneg n)
  apply (H_le_sq_inv hn hd hd1 hu hu1).trans
  rw [he]
  exact H_inv_convert hd hfar

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

def ann {n:ℕ} (x:Fin n → V) (y:V) (R:ℝ) :=
  Finset.univ.filter fun i =>
    1000 ≤ Real.sqrt n * cd (x i) y ∧ Real.sqrt n * cd (x i) y ≤ R/4

private theorem ann_series {n:ℕ} {δ:ℝ} (hd:0 < δ) (hd1:δ ≤ 1)
    (hD:1/4 ≤ (n:ℝ)*δ) :
    -Real.log δ - 5 ≤ ∑ j ∈ range n,(1-δ)^(j+2)/((j:ℝ)+2) := by
  have a := T_tail (n+1) (sub_nonneg.mpr hd1) (by linarith:1-δ < 1)
  rw [sub_sub_cancel,T,sum_range_succ'] at a
  simp only [Nat.cast_zero,zero_add,pow_one,div_one,Nat.cast_add,Nat.cast_one,
    show ∀ j:ℝ,j+1+1=j+2 from fun j => by ring] at a
  have h:1/4 ≤ ((n:ℝ)+2)*δ := by nlinarith
  have hb:1 / (((n:ℝ)+2)*δ) ≤ 4 :=
    (div_le_iff₀ (by linarith:0 < ((n:ℝ)+2)*δ)).2 (by linarith)
  linarith

private theorem ann_inner {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i))
    (hsep:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {y:V} (hy:UnitV y) {δ:ℝ} (hd:0 < δ) (hd1:δ ≤ 1)
    (S:Finset (Fin n)) (hS:∀ i ∈ S,Real.sqrt n * cd (x i) y ≤ 1000) :
    ∑ i ∈ S,H n δ (Complex.normSq (det y (x i))) ≤ 1000000000 := by
  have hsub:S ⊆ univ.filter fun i => Real.sqrt n * cd (x i) y ≤ 1000 :=
    fun i hi => mem_filter.mpr ⟨mem_univ i,hS i hi⟩
  have hcard := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans
    (pack hn x hx hsep hy 1000 (by norm_num))
  calc
    _ ≤ ∑ _i ∈ S,(1:ℝ) := by
      refine sum_le_sum fun i _ => H_le_one n hd.le hd1 (Complex.normSq_nonneg _) ?_
      linarith only [normSq_det_add_normSq_ip hy (hx i),Complex.normSq_nonneg (ip y (x i))]
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := by linarith

private theorem ann_outer {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i))
    (hsep:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    {y:V} (hy:UnitV y) {R δ:ℝ} (hR:4 ≤ R)
    (hd:0 < δ) (hd1:δ ≤ 1) (he:1 / Real.sqrt δ = R)
    (S:Finset (Fin n)) (hS:∀ i ∈ S,R/4 ≤ Real.sqrt n * cd (x i) y) :
    ∑ i ∈ S,H n δ (Complex.normSq (det y (x i))) ≤ 51200000 := by
  have hr:0 < R := by linarith
  calc
    _ ≤ ∑ i ∈ S,128 * R * ((Real.sqrt n * cd (x i) y)⁻¹)^3 := by
      refine sum_le_sum fun i hi => ?_
      have h := H_le_cube hn hd hd1 (hx i) hy (by rw [he]; exact hS i hi)
      rwa [he] at h
    _ ≤ 128 * R * (100000/(R/4)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inv_cube_sum hn x hx hsep hy (R/4)
        (by linarith) S hS) (by positivity)
    _ = _ := by field_simp; ring

private theorem ann_middle {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i)) {y:V} (hy:UnitV y) {R δ:ℝ}
    (hd:0 < δ) (hd1:δ ≤ 1) :
    (∑ i ∈ ann x y R,H n δ (Complex.normSq (det y (x i)))) ≤
      4 * ∑ i ∈ ann x y R,((Real.sqrt n * cd (x i) y)⁻¹)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hp:0 < Real.sqrt n * cd (x i) y :=
    lt_of_lt_of_le (by norm_num:(0:ℝ) < 1000) (mem_filter.mp hi).2.1
  have he:(n:ℝ) * Complex.normSq (det y (x i)) = (Real.sqrt n * cd (x i) y)^2 / 4 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),cd_comm (x i) y,cd,mul_pow,Complex.sq_norm]
    ring
  have hu:0 < Complex.normSq (det y (x i)) := by
    have h:0 < (n:ℝ) * Complex.normSq (det y (x i)) := by rw [he]; positivity
    exact pos_of_mul_pos_right h (Nat.cast_nonneg n)
  have hu1:Complex.normSq (det y (x i)) ≤ 1 := by
    linarith only [normSq_det_add_normSq_ip hy (hx i),Complex.normSq_nonneg (ip y (x i))]
  apply (H_le_inv hn hd.le hd1 hu hu1).trans
  rw [he]
  exact le_of_eq (by rw [one_div,inv_div,inv_pow]; ring)

theorem ann_lower {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y:V} (hy:UnitV y) (R:ℝ) (hR:4 ≤ R) (hmax:R ≤ 2*Real.sqrt n) :
    Real.log R / 2 - 10^12 ≤ ∑ i ∈ ann x y R,((Real.sqrt n * cd (x i) y)⁻¹)^2 := by
  let δ := 1 / R^2
  have hr:0 < R := by linarith
  have hd:0 < δ := by unfold δ; positivity
  have hd1:δ ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; nlinarith
  have he:1 / Real.sqrt δ = R := by
    unfold δ
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq hr.le,one_div,one_div,inv_inv]
  have hD:1/4 ≤ (n:ℝ)*δ := by
    have hh := pow_le_pow_left₀ hr.le hmax 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
    unfold δ
    field_simp
    linarith
  have hlo := (ann_series hd hd1 hD).trans (lag_trace_integral hn x hx hs hl hy hd.le hd1)
  have hlog: -Real.log δ = 2 * Real.log R := by
    simp [δ,one_div,Real.log_pow]
  rw [hlog] at hlo
  let d:Fin n → ℝ := fun i => Real.sqrt n * cd (x i) y
  let S := univ.filter fun i => 1000 ≤ d i
  let A := univ.filter fun i => ¬ 1000 ≤ d i
  let B := S.filter fun i => ¬ d i ≤ R/4
  let F:Fin n → ℝ := fun i => H n δ (Complex.normSq (det y (x i)))
  have split:(∑ i,F i) = ((∑ i ∈ ann x y R,F i) + ∑ i ∈ B,F i) + ∑ i ∈ A,F i := by
    have ha:ann x y R = S.filter (fun i => d i ≤ R/4) := by
      unfold ann S d
      rw [filter_filter]
    rw [ha,show (∑ i ∈ S.filter (fun i => d i ≤ R/4),F i) + ∑ i ∈ B,F i = ∑ i ∈ S,F i from
      sum_filter_add_sum_filter_not S (fun i => d i ≤ R/4) F]
    exact (sum_filter_add_sum_filter_not univ (fun i => 1000 ≤ d i) F).symm
  have hsep := lag_sep hn x hx hs hl
  have hA := ann_inner hn x hx hsep hy hd hd1 A
    (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
  have hB := ann_outer hn x hx hsep hy hR hd hd1 he B
    (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
  have hC := ann_middle hn x hx hy (R := R) hd hd1
  unfold F at split
  linarith only [hlo,split,hA,hB,hC]

end Edge
end
end

section
noncomputable section
namespace Edge
open Finset

private theorem one_ring {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i)) (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y:V} (hy:UnitV y) (R:ℝ) (hR:4 ≤ R) (hmax:R ≤ 2 * Real.sqrt n)
    (d:Fin n → ℝ) (hd:∀ i ∈ ann x y R,d i = Real.sqrt n * cd (x i) y) :
    Real.log R / 2 - 10^12 - 200000 ≤
      ∑ i ∈ ann x y R,((d i)⁻¹^2 - 2 / (d i * R)) := by
  have hr:0 < R := by linarith
  have hinv := inv_sum hn x hx (lag_sep hn x hx hs hl) hy R
    (by linarith) (ann x y R) (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
      constructor <;> linarith)
  have hpen:(∑ i ∈ ann x y R,2 / (d i * R)) ≤ 200000 := by
    calc
      _ = ∑ i ∈ ann x y R,(2/R) * (Real.sqrt n * cd (x i) y)⁻¹ := by
        refine sum_congr rfl fun i hi => ?_
        rw [hd i hi,div_eq_mul_inv,mul_inv]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2/R) * (100000 * R) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by field_simp; ring
  rw [sum_sub_distrib]
  have hsum:(∑ i ∈ ann x y R,(d i)⁻¹^2) =
      ∑ i ∈ ann x y R,((Real.sqrt n * cd (x i) y)⁻¹)^2 :=
    sum_congr rfl fun i hi => by rw [hd i hi]
  rw [hsum]
  exact sub_le_sub (ann_lower hn x hx hs hl hy R hR hmax) hpen

theorem rings {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    {y z:V} (hy:UnitV y) (hz:UnitV z) (hR:4 ≤ Real.sqrt n * cd y z) :
    let R := Real.sqrt n * cd y z
    let d := fun j => Real.sqrt n * min (cd (x j) y) (cd (x j) z)
    ∃ S:Finset (Fin n),(∀ j ∈ S,1000 ≤ d j) ∧
      Real.log R - 10^13 ≤ ∑ j ∈ S,((d j)⁻¹^2 - 2 / (d j*R)) := by
  intro R d
  change 4 ≤ R at hR
  have hn0:0 < Real.sqrt (n:ℝ) := by positivity
  have hmax:R ≤ 2 * Real.sqrt n := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (cd_le_two hy hz) hn0.le
  have triangle (j:Fin n) :
      R ≤ Real.sqrt n * cd (x j) y + Real.sqrt n * cd (x j) z := by
    rw [← mul_add,cd_comm (x j) y]
    exact mul_le_mul_of_nonneg_left (cd_triangle hy (hx j) hz) hn0.le
  have hyj (j:Fin n) (hj:j ∈ ann x y R) :
      d j = Real.sqrt n * cd (x j) y := by
    have h:cd (x j) y ≤ cd (x j) z := by
      apply le_of_mul_le_mul_left _ hn0
      linarith only [triangle j,hR,(mem_filter.mp hj).2.2]
    exact congrArg (Real.sqrt (n:ℝ) * ·) (min_eq_left h)
  have hzj (j:Fin n) (hj:j ∈ ann x z R) :
      d j = Real.sqrt n * cd (x j) z := by
    have h:cd (x j) z ≤ cd (x j) y := by
      apply le_of_mul_le_mul_left _ hn0
      linarith only [triangle j,hR,(mem_filter.mp hj).2.2]
    exact congrArg (Real.sqrt (n:ℝ) * ·) (min_eq_right h)
  have dis:Disjoint (ann x y R) (ann x z R) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    linarith only [triangle i,hR,(mem_filter.mp hi).2.2,(mem_filter.mp hi').2.2]
  refine ⟨ann x y R ∪ ann x z R,?_,?_⟩
  · intro j hj
    rcases mem_union.mp hj with h|h
    · rw [hyj j h]
      exact (mem_filter.mp h).2.1
    · rw [hzj j h]
      exact (mem_filter.mp h).2.1
  · rw [sum_union dis]
    have a := one_ring hn x hx hs hl hy R hR hmax d hyj
    have b := one_ring hn x hx hs hl hz R hR hmax d hzj
    linarith only [a,b]

end Edge
end
end

section
open Finset Real
noncomputable section
namespace Edge

def bigK:ℝ := Real.exp (10^15)

theorem bigK_large:4 ≤ bigK := by
  unfold bigK
  linarith [Real.add_one_le_exp ((10:ℝ)^15)]

theorem bigK_pos:0 < bigK := Real.exp_pos _

theorem comparison_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0)
    (hl:∀ i w,UnitV w → ‖lag x i w‖ ≤ 1)
    (gain:∀ (i:Fin n) (z:V),UnitV z → (∀ j,0 < cd z (x j)) →
      ∀ S:Finset (Fin n),(∀ j ∈ S,1000 ≤ Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z)) →
      let R := Real.sqrt n * cd (x i) z
      let d := fun j => Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z)
      log (prodAway x i z) + (∑ j ∈ S,((d j)⁻¹^2 - 2/(d j * R))) ≤
        log (prodAway x i (x i)) + 10^14):comparison x bigK := by
  intro i z hz
  have hp := node_pos hs i
  have hr:0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  by_cases hpos:∀ j,0 < cd z (x j)
  · have hpz := prodAway_pos x i z (fun j _ => hpos j)
    rw [←prodAway_mul x i,mul_left_comm,cd_comm z (x i)]
    by_cases hR:4 ≤ Real.sqrt n * cd (x i) z
    · obtain ⟨S,hS,H⟩ := rings hn x hx hs hl (hx i) hz hR
      have B := gain i z hz hpos S hS
      dsimp only at B
      have hrz := mul_pos hr ((cd_comm (x i) z).symm ▸ hpos i:0 < cd (x i) z)
      rw [← Real.log_le_log_iff (mul_pos hpz hrz) (mul_pos bigK_pos hp),
        log_mul hpz.ne' hrz.ne',log_mul bigK_pos.ne' hp.ne',bigK,log_exp]
      linarith only [B,H]
    · rw [mul_comm]
      exact mul_le_mul ((not_le.mp hR).le.trans bigK_large) (bounded_away x hs hl i z hz)
        hpz.le bigK_pos.le
  · push Not at hpos
    obtain ⟨j,hj⟩ := hpos
    have E:totalProd x z = 0 := prod_eq_zero (mem_univ j) (le_antisymm hj (cd_nonneg _ _))
    rw [E,mul_zero]
    exact (mul_pos bigK_pos hp).le

end Edge
end
end

section
namespace Edge
open Complex

noncomputable def phase (n:ℕ):ℂ :=
  ⟨-1 / (2 * (n:ℝ)),Real.sqrt (2*(n:ℝ)+1) / (2*(n:ℝ))⟩

theorem phase_norm_sq (n:ℕ) (hn:2 ≤ n) :
    ‖phase n‖^2 = ((n:ℝ)+1)/(2*(n:ℝ)^2) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [phase]
  have hh := Real.sq_sqrt (show 0 ≤ 2*(n:ℝ)+1 by positivity)
  field_simp
  nlinarith

theorem phase_norm_le (n:ℕ) (hn:2 ≤ n):‖phase n‖ ≤ 1 := by
  have hp:2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh:‖phase n‖^2 ≤ 1 := by
    rw [phase_norm_sq n hn,div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem phase_norm_cost (n:ℕ) (hn:2 ≤ n) :
    ((n:ℝ)-1)/2 * (1 + 2*(n:ℝ)*‖phase n‖^2) ≤ n := by
  have hp:2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [phase_norm_sq n hn]
  field_simp
  nlinarith

theorem phase_sum (n:ℕ) (hn:2 ≤ n) :
    1 + (n:ℂ) * phase n + (n:ℂ) * star (phase n) = 0 := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  apply Complex.ext <;> simp [phase,Complex.mul_re,Complex.mul_im]; field_simp; ring

theorem phase_sum_sq (n:ℕ) (hn:2 ≤ n) :
    1 + (n:ℂ) * (phase n)^2 + (n:ℂ) * (star (phase n))^2 = 0 := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have hh := Real.sq_sqrt (show 0 ≤ 2*(n:ℝ)+1 by positivity)
  rw [mul_comm (2:ℝ) (n:ℝ)] at hh
  apply Complex.ext <;> simp [phase,pow_two,Complex.mul_re,Complex.mul_im] <;> field_simp <;> nlinarith

private theorem phase_log_error (z:ℂ) (hz:‖z‖ ≤ 1/4) :
    ‖log (1 + z) - (z - z^2/2)‖ ≤ ‖z‖^3 := by
  have ht:logTaylor (2+1) z = z - z^2/2 := by
    norm_num [logTaylor_succ,logTaylor_zero]
    ring
  have h := norm_log_sub_logTaylor_le 2 (show ‖z‖ < 1 by linarith)
  rw [ht] at h
  norm_num at h
  apply h.trans
  have hi:(1-‖z‖)⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith:0 < 1 - ‖z‖)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ ‖z‖^3 by positivity)]

private theorem phase_log_quad (x y:ℂ) (u:ℝ)
    (hx:‖x‖ ≤ u) (hy:‖y‖ ≤ u^2) (hu:u ≤ 1/8) :
    (x + y - x^2/2).re - 10 * u^3 ≤ Real.log ‖1+x+y‖ := by
  have h0 := le_trans (norm_nonneg _) hx
  have hz:‖x+y‖ ≤ 2*u := (norm_add_le _ _).trans (by nlinarith)
  have hl := phase_log_error (x+y) (by linarith)
  have he:‖log (1 + (x+y)) - (x+y - x^2/2)‖ ≤ 10*u^3 := by
    rw [show log (1 + (x+y)) - (x+y - x^2/2) =
      (log (1 + (x+y)) - (x+y - (x+y)^2/2)) - y*(x+y/2) by ring]
    apply (norm_sub_le _ _).trans
    have hy':‖x+y/2‖ ≤ 2*u := by
      apply (norm_add_le _ _).trans
      rw [norm_div]
      norm_num
      nlinarith
    rw [norm_mul]
    have hm:‖y‖ * ‖x+y/2‖ ≤ u^2 * (2*u) := by gcongr
    have hp:‖x+y‖^3 ≤ (2*u)^3 := by gcongr
    linarith
  have hh := (abs_le.mp ((abs_re_le_norm _).trans he)).1
  rw [sub_re,log_re,← add_assoc] at hh
  linarith

theorem phase_norm_sum_eq (n:ℕ) (hn:2 ≤ n) :
    1 + 2*(n:ℝ)*‖phase n‖^2 = 2 + 1/(n:ℝ) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  rw [phase_norm_sq n hn]
  field_simp
  ring

theorem phase_cube_le (n:ℕ) (hn:2 ≤ n) :
    1 + 2*(n:ℝ)*‖phase n‖^3 ≤ 3 := by
  have hp:2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h:‖phase n‖^3 ≤ ‖phase n‖^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (phase_norm_le n hn)
  have hf:1/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith [phase_norm_sum_eq n hn,mul_le_mul_of_nonneg_left h (by positivity:0 ≤ (n:ℝ))]

theorem phase_factor_ne_zero (a b:ℂ) (v:ℝ) (ha:‖a‖ ≤ v) (hb:‖b‖ ≤ v^2)
    (hv:0 ≤ v) (hu:v ≤ 1/8) (t:ℂ) (ht:‖t‖ ≤ 1) :
    1+a*t+b*t^2 ≠ 0 := by
  have hx:‖a*t‖ ≤ v := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans ha
  have hy:‖b*t^2‖ ≤ v^2 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans hb
  have hh:‖a*t+b*t^2‖ < 1 := (norm_add_le _ _).trans_lt (by nlinarith)
  intro h
  rw [add_assoc] at h
  have he:a*t+b*t^2 = -1 := by linear_combination h
  rw [he,norm_neg,norm_one] at hh
  exact (lt_irrefl _ hh)

private theorem phase_est (a b:ℂ) (v:ℝ) (ha:‖a‖ ≤ v) (hb:‖b‖ ≤ v^2)
    (hv:0 ≤ v) (hu:v ≤ 1/8) (t:ℂ) (ht:‖t‖ ≤ 1) :
    (a*t+(b-a^2/2)*t^2).re - 10 * v^3 * ‖t‖^3 ≤ Real.log ‖1+a*t+b*t^2‖ := by
  have hx:‖a*t‖ ≤ v*‖t‖ := by rw [norm_mul]; gcongr
  have hy:‖b*t^2‖ ≤ (v*‖t‖)^2 := by rw [norm_mul,norm_pow,mul_pow]; gcongr
  have hh := phase_log_quad _ _ _ hx hy ((mul_le_of_le_one_right hv ht).trans hu)
  rw [show a*t+(b-a^2/2)*t^2 = a*t + b*t^2 - (a*t)^2/2 by ring]
  rwa [mul_pow v ‖t‖ 3,← mul_assoc] at hh

private theorem phase_cancel (a d:ℂ) (n:ℕ) (hn:2 ≤ n) :
    (a+d).re + (n:ℝ)*(a*phase n+d*(phase n)^2).re +
    (n:ℝ)*(a*star (phase n)+d*(star (phase n))^2).re = 0 := by
  have h:a+d + (n:ℂ)*(a*phase n+d*(phase n)^2) +
      (n:ℂ)*(a*star (phase n)+d*(star (phase n))^2) = 0 := by
    linear_combination a * phase_sum n hn + d * phase_sum_sq n hn
  have hh := congrArg Complex.re h
  simpa only [add_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,zero_re] using hh

theorem phase_log (a b:ℂ) (v:ℝ) (ha:‖a‖ ≤ v) (hb:‖b‖ ≤ v^2)
    (hv:0 ≤ v) (hu:v ≤ 1/8) (n:ℕ) (hn:2 ≤ n) :
    Real.log ‖1+a+b‖ + (n:ℝ)*Real.log ‖1+a*phase n+b*(phase n)^2‖ +
      (n:ℝ)*Real.log ‖1+a*(star (phase n))+b*(star (phase n))^2‖ ≥ -100*v^3 := by
  have h := phase_est a b v ha hb hv hu
  have h₀ := h 1 (by simp)
  simp only [mul_one,one_pow,norm_one] at h₀
  have h₁ := mul_le_mul_of_nonneg_left (h _ (phase_norm_le n hn)) (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (h (star (phase n)) (by rw [norm_star]; exact phase_norm_le n hn))
    (Nat.cast_nonneg (α := ℝ) n)
  rw [norm_star] at h₂
  have hm := mul_le_mul_of_nonneg_left (phase_cube_le n hn) (by positivity:0 ≤ v^3)
  linarith only [h₀,h₁,h₂,hm,phase_cancel a (b-a^2/2) n hn,show 0 ≤ v^3 by positivity]

end Edge
end

section
namespace Edge

noncomputable def phaseDelta {ι:Type*} {n:ℕ} (T:Finset ι)
    (a b:ι → ℂ) (l:Fin n → ℝ) (t:ℂ):ℝ :=
  (∑ i ∈ T,Real.log ‖1+a i*t+b i*t^2‖) -
    ((n:ℝ)-1)/2 * ∑ j:Fin n,Real.log (1+‖t‖^2*(l j)^2)

private theorem phase_normalization (n:ℕ) (hn:2 ≤ n) (l:ℝ) :
    ((n:ℝ)-1)/2 * (Real.log (1+‖(1:ℂ)‖^2*l^2) +
      (n:ℝ)*Real.log (1+‖phase n‖^2*l^2) +
      (n:ℝ)*Real.log (1+‖star (phase n)‖^2*l^2)) ≤ (n:ℝ)*l^2 := by
  have h (t:ℂ):Real.log (1+‖t‖^2*l^2) ≤ ‖t‖^2*l^2 := by
    simpa only [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (show 0 < 1+‖t‖^2*l^2 by positivity)
  have hn2:2 ≤ (n:ℝ) := by exact_mod_cast hn
  apply le_trans _ (mul_le_mul_of_nonneg_right (phase_norm_cost n hn) (sq_nonneg l))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc
    _ ≤ ‖(1:ℂ)‖^2*l^2 + (n:ℝ)*(‖phase n‖^2*l^2) +
        (n:ℝ)*(‖star (phase n)‖^2*l^2) := by gcongr <;> apply h
    _ = _ := by rw [norm_star,norm_one]; ring

theorem phase_ordered_bound {ι:Type*} {n:ℕ} (hn:2 ≤ n) (T:Finset ι)
    (a b:ι → ℂ) (v:ι → ℝ) (l:Fin n → ℝ)
    (ha:∀ i ∈ T,‖a i‖ ≤ v i) (hb:∀ i ∈ T,‖b i‖ ≤ (v i)^2)
    (hv:∀ i ∈ T,0 ≤ v i) (hu:∀ i ∈ T,v i ≤ 1/8)
    (hopt:∀ t:ℂ,‖t‖ ≤ 1 → (fun t:ℂ => (∑ i ∈ T,Real.log ‖1+a i*t+b i*t^2‖) - ((n:ℝ)-1) * ∑ j:Fin n,Real.log (1+‖t‖^2*(l j)^2)) t ≤ 0) :
    -2*(n:ℝ)*(∑ j,(l j)^2) - 100*(∑ i ∈ T,(v i)^3) ≤ (fun t:ℂ => (∑ i ∈ T,Real.log ‖1+a i*t+b i*t^2‖) - ((n:ℝ)-1) * ∑ j:Fin n,Real.log (1+‖t‖^2*(l j)^2)) 1 := by
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun j _ => phase_normalization n hn (l j))
  have hf := Finset.sum_le_sum (s := T)
    (fun i hi => (phase_log (a i) (b i) (v i) (ha i hi) (hb i hi)
      (hv i hi) (hu i hi) n hn))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hc hf
  have ho₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (hopt (phase n) (phase_norm_le n hn))
  have ho₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (hopt (star (phase n)) (by rw [norm_star]; exact phase_norm_le n hn))

  simp only [mul_one,one_pow] at hc ⊢
  linarith only [hc,hf,ho₁,ho₂]

end Edge
end

section
namespace Edge

noncomputable def edgeRatio (x y:V):ℂ :=
  det (ortho x) y / det x y

noncomputable def swapAmp (n:ℕ) (x y z:V):ℂ :=
  star (edgeRatio x z - edgeRatio x y) / (2 * (n:ℂ))

private theorem swap_det_ne_zero {x y:V} (h:0 < cd x y):det x y ≠ 0 := by
  intro h0
  simp [cd,h0] at h

theorem edgeRatio_sub {x y z:V} (hx:UnitV x)
    (hxy:0 < cd x y) (hxz:0 < cd x z) :
    edgeRatio x z - edgeRatio x y = det y z / (det x y * det x z) := by
  have h₁ := swap_det_ne_zero hxy
  have h₂ := swap_det_ne_zero hxz
  unfold edgeRatio
  field_simp
  have h:det (ortho x) z * det x y - det (ortho x) y * det x z =
      det x (ortho x) * det y z := by unfold det; ring
  rw [det_ortho_self hx] at h
  linear_combination h

theorem norm_edgeRatio_sub {x y z:V} (hx:UnitV x)
    (hxy:0 < cd x y) (hxz:0 < cd x z) :
    ‖edgeRatio x z - edgeRatio x y‖ = 2 * cd y z / (cd x y * cd x z) := by
  rw [edgeRatio_sub hx hxy hxz,norm_div,norm_mul]
  unfold cd
  ring

theorem norm_edgeRatio_le {x y:V} (hx:UnitV x) (hy:UnitV y)
    {r:ℝ} (hr:0 < r) (hxy:r ≤ cd x y):‖edgeRatio x y‖ ≤ 2/r := by
  have hd := hr.trans_le hxy
  have hn:‖det (ortho x) y‖ ≤ 1 := by
    have h := cd_le_two (unit_ortho hx) hy
    unfold cd at h
    linarith
  unfold cd at hd hxy
  rw [edgeRatio,norm_div,div_le_div_iff₀ (by linarith) hr]
  linarith [mul_le_mul_of_nonneg_right hn hr.le]

theorem norm_swapAmp (n:ℕ) {x y z:V} (hx:UnitV x)
    (hxy:0 < cd x y) (hxz:0 < cd x z) :
    ‖swapAmp n x y z‖ = cd y z / ((n:ℝ)*cd x y*cd x z) := by
  unfold swapAmp
  rw [norm_div,norm_star,norm_edgeRatio_sub hx hxy hxz,norm_mul]
  norm_num
  ring

theorem norm_swapAmp_le {n:ℕ} (hn:2 ≤ n) {x y z:V}
    (hx:UnitV x) (hy:UnitV y) (hz:UnitV z)
    {r:ℝ} (hr:0 < r) (hxy:r ≤ cd x y) (hxz:r ≤ cd x z) :
    ‖swapAmp n x y z‖ ≤ 2 / ((n:ℝ)*r) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have h₁ := hr.trans_le hxy
  have h₂ := hr.trans_le hxz
  have hd:cd y z ≤ cd x y + cd x z := by
    simpa only [cd_comm y x] using cd_triangle hy hx hz
  rw [norm_swapAmp n hx h₁ h₂]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd hr.le]

private theorem swap_real (n:ℕ) (d:ℂ) :
    (star d / (2*(n:ℂ)) * d).re = ‖d‖^2 / (2*(n:ℝ)) := by
  rw [div_mul_eq_mul_div]
  have hh:star d * d = ((‖d‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm]
    apply Complex.ext <;> simp [Complex.normSq_apply]; ring
  rw [hh,← Complex.ofReal_re (‖d‖^2 / (2*(n:ℝ)))]
  push_cast
  rfl

theorem swap_linear {n:ℕ} (hn:2 ≤ n) {x y z:V} (hx:UnitV x)
    (hxy:0 < cd x y) (hxz:0 < cd x z) :
    (swapAmp n x y z * edgeRatio x z).re -
      (swapAmp n x y z * edgeRatio x y).re - (n:ℝ)*‖swapAmp n x y z‖^2 =
    (cd y z)^2 / ((n:ℝ)*(cd x y)^2*(cd x z)^2) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  rw [← Complex.sub_re,← mul_sub,norm_swapAmp n hx hxy hxz]
  rw [swapAmp,swap_real,norm_edgeRatio_sub hx hxy hxz]
  field_simp
  ring

private theorem swap_kernel_aux {n r s D:ℝ} (hn:0 < n) (hr:0 < r) (hs:0 < s)
    (hD:0 < D) (ht:s ≤ D+r) :
    1/(n*r^2) - 2/(n*D*r) ≤ D^2/(n*r^2*s^2) := by
  calc
    _ ≤ 1/(n*r^2) - 2/(n*D*r) + (3*D+2*r)/(n*D*(D+r)^2) :=
      le_add_of_nonneg_right (by positivity)
    _ = D^2/(n*r^2*(D+r)^2) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem swap_kernel_le {n:ℕ} (hn:2 ≤ n) {x y z:V}
    (hx:UnitV x) (hy:UnitV y) (hz:UnitV z)
    {r:ℝ} (hr:0 < r) (hmin:r = min (cd x y) (cd x z)) (hd:0 < cd y z) :
    1/((n:ℝ)*r^2) - 2/((n:ℝ)*cd y z*r) ≤
    (cd y z)^2 / ((n:ℝ)*(cd x y)^2*(cd x z)^2) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have h₁:0 < cd x y := hr.trans_le (hmin.le.trans (min_le_left _ _))
  have h₂:0 < cd x z := hr.trans_le (hmin.le.trans (min_le_right _ _))
  rcases le_total (cd x y) (cd x z) with h|h
  · rw [min_eq_left h] at hmin
    subst r
    exact swap_kernel_aux hp h₁ h₂ hd (by rw [add_comm]; exact cd_triangle hx hy hz)
  · rw [min_eq_right h] at hmin
    subst r
    rw [mul_right_comm (n:ℝ) ((cd x y)^2) ((cd x z)^2)]
    exact swap_kernel_aux hp h₂ h₁ hd (by rw [add_comm,cd_comm y z]; exact cd_triangle hx hz hy)

theorem edge_log_error {z:ℂ} {u:ℝ} (hz:‖z‖ ≤ u) (hu:u ≤ 1/2) :
    1+z ≠ 0 ∧ |Real.log ‖1+z‖ - z.re| ≤ u^2 := by
  constructor
  · intro h
    have he:z = -1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hz
    linarith
  · have h:(1-‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith:0 < 1 - ‖z‖)]
      linarith
    rw [← Complex.log_re,← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    apply (Complex.norm_log_one_add_sub_self_le (by linarith:‖z‖ < 1)).trans
    have h₁:‖z‖^2 ≤ u^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)]

theorem swap_error {n:ℕ} (hn:2 ≤ n) {x y:V} (hx:UnitV x) (hy:UnitV y)
    {r:ℝ} (hr:0 < r) (hxy:r ≤ cd x y) (ha:8 ≤ (n:ℝ)*r^2)
    {w:ℂ} (hw:‖w‖ ≤ 2/((n:ℝ)*r)) :
    1+w*edgeRatio x y ≠ 0 ∧
    |Real.log ‖1+w*edgeRatio x y‖ - (w*edgeRatio x y).re| ≤ 16/((n:ℝ)^2*r^4) := by
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have h:‖w*edgeRatio x y‖ ≤ 4/((n:ℝ)*r^2) := by
    rw [norm_mul]
    apply (mul_le_mul hw (norm_edgeRatio_le hx hy hr hxy) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have hh:4/((n:ℝ)*r^2) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [show 16/((n:ℝ)^2*r^4) = (4/((n:ℝ)*r^2))^2 by ring]
  exact edge_log_error h hh

theorem swap_gain {n:ℕ} (hn:2 ≤ n) {x y z:V}
    (hx:UnitV x) (hy:UnitV y) (hz:UnitV z)
    {r:ℝ} (hr:0 < r) (hmin:r = min (cd x y) (cd x z))
    (hd:0 < cd y z) (ha:8 ≤ (n:ℝ)*r^2) :
    let w := swapAmp n x y z
    ‖w‖ ≤ 2/((n:ℝ)*r) ∧ 1+w*edgeRatio x y ≠ 0 ∧ 1+w*edgeRatio x z ≠ 0 ∧
    1/((n:ℝ)*r^2) - 2/((n:ℝ)*cd y z*r) - 32/((n:ℝ)^2*r^4) ≤
    Real.log ‖1+w*edgeRatio x z‖ - Real.log ‖1+w*edgeRatio x y‖ - (n:ℝ)*‖w‖^2 := by
  have hxy := hmin.le.trans (min_le_left _ _)
  have hxz := hmin.le.trans (min_le_right _ _)
  have hw := norm_swapAmp_le hn hx hy hz hr hxy hxz
  obtain ⟨hy0,hey⟩ := swap_error hn hx hy hr hxy ha hw
  obtain ⟨hz0,hez⟩ := swap_error hn hx hz hr hxz ha hw
  refine ⟨hw,hy0,hz0,?_⟩
  have h := swap_kernel_le hn hx hy hz hr hmin hd
  rw [← swap_linear hn hx (hr.trans_le hxy) (hr.trans_le hxz)] at h
  rw [show 32/((n:ℝ)^2*r^4) = 2*(16/((n:ℝ)^2*r^4)) by ring]
  linarith only [h,(abs_le.mp hey).2,(abs_le.mp hez).1]

end Edge
end

section
noncomputable section
namespace Edge

def moved (x:V) (w:ℂ):V :=
  (Real.sqrt (1+‖w‖^2):ℂ)⁻¹ • (x + w • ortho x)

theorem unit_moved {x:V} (hx:UnitV x) (w:ℂ):UnitV (moved x w) := by
  have h:normSq (x + w • ortho x) = 1+‖w‖^2 := by
    simpa using normSq_axis hx 1 w
  unfold UnitV moved
  rw [normSq_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by positivity),h]
  exact inv_mul_cancel₀ (by positivity)

@[simp] theorem moved_zero (x:V):moved x 0 = x := by
  simp [moved]

def moveA (x y:V) (u v:ℂ):ℂ := u*edgeRatio x y + v*edgeRatio y x
def moveB (x y:V) (u v:ℂ):ℂ := u*v * det (ortho x) (ortho y) / det x y
def moveV (x y:V) (u v:ℂ):ℝ := 2*(‖u‖+‖v‖) / cd x y

theorem moveV_nonneg (x y:V) (u v:ℂ):0 ≤ moveV x y u v := by
  apply div_nonneg (by positivity) (cd_nonneg _ _)

theorem norm_moveA {x y:V} (hx:UnitV x) (hy:UnitV y)
    (h:0 < cd x y) (u v:ℂ):‖moveA x y u v‖ ≤ moveV x y u v := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖u‖ * (2/cd x y) + ‖v‖ * (2/cd x y) := by
      gcongr
      · exact norm_edgeRatio_le hx hy h le_rfl
      · exact norm_edgeRatio_le hy hx h (cd_comm x y).le
    _ = _ := by unfold moveV; ring

theorem norm_moveB {x y:V} (hx:UnitV x) (hy:UnitV y)
    (h:0 < cd x y) (u v:ℂ):‖moveB x y u v‖ ≤ (moveV x y u v)^2 := by
  have hh:det (ortho x) (ortho y) = star (det x y) := by
    simp [det,ortho]
    ring
  have hsum:‖u‖ + ‖v‖ ≤ moveV x y u v := by
    rw [moveV,le_div_iff₀ h,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (cd_le_two hx hy) (by positivity)
  rw [moveB,hh,norm_div,norm_mul,norm_mul,norm_star]
  have hn:‖det x y‖ ≠ 0 := by unfold cd at h; linarith
  rw [mul_div_cancel_right₀ _ hn]
  exact (show ‖u‖ * ‖v‖ ≤ (‖u‖+‖v‖)^2 by
      nlinarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖,mul_nonneg (norm_nonneg u) (norm_nonneg v)]).trans
    (pow_le_pow_left₀ (by positivity) hsum 2)

private theorem move_det {x y:V} (h:0 < cd x y) (u v t:ℂ) :
    det (x+(t*u) • ortho x) (y+(t*v) • ortho y) =
    det x y * (1+moveA x y u v*t+moveB x y u v*t^2) := by
  have hn:det x y ≠ 0 := by
    intro he
    simp [cd,he] at h
  have hs:det y x = -det x y := by unfold det; ring
  unfold moveA moveB edgeRatio
  rw [hs]
  field_simp
  simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem cd_moved_eq {x y:V} (h:0 < cd x y) (u v t:ℂ) :
    cd (moved x (t*u)) (moved y (t*v)) =
    cd x y * ‖1+moveA x y u v*t+moveB x y u v*t^2‖ /
      Real.sqrt (1+‖t‖^2*‖u‖^2) / Real.sqrt (1+‖t‖^2*‖v‖^2) := by
  have he (a b:ℂ) (p q:V):det (a • p) (b • q) = a*b*det p q := by
    simp [det]
    ring
  unfold cd moved
  rw [he,move_det h]
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow]
  ring

theorem moved_log {x y:V} (h:0 < cd x y) (u v t:ℂ)
    (hf:1+moveA x y u v*t+moveB x y u v*t^2 ≠ 0) :
    0 < cd (moved x (t*u)) (moved y (t*v)) ∧
    Real.log (cd (moved x (t*u)) (moved y (t*v))) =
      Real.log (cd x y) + Real.log ‖1+moveA x y u v*t+moveB x y u v*t^2‖ -
        Real.log (1+‖t‖^2*‖u‖^2)/2 - Real.log (1+‖t‖^2*‖v‖^2)/2 := by
  rw [cd_moved_eq h]
  have hp := norm_pos_iff.mpr hf
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul h.ne' hp.ne',
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)]

theorem moved_log_one {x y:V} (h:0 < cd x y) (u:ℂ)
    (hf:1 + u*edgeRatio x y ≠ 0) :
    0 < cd (moved x u) y ∧
    Real.log (cd (moved x u) y) = Real.log (cd x y) + Real.log ‖1+u*edgeRatio x y‖ -
      Real.log (1+‖u‖^2)/2 := by
  simpa [moveA,moveB] using moved_log h u 0 1 (by simpa [moveA,moveB] using hf)

end Edge
end
end

section
namespace Edge
open Finset

def edgePairs (n:ℕ) := (univ:Finset (Fin n)).offDiag

theorem edgePairs_ne {n:ℕ} {p:Fin n × Fin n} (h:p ∈ edgePairs n):p.1 ≠ p.2 :=
  (mem_offDiag.mp h).2.2

theorem pair_sum_erase {n:ℕ} (f:Fin n × Fin n → ℝ) :
    (∑ p ∈ edgePairs n,f p) = ∑ i,∑ j ∈ univ.erase i,f (i,j) := by
  have he:edgePairs n = (univ ×ˢ univ).filter (fun p:Fin n × Fin n => p.1 ≠ p.2) := by
    ext
    simp [edgePairs]
  rw [he,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp [ne_comm]

theorem pair_sum_swap {n:ℕ} (f:Fin n × Fin n → ℝ) :
    (∑ p ∈ edgePairs n,f p.swap) = ∑ p ∈ edgePairs n,f p := by
  apply sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;>
    simp [edgePairs,ne_comm]

theorem pair_sum_first {n:ℕ} (hn:2 ≤ n) (f:Fin n → ℝ) :
    (∑ p ∈ edgePairs n,f p.1) = ((n:ℝ)-1) * ∑ i,f i := by
  rw [pair_sum_erase,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ n by omega)]

theorem pair_sum_cost {n:ℕ} (hn:2 ≤ n) (f:Fin n → ℝ) :
    (∑ p ∈ edgePairs n,(f p.1/2 + f p.2/2)) = ((n:ℝ)-1) * ∑ i,f i := by
  have he:(∑ p ∈ edgePairs n,f p.2) = ∑ p ∈ edgePairs n,f p.1 :=
    pair_sum_swap (fun p:Fin n × Fin n => f p.1)
  rw [sum_add_distrib,← sum_div,← sum_div,he,pair_sum_first hn f]
  ring

theorem energy_pairs {n:ℕ} (x:Fin n → V) :
    energy x = ∑ p ∈ edgePairs n,Real.log (cd (x p.1) (x p.2)) := by
  rw [energy,pair_sum_erase]
  apply sum_congr rfl
  intro i _
  rw [← add_sum_erase _ _ (mem_univ i),ite_eq_left rfl,zero_add]
  exact sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)

noncomputable def moveFamily {n:ℕ} (x:Fin n → V) (w:Fin n → ℂ) (t:ℂ)
    (i:Fin n):V := moved (x i) (t*w i)

noncomputable def pairA {n:ℕ} (x:Fin n → V) (w:Fin n → ℂ) (p:Fin n × Fin n) :=
  moveA (x p.1) (x p.2) (w p.1) (w p.2)
noncomputable def pairB {n:ℕ} (x:Fin n → V) (w:Fin n → ℂ) (p:Fin n × Fin n) :=
  moveB (x p.1) (x p.2) (w p.1) (w p.2)
noncomputable def pairV {n:ℕ} (x:Fin n → V) (w:Fin n → ℂ) (p:Fin n × Fin n) :=
  moveV (x p.1) (x p.2) (w p.1) (w p.2)

theorem move_positive {n:ℕ} (x:Fin n → V) (w:Fin n → ℂ)
    (hx:∀ i,UnitV (x i)) (hd:∀ i j,i ≠ j → 0 < cd (x i) (x j))
    (hv:∀ p ∈ edgePairs n,pairV x w p ≤ 1/8) (t:ℂ) (ht:‖t‖ ≤ 1) :
    ∀ i j,i ≠ j → 0 < cd (moveFamily x w t i) (moveFamily x w t j) := by
  intro i j hij
  have hp:(i,j) ∈ edgePairs n := by simp [edgePairs,hij]
  have h₀:moveV (x i) (x j) (w i) (w j) ≤ 1/8 := by
    simpa only [pairV] using hv (i,j) hp
  have ha := norm_moveA (hx i) (hx j) (hd i j hij) (w i) (w j)
  have hb := norm_moveB (hx i) (hx j) (hd i j hij) (w i) (w j)
  have hh := phase_factor_ne_zero _ _ _ ha hb
    (moveV_nonneg (x i) (x j) (w i) (w j)) h₀ t ht
  unfold moveFamily
  exact (moved_log (hd i j hij) (w i) (w j) t hh).1

theorem move_energy {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (hx:∀ i,UnitV (x i)) (hd:∀ i j,i ≠ j → 0 < cd (x i) (x j))
    (hv:∀ p ∈ edgePairs n,pairV x w p ≤ 1/8) (t:ℂ) (ht:‖t‖ ≤ 1) :
    energy (moveFamily x w t) - energy x =
      (∑ p ∈ edgePairs n,Real.log ‖1+pairA x w p*t+pairB x w p*t^2‖) -
        ((n:ℝ)-1) * ∑ j,Real.log (1+‖t‖^2*‖w j‖^2) := by
  rw [energy_pairs,energy_pairs,← pair_sum_cost hn (fun j => Real.log (1+‖t‖^2*‖w j‖^2)),
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have h := hd _ _ (edgePairs_ne hp)
  have hl := (moved_log h (w p.1) (w p.2) t
    (phase_factor_ne_zero _ _ _ (norm_moveA (hx _) (hx _) h _ _)
      (norm_moveB (hx _) (hx _) h _ _) (moveV_nonneg _ _ _ _) (hv p hp) t ht)).2
  unfold moveFamily pairA pairB
  rw [hl]
  ring

end Edge
end

section
namespace Edge
open Finset

theorem edge_scaled_sep {n:ℕ} {x:Fin n → V}
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖) (i j:Fin n) (h:i ≠ j) :
    1/3 ≤ Real.sqrt n * cd (x i) (x j) := by
  unfold cd
  linarith [hs i j h]

private theorem pairV_eq_scaled {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (i j:Fin n) :
    pairV x w (i,j) = 2*(Real.sqrt n*‖w i‖+Real.sqrt n*‖w j‖) /
      (Real.sqrt n * cd (x i) (x j)) := by
  have hp:0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega:0 < n))
  rw [← mul_add,mul_left_comm,mul_div_mul_left _ _ hp.ne']
  rfl

theorem pairV_small {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    (hw:∀ j,Real.sqrt n*‖w j‖ ≤ 2/1000) :
    ∀ p ∈ edgePairs n,pairV x w p ≤ 1/8 := by
  rintro ⟨i,j⟩ hp
  have h := edge_scaled_sep hs i j (edgePairs_ne hp)
  rw [pairV_eq_scaled hn,div_le_iff₀ (by linarith)]
  linarith [hw i,hw j]

private theorem edge_cube_aux {a b d:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hd:0 < d) :
    (2*(a+b)/d)^3 ≤ 32*(a^3*d⁻¹^3+b^3*d⁻¹^3) := by
  have h:(2*(a+b))^3 ≤ 32*(a^3+b^3) := by
    nlinarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  rw [div_pow,← add_mul,← mul_assoc,inv_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem edge_row_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V)
    (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    (u:Fin n → ℝ) (hu:∀ i,0 ≤ u i) :
    (∑ p ∈ edgePairs n,u p.1 * (Real.sqrt n * cd (x p.1) (x p.2))⁻¹^3) ≤
      300000 * ∑ i,u i := by
  rw [pair_sum_erase,mul_sum]
  apply sum_le_sum
  intro i _
  have h := inv_cube_sum hn x hx hs (hx i) (1/3) le_rfl (univ.erase i)
    (fun j hj => edge_scaled_sep hs j i (mem_erase.mp hj).1)
  have h':(∑ j ∈ univ.erase i,(Real.sqrt n * cd (x i) (x j))⁻¹^3) ≤ 300000 := by
    simpa only [cd_comm (x i),show (100000:ℝ)/(1/3)=300000 by norm_num] using h
  dsimp only
  rw [← mul_sum,mul_comm 300000]
  exact mul_le_mul_of_nonneg_left h' (hu i)

theorem pairV_cube_bound {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    (hw:(∑ j,(Real.sqrt n*‖w j‖)^3) ≤ 1600) :
    (∑ p ∈ edgePairs n,(pairV x w p)^3) ≤ 30720000000 := by
  let F (p:Fin n × Fin n) :=
    (Real.sqrt n*‖w p.1‖)^3 * (Real.sqrt n*cd (x p.1) (x p.2))⁻¹^3
  have h:(∑ p ∈ edgePairs n,F p) ≤ 300000*1600 :=
    (edge_row_bound hn x hx hs (fun j => (Real.sqrt n*‖w j‖)^3)
      (fun _ => by positivity)).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  calc
    _ ≤ ∑ p ∈ edgePairs n,32 * (F p + F p.swap) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hp
      have hsep := edge_scaled_sep hs i j (edgePairs_ne hp)
      simp only [pairV_eq_scaled hn,F,Prod.swap_prod_mk,cd_comm (x j) (x i)]
      exact edge_cube_aux (by positivity) (by positivity) (by linarith)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,pair_sum_swap F]
      linarith

theorem edge_pole_cubes {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    (i:Fin n) (z:V) (hz:UnitV z) (S:Finset (Fin n))
    (hS:∀ j ∈ S,1000 ≤ Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z)) :
    (∑ j ∈ S,(Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z))⁻¹^3) ≤ 200 := by
  have h1 := inv_cube_sum hn x hx hs (hx i) 1000 (by norm_num) S
    (fun j hj => (hS j hj).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)))
  have h2 := inv_cube_sum hn x hx hs hz 1000 (by norm_num) S
    (fun j hj => (hS j hj).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)))
  apply le_trans _ ((add_le_add h1 h2).trans (by norm_num))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h₁ := cd_nonneg (x j) (x i)
  have h₂ := cd_nonneg (x j) z
  rcases le_total (cd (x j) (x i)) (cd (x j) z) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

end Edge
end

section
namespace Edge
open Finset

theorem move_loss {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (hx:∀ i,UnitV (x i)) (hd:∀ i j,i ≠ j → 0 < cd (x i) (x j))
    (hopt:best x) (hv:∀ p ∈ edgePairs n,pairV x w p ≤ 1/8) :
    -2*(n:ℝ)*(∑ j,‖w j‖^2) - 100*(∑ p ∈ edgePairs n,(pairV x w p)^3) ≤
      energy (moveFamily x w 1) - energy x := by
  rw [move_energy hn x w hx hd hv 1 (by simp)]
  apply phase_ordered_bound hn (edgePairs n) (pairA x w) (pairB x w) (pairV x w)
    (fun j => ‖w j‖) _ _ _ hv
  · intro t ht
    dsimp only
    rw [← move_energy hn x w hx hd hv t ht]
    exact sub_nonpos.mpr (hopt _ (fun i => unit_moved (hx i) _)
      (move_positive x w hx hd hv t ht))
  · exact fun p hp => norm_moveA (hx p.1) (hx p.2) (hd _ _ (edgePairs_ne hp)) _ _
  · exact fun p hp => norm_moveB (hx p.1) (hx p.2) (hd _ _ (edgePairs_ne hp)) _ _
  · exact fun p _ => moveV_nonneg (x p.1) (x p.2) (w p.1) (w p.2)

private theorem updated_energy {n:ℕ} {x:Fin n → V}
    (hopt:best x) (y:Fin n → V) (hy:∀ j,UnitV (y j))
    (hd:∀ j k,j ≠ k → 0 < cd (y j) (y k)) (i:Fin n) (z:V) (hz:UnitV z)
    (hpos:∀ j,j ≠ i → 0 < cd (y j) z) :
    energy (Function.update y i z) ≤ energy x := by
  apply hopt
  · intro j
    by_cases h:j = i
    · simpa [h] using hz
    · simpa [h] using hy j
  · intro j k h
    by_cases hj:j = i
    · subst j
      rw [cd_comm]
      simpa [Ne.symm h] using hpos k (Ne.symm h)
    by_cases hk:k = i
    · subst k
      simpa [hj] using hpos j hj
    simpa [hj,hk] using hd j k h

noncomputable def moveBenefit (n:ℕ) (x y z:V) (w:ℂ):ℝ :=
  Real.log ‖1+w*edgeRatio x z‖ - Real.log ‖1+w*edgeRatio x y‖ - (n:ℝ)*‖w‖^2

theorem edge_raw {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (w:Fin n → ℂ)
    (hx:∀ i,UnitV (x i)) (hd:∀ i j,i ≠ j → 0 < cd (x i) (x j))
    (hopt:best x) (hv:∀ p ∈ edgePairs n,pairV x w p ≤ 1/8)
    (i:Fin n) (z:V) (hz:UnitV z) (hpos:∀ j,0 < cd z (x j)) (hi:w i = 0)
    (hy0:∀ j,j ≠ i → 1+w j*edgeRatio (x j) (x i) ≠ 0)
    (hz0:∀ j,j ≠ i → 1+w j*edgeRatio (x j) z ≠ 0) :
    Real.log (prodAway x i z) + (∑ j ∈ univ.erase i,moveBenefit n (x j) (x i) z (w j)) ≤
      Real.log (prodAway x i (x i)) + 50*(∑ p ∈ edgePairs n,(pairV x w p)^3) := by
  have hzj (j:Fin n):0 < cd (x j) z := (cd_comm z (x j)) ▸ hpos j
  have hpos':∀ j,j ≠ i → 0 < cd (moveFamily x w 1 j) z := by
    intro j hj
    rw [moveFamily,one_mul]
    exact (moved_log_one (hzj j) (w j) (hz0 j hj)).1
  have hh := updated_energy hopt (moveFamily x w 1) (fun j => unit_moved (hx j) _)
    (move_positive x w hx hd hv 1 (by simp)) i z hz hpos'
  have ht := energy_replace (moveFamily x w 1) i z
  have hterm (j:Fin n) (hj:j ∈ univ.erase i) :
      Real.log (cd (moveFamily x w 1 j) z) -
      Real.log (cd (moveFamily x w 1 j) (moveFamily x w 1 i)) =
      Real.log (cd (x j) z) - Real.log (cd (x j) (x i)) +
      moveBenefit n (x j) (x i) z (w j) + (n:ℝ)*‖w j‖^2 := by
    have hji := (mem_erase.mp hj).1
    simp only [moveFamily,one_mul,hi,moved_zero,moveBenefit]
    rw [(moved_log_one (hzj j) (w j) (hz0 j hji)).2,
      (moved_log_one (hd j i hji) (w j) (hy0 j hji)).2]
    ring
  have he:∑ j ∈ univ.erase i,‖w j‖^2 = ∑ j,‖w j‖^2 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp [hi]
  rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,he,← log_prodAway x i z (fun j _ => hpos j),
    ← log_prodAway x i (x i) (fun j hj => hd i j (Ne.symm hj))] at ht
  linarith only [ht,hh,move_loss hn x w hx hd hopt hv]

end Edge
end

section
namespace Edge

private theorem edge_scaled_aux (n:ℕ) {r D:ℝ} (hr:1000 ≤ Real.sqrt n*r) :
    ((Real.sqrt n*r)⁻¹)^2 - 2/((Real.sqrt n*r)*(Real.sqrt n*D)) -
      32*((Real.sqrt n*r)⁻¹)^3 ≤
    1/((n:ℝ)*r^2) - 2/((n:ℝ)*D*r) - 32/((n:ℝ)^2*r^4) := by
  have h1:((Real.sqrt n*r)⁻¹)^2 = 1/((n:ℝ)*r^2) := by
    rw [inv_pow,mul_pow,Real.sq_sqrt (by positivity),one_div]
  have h2:Real.sqrt n*r*(Real.sqrt n*D) = (n:ℝ)*D*r := by
    rw [show Real.sqrt n*r*(Real.sqrt n*D) = (Real.sqrt n)^2*D*r by ring,
      Real.sq_sqrt (by positivity)]
  have h3:32/((n:ℝ)^2*r^4) = 32*((Real.sqrt n*r)⁻¹)^4 := by
    rw [inv_pow,show (Real.sqrt n*r)^4 = ((Real.sqrt n*r)^2)^2 by ring,
      mul_pow,Real.sq_sqrt (by positivity),mul_pow,← pow_mul,div_eq_mul_inv]
  rw [h1,h2,h3]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh:0 < Real.sqrt n*r := by linarith
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by decide)

theorem swap_scaled {n:ℕ} (hn:2 ≤ n) {x y z:V}
    (hx:UnitV x) (hy:UnitV y) (hz:UnitV z)
    (hd:0 < cd y z) (hr:1000 ≤ Real.sqrt n * min (cd x y) (cd x z)) :
    let d := Real.sqrt n * min (cd x y) (cd x z)
    let R := Real.sqrt n * cd y z
    let w := swapAmp n x y z
    Real.sqrt n * ‖w‖ ≤ 2 * d⁻¹ ∧ 1+w*edgeRatio x y ≠ 0 ∧ 1+w*edgeRatio x z ≠ 0 ∧
    d⁻¹^2 - 2/(d*R) - 32*d⁻¹^3 ≤ moveBenefit n x y z w := by
  let r := min (cd x y) (cd x z)
  have hp:0 < (n:ℝ) := by exact_mod_cast (by omega:0 < n)
  have hs:0 < Real.sqrt n := Real.sqrt_pos.mpr hp
  have hd':0 < Real.sqrt n*r := lt_of_lt_of_le (by norm_num) hr
  have hr':0 < r := pos_of_mul_pos_right hd' hs.le
  have he:(Real.sqrt n*r)^2 = (n:ℝ) * r^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le]
  have ha:8 ≤ (n:ℝ) * r^2 := by
    rw [← he]
    change 1000 ≤ Real.sqrt n*r at hr
    nlinarith
  obtain ⟨hw,h1,h2,hg⟩ := swap_gain hn hx hy hz hr' rfl hd ha
  refine ⟨?_,h1,h2,(edge_scaled_aux n (D := cd y z) hr).trans hg⟩
  apply (mul_le_mul_of_nonneg_left hw hs.le).trans
  change Real.sqrt n * (2/((n:ℝ)*r)) ≤ 2*(Real.sqrt n*r)⁻¹
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

end Edge
end

section
namespace Edge
open Finset

theorem edge_gain {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → 1 ≤ 3*Real.sqrt n*‖det (x i) (x j)‖)
    (hopt:best x) (i:Fin n) (z:V) (hz:UnitV z) (hpos:∀ j,0 < cd z (x j))
    (S:Finset (Fin n))
    (hS:∀ j ∈ S,1000 ≤ Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z)) :
    let d := fun j => Real.sqrt n * min (cd (x j) (x i)) (cd (x j) z)
    let R := Real.sqrt n * cd (x i) z
    Real.log (prodAway x i z) + (∑ j ∈ S,((d j)⁻¹^2 - 2/(d j*R))) ≤
      Real.log (prodAway x i (x i)) + 10^14 := by
  intro d R
  have hd:∀ j k,j ≠ k → 0 < cd (x j) (x k) := by
    intro j k h
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (edge_scaled_sep hs j k h))
      (Real.sqrt_nonneg _)
  have hd':0 < cd (x i) z := by rw [cd_comm]; exact hpos i
  have hi:i ∉ S := by
    intro hi
    have h := hS i hi
    have h0:cd (x i) (x i) = 0 := by simp [cd,det,mul_comm]
    rw [h0,min_eq_left hd'.le,mul_zero] at h
    norm_num at h
  let w:Fin n → ℂ := fun j => if j ∈ S then swapAmp n (x j) (x i) z else 0
  have hout (j:Fin n) (hj:j ∉ S):w j = 0 := ite_eq_right hj
  have hw (j:Fin n) (hj:j ∈ S) :
      Real.sqrt n*‖w j‖ ≤ 2*(d j)⁻¹ ∧
      1+w j*edgeRatio (x j) (x i) ≠ 0 ∧ 1+w j*edgeRatio (x j) z ≠ 0 ∧
      (d j)⁻¹^2 - 2/(d j*R) - 32*(d j)⁻¹^3 ≤ moveBenefit n (x j) (x i) z (w j) := by
    rw [show w j = swapAmp n (x j) (x i) z from ite_eq_left hj]
    exact swap_scaled hn (hx j) (hx i) hz hd' (hS j hj)
  have hy0 (j:Fin n) (_:j ≠ i):1+w j*edgeRatio (x j) (x i) ≠ 0 := by
    by_cases h:j ∈ S
    · exact (hw j h).2.1
    · simp [hout j h]
  have hz0 (j:Fin n) (_:j ≠ i):1+w j*edgeRatio (x j) z ≠ 0 := by
    by_cases h:j ∈ S
    · exact (hw j h).2.2.1
    · simp [hout j h]
  have hsmall (j:Fin n):Real.sqrt n*‖w j‖ ≤ 2/1000 := by
    by_cases h:j ∈ S
    · apply (hw j h).1.trans
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num:(0:ℝ) < 1000) (hS j h) |> fun hq => by simpa only [one_div] using hq) (by norm_num)
    · rw [hout j h,norm_zero,mul_zero]
      norm_num
  have hd3:(∑ j ∈ S,(d j)⁻¹^3) ≤ 200 := edge_pole_cubes hn x hx hs i z hz S hS
  have hw3:(∑ j,(Real.sqrt n*‖w j‖)^3) ≤ 1600 := by
    have he:(∑ j ∈ S,(Real.sqrt n*‖w j‖)^3) =
        ∑ j,(Real.sqrt n*‖w j‖)^3 :=
      sum_subset (subset_univ S) (fun j _ hj => by simp [hout j hj])
    rw [← he]
    calc
      _ ≤ ∑ j ∈ S,8*(d j)⁻¹^3 := by
        refine sum_le_sum fun j hj => ?_
        have h := pow_le_pow_left₀ (by positivity) (hw j hj).1 3
        simpa only [mul_pow,show (2:ℝ)^3=8 by norm_num] using h
      _ ≤ _ := by rw [← mul_sum]; linarith only [hd3]
  have hv := pairV_small hn x w hs hsmall
  have hv3 := pairV_cube_bound hn x w hx hs hw3
  have hb := edge_raw hn x w hx hd hopt hv i z hz hpos (hout i hi) hy0 hz0
  have hsub:S ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun h => hi (h ▸ hj),mem_univ _⟩
  have hben:(∑ j ∈ S,moveBenefit n (x j) (x i) z (w j)) =
      ∑ j ∈ univ.erase i,moveBenefit n (x j) (x i) z (w j) :=
    sum_subset hsub (fun j _ hj => by simp [hout j hj,moveBenefit])
  have hcost := sum_le_sum (s := S) (fun j hj => (hw j hj).2.2.2)
  rw [sum_sub_distrib,← mul_sum,hben] at hcost
  linarith only [hcost,hd3,hv3,hb]

end Edge
end

section
namespace Edge

theorem establish {n:ℕ} (hn:2 ≤ n) (x:Fin n → V) (hx:∀ i,UnitV (x i))
    (hs:∀ i j,i ≠ j → det (x i) (x j) ≠ 0) (hb:best x):comparison x bigK := by
  have hl := best_lag x hx hs hb
  exact comparison_bound hn x hx hs hl (edge_gain hn x hx (lag_sep hn x hx hs hl) hb)

end Edge
end

theorem Conjectures.EdgePublic.GeoLogNodeProducts : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 let R := Real.sqrt (n:ℝ)
 let E := Real.exp (-(n:ℝ)*(1/2-Real.log 2))
 (∀ i, let p := ∏ j, if j = i then (1:ℝ) else chord (x i) (x j)
       c*R*E ≤ p ∧ p ≤ C*R*E) ∧
 ∀ z, sphere z →
  let q := ∏ j, chord z (x j)
  let a := min 1 (R*sInf (Set.range (fun j => chord z (x j))))
  c*E*a ≤ q ∧ q ≤ C*E*a)) := by
  classical
  let K := Edge.bigK
  have hK : 0 < K := Edge.bigK_pos
  have hc : ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → Edge.V, (∀ i, Edge.UnitV (x i)) →
      (∀ i j, i ≠ j → Edge.det (x i) (x j) ≠ 0) → Edge.best x → Edge.comparison x K :=
    fun hn x hx hs hb => Edge.establish hn x hx hs hb
  refine ⟨Edge.smallC K, Edge.bigC K, by unfold Edge.smallC; positivity,
    by unfold Edge.bigC; positivity, ?_⟩
  intro n hn a ha
  have ho : ∀ b : Fin n → Edge.X, (∀ i, Edge.sphere (b i)) ∧ Function.Injective b →
      Edge.score a ≤ Edge.score b := by
    intro b hb
    have u := ha.2 b hb
    simpa only [Edge.score, Edge.chord, lt_irrefl, ite_false, ite_true] using u
  obtain ⟨x,hx,hs,hb,he⟩ := Edge.opt_lift a ha.1.1 ha.1.2 ho
  have hl := Edge.best_lag x hx hs hb
  obtain ⟨hu,hv⟩ := Edge.prod_bounds hn x hx hs hl hK (hc hn x hx hs hb)
  subst a
  constructor
  · intro i
    have ui := hu i
    rw [← Edge.prod_ite hx i] at ui
    exact ui
  · intro z hz
    obtain ⟨v,hvv,rfl⟩ := Edge.exists_project (y:=z) hz
    have e (j : Fin n) : Edge.chord (Edge.project v) ((Edge.project ∘ x) j) =
        Edge.cd v (x j) := Edge.chord_project hvv (hx j)
    simpa only [←e, Edge.totalProd, Edge.expected, Edge.chord] using hv v hvv
