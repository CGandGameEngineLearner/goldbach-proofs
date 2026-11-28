import Mathlib
open Finset Filter
namespace MangPairError
noncomputable def w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
noncomputable def d (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k - w k
theorem d_nonneg (k : ℕ) : 0 ≤ d k := by
  by_cases h : k.Prime <;> simp [d,w,h,ArithmeticFunction.vonMangoldt_apply_prime,ArithmeticFunction.vonMangoldt_nonneg]
theorem dsum (n : ℕ) : ∑ k ∈ range (n+1), d k = Chebyshev.psi n - Chebyshev.theta n := by
  have hr : range (n+1) = insert 0 (Ioc 0 n) := by ext k; simp
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,hr,sum_insert (by simp),sum_filter]
  simp only [d,w,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,sub_self,zero_add]
  apply sum_congr rfl
  intro k _
  by_cases h : k.Prime <;> simp [h,ArithmeticFunction.vonMangoldt_apply_prime]
theorem analytic : ∀ᶠ x : ℝ in atTop, 2 * Real.log x * (Chebyshev.psi x-Chebyshev.theta x) ≤ x/1000 := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B := |C|+1
  have hb : 0 < B := by dsimp [B]; positivity
  have hbC : C ≤ B := (le_abs_self C).trans (by dsimp [B]; linarith)
  have hl := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).bound (show 0 < 1/(2000*B) by positivity)
  filter_upwards [hl,eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have hlog := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs,abs_of_nonneg hlog,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg x)] at hx
  calc
    _ ≤ 2*(1/(2000*B)*Real.sqrt x)*(B*Real.sqrt x) := by
      apply mul_le_mul (by linarith only [hx]) _ (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) (by positivity)
      exact (hC x).trans (mul_le_mul_of_nonneg_right hbC (by positivity))
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt hx0]
theorem gridBound (k : ℕ) (hk : 12 ≤ k) :
    let n := 2^k; let b := 2^(k-k/4); let a := 2^(k/4-3)
    let v (i j : ℕ) := n/2 + i*b+j
    ∑ i ∈ range a, ∑ j ∈ range b, ArithmeticFunction.vonMangoldt (v i j) * ArithmeticFunction.vonMangoldt (n-v i j) -
      ∑ i ∈ range a, ∑ j ∈ range b, w (v i j) * w (n-v i j) ≤ 2 * Real.log n * (Chebyshev.psi n-Chebyshev.theta n) := by
  intro n b a v
  let Z := range a ×ˢ range b
  let p (z : ℕ × ℕ) := v z.1 z.2
  let r (z : ℕ × ℕ) := n - p z
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : 2*(a*b) ≤ n := by
    change 2*(2^(k/4-3)*2^(k-k/4)) ≤ 2^k
    rw [← pow_add,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hp (z) (hz : z∈Z) : p z ≤ n := by
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    have h := Nat.mul_le_mul_right b (show z.1+1 ≤ a by omega)
    simp only [Nat.add_mul,Nat.one_mul] at h
    dsimp [p,v]; omega
  have hin : Set.InjOn p (Z : Set (ℕ×ℕ)) := by
    rintro ⟨i,j⟩ hz ⟨u,v'⟩ hw eq
    have hj : j < b := mem_range.mp (mem_product.mp hz).2
    have hv : v' < b := mem_range.mp (mem_product.mp hw).2
    change n/2+i*b+j=n/2+u*b+v' at eq
    have he : j+i*b=v'+u*b := by omega
    have hd := congrArg (fun t => t/b) he
    simp only [Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hv,zero_add] at hd
    obtain rfl : i=u := hd
    exact Prod.ext rfl (by dsimp; omega)
  have mass (f : ℕ×ℕ → ℕ) (hf : ∀ z∈Z, f z ≤ n) (hinj : Set.InjOn f (Z:Set _)) :
      (∑ z ∈ Z, d (f z)) ≤ Chebyshev.psi n-Chebyshev.theta n := by
    rw [← dsum]
    apply sum_le_sum_of_injOn f hinj _ (fun _ _ => le_rfl) (fun k _ _ => d_nonneg k)
    intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (hf z hz))
  have hm1 := mass p hp hin
  have hm2 := mass r (fun z _ => Nat.sub_le ..) (by
    intro z hz y hy e; apply hin hz hy
    change n-p z=n-p y at e
    have := hp z hz; have := hp y hy; omega)
  have hL (t : ℕ) (ht : t ≤ n) : ArithmeticFunction.vonMangoldt t ≤ Real.log n := by
    by_cases h : t=0
    · simp [h,Real.log_natCast_nonneg]
    · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast ht))
  rw [← sum_product' (range a) (range b),← sum_product' (range a) (range b),← sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ Z, (d (p z)+d (r z))*Real.log n := by
      apply sum_le_sum; intro z hz
      have h1 := mul_le_mul_of_nonneg_left (hL (r z) (Nat.sub_le ..)) (d_nonneg (p z))
      have h2 := mul_le_mul_of_nonneg_right (show w (p z) ≤ Real.log n from (by linarith only [d_nonneg (p z),hL (p z) (hp z hz),show d (p z) = ArithmeticFunction.vonMangoldt (p z)-w (p z) from rfl])) (d_nonneg (r z))
      change ArithmeticFunction.vonMangoldt (p z)*ArithmeticFunction.vonMangoldt (r z)-w (p z)*w (r z) ≤ _
      unfold d at h1 h2 ⊢
      nlinarith only [h1,h2]
    _ = ((∑ z ∈ Z, d (p z))+(∑ z ∈ Z, d (r z)))*Real.log n := by rw [← sum_mul,sum_add_distrib]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (add_le_add hm1 hm2) (Real.log_natCast_nonneg n)
      linarith only [hh]
end MangPairError

theorem Conjectures.Cuts.Task1181504451851151c09a4be6 : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));     have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));     have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8;     have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);     ∑ x9 ∈ Finset.range x6, ∑ x10 ∈ Finset.range x5, ArithmeticFunction.vonMangoldt (x7 x9 x10) * ArithmeticFunction.vonMangoldt (x4 - x7 x9 x10) - ∑ x9 ∈ Finset.range x6, ∑ x10 ∈ Finset.range x5, x8 (x7 x9 x10) * x8 (x4 - x7 x9 x10) ≤ ↑x4 / (1000 : ℝ)
:= by
  have ht : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually MangPairError.analytic)
  refine ⟨max K 12,fun k hk => ?_⟩
  exact (MangPairError.gridBound k (by omega)).trans (hK k (by omega))
