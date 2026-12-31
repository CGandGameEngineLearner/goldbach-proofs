import Mathlib

namespace DC1397

variable {K : Type} [Field K] [NumberField K]

private lemma ratio_fin (σ : K ≃ₐ[ℚ] K) (r : K) (hr : r ≠ 0)
    (he : r ^ 2 * σ r = 1) : IsOfFinOrder r := by
  have hs : σ r = (r ^ 2)⁻¹ := (eq_inv_of_mul_eq_one_right he)
  let τ := σ * σ
  have ht : τ r = r ^ 4 := by
    change σ (σ r) = _
    rw [hs,map_inv₀,map_pow,hs,inv_pow,inv_inv,← pow_mul]
  have hpow (i : ℕ) : (τ ^ i) r = r ^ (4 ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      change (τ ^ i) (τ r) = _
      rw [ht,map_pow,ih,←pow_mul,pow_succ]
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
  have hh := hpow m
  rw [he] at hh
  change r = r^(4^m) at hh
  have h4 : 1 < 4 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4 ^ m - 1,by omega,?_⟩
  apply mul_right_cancel₀ hr
  rw [one_mul,← pow_succ, Nat.sub_add_cancel h4.le,←hh]

noncomputable def spec (n : ℕ) (ζ : K) (u : ℕ → ℤ) : K :=
  ∑ i ∈ Finset.range n, (u i : K) * ζ ^ i

set_option maxHeartbeats 800000 in
lemma ratio {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (ho : Odd n) (u v : ℕ → ℤ)
    (hu : spec n ζ u ≠ 0)
    (he : spec n ζ u ^ 2 * spec n ((ζ ^ 2)⁻¹) u =
          spec n ζ v ^ 2 * spec n ((ζ ^ 2)⁻¹) v) :
    ∃ r < n, spec n ζ v = ζ ^ r * spec n ζ u := by
  have hh : IsPrimitiveRoot ((ζ ^ 2)⁻¹) n := (hζ.pow_of_coprime 2 (by simp [ho])).inv
  have hir := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  have heq : minpoly ℚ (hζ.powerBasis ℚ).gen = minpoly ℚ (hh.powerBasis ℚ).gen := by
    rw [IsPrimitiveRoot.powerBasis_gen,IsPrimitiveRoot.powerBasis_gen,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible hir, ← hh.minpoly_eq_cyclotomic_of_irreducible hir]
  let σ := (hζ.powerBasis ℚ).equivOfMinpoly (hh.powerBasis ℚ) heq
  have hs : σ ζ = (ζ ^ 2)⁻¹ := (hζ.powerBasis ℚ).equivOfMinpoly_gen (hh.powerBasis ℚ) heq
  have sm (w : ℕ → ℤ) : σ (spec n ζ w) = spec n ((ζ ^ 2)⁻¹) w := by
    simp only [spec,map_sum,map_mul,map_intCast,map_pow,hs]
  rw [← sm, ← sm] at he
  have hn : spec n ζ u ^ 2 * σ (spec n ζ u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hu) (map_ne_zero_iff σ σ.injective |>.mpr hu)
  have hv : spec n ζ v ≠ 0 := fun hv => hn (by simpa [hv] using he)
  let r := spec n ζ v / spec n ζ u
  have hr : r ^ 2 * σ r = 1 := by
    unfold r
    rw [div_pow,map_div₀,div_mul_div_comm,← he,div_self hn]
  have hf := ratio_fin σ r (div_ne_zero hv hu) hr
  obtain ⟨k,hk,h|h⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder ho hf
  · exact ⟨k,hk,(div_eq_iff hu).mp h⟩
  rw [h,map_neg,map_pow,hs,neg_sq, inv_pow,mul_neg,←pow_mul,←pow_mul,
      Nat.mul_comm k 2, mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne _)))] at hr
  exfalso
  norm_num at hr

end DC1397
namespace DC1397

lemma shift {K : Type} [Field K] {n : ℕ} (ζ : K) (hz : IsPrimitiveRoot ζ n)
    (u v : ℕ → ℤ) (k : ℕ) (hk : k < n) (hs : spec n ζ v = ζ ^ k * spec n ζ u) :
    spec n ζ (fun j => u j - v ((j+k) % n)) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have eq : ζ ^ k * spec n ζ (fun j => v ((j+k) % n)) = spec n ζ v := by
    unfold spec
    rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (Equiv.addRight (⟨k,hk⟩ : Fin n)) _ _ fun i => ?_
    change ζ^k * ((v ((i.val+k) % n) : K) * ζ^i.val) =
      (v ((i.val+k) % n) : K) * ζ^((i.val+k) % n)
    have pw : ζ^(i.val+k) = ζ^((i.val+k) % n) := by
      calc
        _ = ζ^((i.val+k) % n + n*((i.val+k)/n)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
    rw [← pw,pow_add]
    ring
  have ef := mul_left_cancel₀ (pow_ne_zero k (hz.ne_zero (by omega))) (eq.trans hs)
  unfold spec at ef ⊢
  simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ef.symm

end DC1397
namespace DC1397
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 1000000 in
private lemma tri {m : ℕ} (hm : 0 < m) (htot : (3*m).totient = 2*m)
    {ζ : K} (hz : IsPrimitiveRoot ζ (3*m)) (u : ℕ → ℤ) (he : spec (3*m) ζ u = 0) :
    ∀ j < m, ∀ i < 3, u (j+i*m) = u j := by
  have h3 : (ζ^m)^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hz.pow_eq_one
  have hq : (ζ^m)^2 + ζ^m + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hm.ne' (by omega)))
    rw [mul_zero]
    linear_combination h3
  let : NeZero (3*m) := ⟨by omega⟩
  have hdeg : (minpoly ℚ ζ).natDegree = 2*m := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by omega)),
      Polynomial.natDegree_cyclotomic]
    exact htot
  have li := linearIndependent_pow (K := ℚ) ζ
  rw [hdeg] at li
  let c (j : ℕ) := u j - u (2*m+j % m)
  have he' : (∑ j ∈ Finset.range (2*m), (c j : K) * ζ ^ j) = 0 := by
    unfold spec at he
    rw [show 3*m=2*m+m by omega, Finset.sum_range_add,
      show 2*m=m+m by omega, Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib] at he
    rw [← he, show 2*m=m+m by omega,Finset.sum_range_add,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : j < m := Finset.mem_range.mp hj
    simp only [c, Nat.add_mod_left, Nat.mod_eq_of_lt h,Int.cast_sub,pow_add,
      show 2*m = m+m by omega]
    linear_combination -(u (m+m+j) : K) * ζ^j * hq
  have hs : (∑ j : Fin (2*m), (c j.val : ℚ) • ζ ^ j.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (c j : ℚ) • ζ ^ j)]
    simpa only [Algebra.smul_def,map_intCast] using he'
  have hh (j : ℕ) (hj : j < 2*m) : u j = u (2*m+j % m) := by
    have heq := Fintype.linearIndependent_iff.mp li (fun i => (c i.val : ℚ)) hs ⟨j,hj⟩
    have eq : c j = 0 := by exact_mod_cast heq
    exact sub_eq_zero.mp eq
  intro j hj i hi
  have h₁ := hh j (by omega)
  have h₂ := hh (m+j) (by omega)
  rw [Nat.add_mod_left] at h₂
  rw [Nat.mod_eq_of_lt hj] at h₁ h₂
  interval_cases i
  · simp
  · rw [one_mul, Nat.add_comm,h₂,← h₁]
  · rw [Nat.add_comm,← h₁]

lemma triple (a : ℕ) (ha : 1 ≤ a) (ζ : K) (hz : IsPrimitiveRoot ζ (3^a))
    (u : ℕ → ℤ) (he : spec (3^a) ζ u = 0) :
    ∀ j < (3^a)/3, ∀ i < 3, u (j+i*((3^a)/3)) = u j := by
  let m := 3^(a-1)
  have h : 3^a = 3*m := by unfold m; rw [← pow_succ',Nat.sub_add_cancel ha]
  have ht : (3*m).totient = 2*m := by
    rw [← h,Nat.totient_prime_pow (by decide) ha,Nat.mul_comm]
  rw [h] at hz he ⊢
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  exact tri (by unfold m; positivity) ht hz u he

end DC1397
namespace DC1397

lemma reduce {K : Type} [Field K] [CharZero K] {m : ℕ} (ζ : K) (hz : ζ^m=1)
    (u : ℕ → ℤ) (h : ∀ j < m, ∀ i < 3, u (j+i*m) = u j)
    (h0 : spec (3*m) ζ u = 0) : spec m ζ u = 0 := by
  have e (i : ℕ) (hi : i < 3) :
      (∑ j ∈ Finset.range m, (u (i*m+j) : K) * ζ^(i*m+j)) = spec m ζ u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [add_comm (i*m) j,h j (Finset.mem_range.mp hj) i hi,pow_add,
      mul_comm i m,pow_mul,hz,one_pow,mul_one]
  unfold spec at h0
  rw [show 3*m = 2*m+m by omega, Finset.sum_range_add,e 2 (by decide),
    show 2*m = 1*m+m by omega, Finset.sum_range_add,e 1 (by decide),one_mul] at h0
  have h3 : (3:K) * spec m ζ u = 0 := by
    unfold spec at h0 ⊢
    linear_combination h0
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

end DC1397

namespace DB1400

lemma ne (n : ℕ) (hn : 9 ≤ n) (u : ℕ → ℤ) (h0 : 4 ≤ u 0)
    (hu : ∀ j, j ≠ 0 → |u j| ≤ 1) : u 0 ≠ u (n / 3) := by
  have := abs_le.mp (hu (n/3) (by omega))
  omega

lemma noShift (n : ℕ) (hn : 9 ≤ n) (u v : ℕ → ℤ) (h0 : 4 ≤ u 0)
    (hu : ∀ j, j ≠ 0 → |u j| ≤ 1) (hv : ∀ j, j ≠ 0 → |v j| ≤ 1)
    (k : ℕ) (hk : 0 < k) (hkn : k < n)
    (h : ∀ j < n / 3, ∀ i < 3, u (j+i*(n/3)) - v ((j+i*(n/3)+k) % n) = u j - v ((j+k) % n)) :
    False := by
  have hit (i : ℕ) (hi : 0 < i) (hi' : i < 3) : i*(n/3)+k = n := by
    have hh := h 0 (by omega) i hi'
    simp only [zero_add,Nat.mod_eq_of_lt hkn] at hh
    have pos : 0 < i*(n/3) := Nat.mul_pos hi (by omega)
    have lt : i*(n/3) < n := lt_of_le_of_lt
      (Nat.mul_le_mul_right (n/3) (show i ≤ 2 by omega)) (by omega)
    have hz : (i*(n/3)+k) % n = 0 := by
      by_contra eh
      have a := abs_le.mp (hu _ pos.ne')
      have b := abs_le.mp (hv _ eh)
      have c := abs_le.mp (hv k hk.ne')
      omega
    by_cases hlt : i*(n/3)+k < n
    · rw [Nat.mod_eq_of_lt hlt] at hz
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hz
      omega
  have a := hit 1 (by decide) (by decide)
  have b := hit 2 (by decide) (by decide)
  omega

lemma hit5 (b d : ℕ) (hd : ¬ 5 ∣ d) : ∃ i < 5, 5 ∣ b + i * d := by
  have h : ∀ x y : Fin 5, y.val ≠ 0 → ∃ z : Fin 5, (x.val + z.val * y.val) % 5 = 0 := by decide
  obtain ⟨z,hz⟩ := h ⟨b % 5, Nat.mod_lt _ (by decide)⟩ ⟨d % 5,Nat.mod_lt _ (by decide)⟩
    (fun e => hd (Nat.dvd_of_mod_eq_zero e))
  refine ⟨z.val,z.isLt,Nat.dvd_of_mod_eq_zero ?_⟩
  change (b % 5 + z.val * (d % 5)) % 5 = 0 at hz
  rw [Nat.add_mod,Nat.mul_mod z.val d,Nat.mod_eq_of_lt z.isLt]
  rw [Nat.add_mod (b % 5),Nat.mod_mod] at hz
  exact hz
end DB1400
set_option maxHeartbeats 1400000 in
theorem DB1400.finish : (open scoped Classical in
∀ N a : ℕ, 1024 ≤ N → Even N → 8 ∣ N → 2 ≤ a → 6*3^a ≤ N → N ≤ 8*3^a →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ x < X
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let n : ℕ := 3^a
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
∀ S T : Finset ℕ, S ⊆ R → T ⊆ R →
  (∀ j < n / 9, ∀ i < 9, u S (j + i * (n/9)) - u T (j + i * (n/9)) = u S j - u T j) →
  S = T) := by
  intro N a hN _ h8 ha _ hn X I R n u S T hS hT h
  let m := 3^(a-2)
  have hm : n / 9 = m := by
    unfold n m
    rw [show 3^a = 9*3^(a-2) by
      change (3:ℕ)^a = 3^2 * 3^(a-2)
      rw [← pow_add,Nat.add_sub_of_le ha]]
    exact Nat.mul_div_cancel_left _ (by decide)
  have nm : n = 9*m := by
    unfold n m
    change (3:ℕ)^a = 3^2 * 3^(a-2)
    rw [← pow_add,Nat.add_sub_of_le ha]
  have hd : ¬ 5 ∣ 2*m := by
    have hp : Nat.Prime 5 := by decide
    intro e
    rcases hp.dvd_mul.mp e with e|e
    · exact (by decide : ¬ 5 ∣ 2) e
    · exact (by decide : ¬ 5 ∣ 3) (hp.dvd_of_dvd_pow e)
  rw [hm] at h
  have eq (j : ℕ) (hj : j < n) : u S j = u T j := by
    let r := j % m
    have hr : r < m := Nat.mod_lt _ (by unfold m; positivity)
    obtain ⟨i,hi,he⟩ := DB1400.hit5 (N/4+1+2*r) (2*m) hd
    rw [show N/4+1+2*r+i*(2*m) = N/4+1+2*(r+i*m) by ring] at he
    have notin : N/4+1+2*(r+i*m) ∉ R := by
      intro inR
      have hmin := (Finset.mem_filter.mp inR).2.2
      have le := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) he) 3
      omega
    have e := h r hr i (by omega)
    have en : u S (r+i*m) = u T (r+i*m) := by simp [u,notin]
    rw [en,sub_self] at e
    have hdiv : j/m < 9 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
    have hh := h r hr _ hdiv
    rw [mul_comm (j/m), show r+m*(j/m)=j from Nat.mod_add_div j m] at hh
    exact sub_eq_zero.mp (hh.trans e.symm)
  ext x
  by_cases hx : x ∈ R
  · obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hx
    have hI := (Finset.mem_filter.mp hi).2
    unfold X at hI
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    let j := (x - (N/4+1))/2
    have ej : N/4+1+2*j = x := by unfold j; omega
    have lt : j < n := by unfold n; omega
    have e := eq j lt
    simp only [u,ej,hx,ite_true,add_right_inj] at e
    constructor <;> intro p <;> by_contra q <;> norm_num [p,q] at e
  · exact iff_of_false (fun hh => hx (hS hh)) (fun hh => hx (hT hh))
namespace DC1397

set_option maxHeartbeats 1300000 in
lemma spectral {K : Type} [Field K] [NumberField K] (a : ℕ) (ha : 2 ≤ a)
    [IsCyclotomicExtension {3^a} ℚ K] (ζ : K) (hz : IsPrimitiveRoot ζ (3^a))
    (u v : ℕ → ℤ) (h0 : 4 ≤ u 0) (hu : ∀ j, j ≠ 0 → |u j| ≤ 1)
    (hv : ∀ j, j ≠ 0 → |v j| ≤ 1)
    (h2 : spec (3^a) ζ u * spec (3^a) (ζ^(2-1:ℕ)) u * spec (3^a) ((ζ^2)⁻¹) u =
          spec (3^a) ζ v * spec (3^a) (ζ^(2-1:ℕ)) v * spec (3^a) ((ζ^2)⁻¹) v)
    (h3 : spec (3^a) ζ u * spec (3^a) (ζ^(3-1:ℕ)) u * spec (3^a) ((ζ^3)⁻¹) u =
          spec (3^a) ζ v * spec (3^a) (ζ^(3-1:ℕ)) v * spec (3^a) ((ζ^3)⁻¹) v) :
    let w := fun j => u j - v j
    spec (3^a) ζ w = 0 ∧ spec (3^a) ((ζ^3)⁻¹) w = 0 := by
  intro w
  have hn : 9 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have odd : Odd (3^a) := Odd.pow (by decide : Odd (3:ℕ))
  have nonz (z : K) (h : IsPrimitiveRoot z (3^a)) : spec (3^a) z u ≠ 0 := by
    intro he
    have ht := triple a (by omega) z h u he 0 (by omega) 1 (by decide)
    exact DB1400.ne (3^a) hn u h0 hu (by simpa using ht.symm)
  rw [show (2 - 1:ℕ) = 1 by decide,pow_one,← sq,← sq] at h2
  obtain ⟨r,hr,eq⟩ := ratio hz odd u v (nonz ζ hz) h2
  have er : r = 0 := by
    by_contra hr'
    exact DB1400.noShift (3^a) hn u v h0 hu hv r (by omega) hr
      (triple a (by omega) ζ hz _ (shift ζ hz u v r hr eq))
  rw [er,pow_zero,one_mul] at eq
  have hzz : IsPrimitiveRoot (ζ ^ 2) (3^a) := hz.pow_of_coprime 2 (by simp [odd])
  have eq2 : spec (3^a) (ζ^2) v = spec (3^a) (ζ^2) u := by
    have hir := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (3^a))
    have heq : minpoly ℚ (hz.powerBasis ℚ).gen = minpoly ℚ (hzz.powerBasis ℚ).gen := by
      rw [IsPrimitiveRoot.powerBasis_gen,IsPrimitiveRoot.powerBasis_gen,
        ← hz.minpoly_eq_cyclotomic_of_irreducible hir, ← hzz.minpoly_eq_cyclotomic_of_irreducible hir]
    let σ := (hz.powerBasis ℚ).equivOfMinpoly (hzz.powerBasis ℚ) heq
    have hs : σ ζ = ζ ^ 2 := (hz.powerBasis ℚ).equivOfMinpoly_gen (hzz.powerBasis ℚ) heq
    simpa only [spec,map_sum,map_mul,map_intCast,map_pow,hs] using congrArg σ eq
  rw [show (3 - 1:ℕ) = 2 by decide,eq,eq2] at h3
  have h4 := mul_left_cancel₀ (mul_ne_zero (nonz ζ hz) (nonz _ hzz)) h3
  have ew (z : K) : spec (3^a) z w = spec (3^a) z u - spec (3^a) z v := by
    simp only [spec,w,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact ⟨(ew _).trans (sub_eq_zero.mpr eq.symm),(ew _).trans (sub_eq_zero.mpr h4)⟩

end DC1397
namespace DC1397

lemma nine {K : Type} [Field K] [NumberField K] (a : ℕ) (ha : 2 ≤ a)
    (ζ : K) (hz : IsPrimitiveRoot ζ (3^a)) (w : ℕ → ℤ)
    (h1 : spec (3^a) ζ w = 0) (h2 : spec (3^a) ((ζ^3)⁻¹) w = 0) :
    ∀ j < (3^a)/9, ∀ i < 9, w (j+i*((3^a)/9)) = w j := by
  let m := 3^(a-1)
  have e : 3^a = 3*m := by unfold m; rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have ed : 3^a/3 = m := by rw [e,Nat.mul_div_cancel_left _ (by decide)]
  have h := triple a (by omega) ζ hz w h1
  rw [ed] at h
  rw [e] at h2
  have ht : IsPrimitiveRoot ((ζ^3)⁻¹) m := by
    have ht := (hz.pow_of_dvd (by decide : (3:ℕ) ≠ 0) ⟨m,e⟩).inv
    rw [ed] at ht
    exact ht
  have he := reduce _ ht.pow_eq_one w h h2
  have hp := triple (a-1) (by omega) _ ht w he
  have ep : m / 3 = 3^a/9 := by rw [←ed,Nat.div_div_eq_div_mul]
  have em : m = 3 * (3^a/9) := by
    rw [←ep]
    exact (Nat.mul_div_cancel' (show 3 ∣ m by
      unfold m; exact dvd_pow_self 3 (by omega))).symm
  change ∀ j < m/3, ∀ i < 3, w (j+i*(m/3)) = w j at hp
  rw [ep] at hp
  intro j hj i hi
  have bound : (i % 3) * (3^a/9) ≤ 2 * (3^a/9) := Nat.mul_le_mul_right _ (by omega)
  have low : j + i % 3 * (3^a/9) < m := by omega
  have heq : j + i*(3^a/9) = j + i % 3 * (3^a/9) + i/3 * m := by
    rw [em]
    have hd := congrArg (fun x : ℕ => x * (3^a/9)) (Nat.mod_add_div i 3)
    rw [← hd]
    ring
  rw [heq,h _ low _ (by omega),hp _ hj _ (by omega)]

end DC1397
namespace DC1397
variable {K : Type} [Field K]

lemma rot {n : ℕ} [NeZero n] (ζ : K) (hz : IsPrimitiveRoot ζ n) (u : ℕ → ℤ) (k : ℕ) :
    ζ^k * spec n ζ (fun j => u ((j+k) % n)) = spec n ζ u := by
  unfold spec
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.addRight (⟨k % n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) _ _ fun i => ?_
  change ζ^k * ((u ((i.val+k) % n) : K) * ζ^i.val) =
    (u ((i.val+k % n) % n) : K) * ζ^((i.val+k % n) % n)
  rw [Nat.add_mod_mod]
  rw [show ζ^((i.val+k) % n) = ζ^(i.val+k) by simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (i.val+k),pow_add]
  ring

lemma delta {n : ℕ} [NeZero n] (ζ : K) (hz : IsPrimitiveRoot ζ n) (x k : ℕ) (v : ℤ) :
    (∑ h ∈ Finset.range n, ((if x % n = (h+k) % n then v else 0 : ℤ) : K) * ζ^h)
      = (v : K) * ζ^x * (ζ^k)⁻¹ := by
  apply mul_left_cancel₀ (pow_ne_zero k (hz.ne_zero (NeZero.ne n)))
  have H := rot ζ hz (fun t => if x % n = t then v else 0) k
  unfold spec at H
  rw [H]
  simp only [apply_ite (Int.cast : ℤ → K),Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_range,Nat.mod_lt _ (NeZero.pos n),ite_true]
  rw [show ζ^(x % n) = ζ^x by rw [hz.eq_orderOf];exact pow_mod_orderOf _ _]
  field_simp [hz.ne_zero (NeZero.ne n)]

def corr (n b : ℕ) (u : ℕ → ℤ) (h : ℕ) :=
  ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, ∑ z ∈ Finset.range n,
  if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0

set_option maxHeartbeats 800000 in
lemma spec_corr {n : ℕ} [NeZero n] (ζ : K) (hz : IsPrimitiveRoot ζ n) (b : ℕ) (u : ℕ → ℤ) :
    spec n ζ (corr n b u) = spec n ζ u * spec n (ζ^(b-1)) u * spec n ((ζ^b)⁻¹) u := by
  unfold spec corr
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.mul_sum _ _ ((u x:K)*ζ^x),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [delta _ hz,Int.cast_mul,Int.cast_mul,pow_add,pow_mul,pow_mul,inv_pow]
  ring

theorem prod_eq (a : ℕ) (ha : 2 ≤ a) (ζ : K) (hz : IsPrimitiveRoot ζ (3^a))
    (u v : ℕ → ℤ) (b : ℕ) (heq : ∀ h ∈ Finset.range (3^a),
    corr (3^a) b u h - corr (3^a) b v h =
    corr (3^a) b u ((h+3^a/3) % (3^a)) - corr (3^a) b v ((h+3^a/3) % (3^a))) :
    spec (3^a) ζ u * spec (3^a) (ζ^(b-1)) u * spec (3^a) ((ζ^b)⁻¹) u =
    spec (3^a) ζ v * spec (3^a) (ζ^(b-1)) v * spec (3^a) ((ζ^b)⁻¹) v := by
  let n : ℕ := 3^a
  have hn : 3 ≤ n := by exact le_self_pow₀ (by decide) (by omega)
  let u' := corr n b u
  let v' := corr n b v
  let d := fun j => u' j - v' j
  have hp : ζ^(n/3) * spec n ζ d = spec n ζ d := by
    refine Eq.trans (congrArg (ζ^(n/3) * ·) ?_) (rot ζ hz d (n/3))
    exact Finset.sum_congr rfl fun j hj => congrArg (fun z : ℤ => (z : K) * ζ ^ j) (heq j hj)
  have hne : ζ^(n/3) ≠ 1 := by
    rw [Ne,hz.pow_eq_one_iff_dvd]
    exact fun h => (show n ≤ n/3 from Nat.le_of_dvd (by omega) h).not_gt (by omega)
  have e : spec n ζ d = 0 := (mul_eq_zero.mp
    (show (ζ^(n/3)-1) * spec n ζ d = 0 by rw [sub_mul,hp,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hne)
  rw [← spec_corr _ hz,← spec_corr _ hz]
  apply sub_eq_zero.mp
  simpa only [d,u',v',spec,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] using e

end DC1397

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Db05 : (open scoped Classical in
∀ N a : ℕ, 1024 ≤ N → Even N → 8 ∣ N → 2 ≤ a → 6*3^a ≤ N → N ≤ 8*3^a →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ x < X
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
∀ S T : Finset ℕ, S ⊆ R → T ⊆ R → eq S T 2 → eq S T 3 → S = T) := by
  intro N a hN hE h8 ha hlo hhi X I R n J u C eq S T hs ht h2 h3
  let K := CyclotomicField ((3:ℕ)^a) ℚ
  let : IsCyclotomicExtension {3^a} ℚ K := CyclotomicField.isCyclotomicExtension (3^a) ℚ
  let ζ := IsCyclotomicExtension.zeta (3^a) ℚ K
  have hz : IsPrimitiveRoot ζ (3^a) := IsCyclotomicExtension.zeta_spec (3^a) ℚ K
  have h0 : 4 ≤ u S 0 := by
    simp only [u,ite_true]
    split_ifs <;> norm_num
  have hu (W : Finset ℕ) (j : ℕ) (hj : j ≠ 0) : |u W j| ≤ 1 := by
    simp only [u,ite_eq_right hj,zero_add]
    split_ifs <;> norm_num
  have he := DC1397.spectral a ha ζ hz (u S) (u T) h0 (hu S) (hu T)
    (DC1397.prod_eq a ha ζ hz _ _ 2 h2) (DC1397.prod_eq a ha ζ hz _ _ 3 h3)
  exact DB1400.finish N a hN hE h8 ha hlo hhi S T hs ht
    (DC1397.nine a ha ζ hz (fun j => u S j-u T j) he.1 he.2)
