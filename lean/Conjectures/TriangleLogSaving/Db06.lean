import Mathlib
-- The cyclotomic and Fourier lemmas below are reused from our verified Db05 proof.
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

end DB1400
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
namespace DB1418
open DC1397

set_option maxHeartbeats 1300000 in
private lemma top {K : Type} [Field K] [NumberField K] (a : ℕ) (ha : 2 ≤ a)
    [IsCyclotomicExtension {3^a} ℚ K] (ζ : K) (hz : IsPrimitiveRoot ζ (3^a))
    (u v : ℕ → ℤ) (h0 : 4 ≤ u 0) (hu : ∀ j, j ≠ 0 → |u j| ≤ 1)
    (hv : ∀ j, j ≠ 0 → |v j| ≤ 1)
    (h2 : spec (3^a) ζ u * spec (3^a) (ζ^(2-1:ℕ)) u * spec (3^a) ((ζ^2)⁻¹) u =
          spec (3^a) ζ v * spec (3^a) (ζ^(2-1:ℕ)) v * spec (3^a) ((ζ^2)⁻¹) v) :
    ∀ j < (3^a) / 3, ∀ i < 3, u (j+i*((3^a) / 3)) - v (j+i*((3^a) / 3)) = u j - v j := by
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
  refine triple a (by omega) ζ hz (fun j => u j-v j) ?_
  simpa only [spec,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] using
    (sub_eq_zero.mpr eq.symm : spec (3^a) ζ u - spec (3^a) ζ v = 0)

def col (n x : ℕ) : Finset ℕ := {x, x+2*n/3,x+2*(2*n/3)}

set_option maxHeartbeats 2000000 in
theorem cols : (open scoped Classical in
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
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
∀ K D : ℕ, 1 ≤ K → (2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let _G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
∀ S T : Finset ℕ, S ⊆ F → T ⊆ F → same S T → eq S T 2 →
∃ B C : Finset ℕ, S \ T = B.biUnion (col n) ∧ T \ S = C.biUnion (col n) ∧
  (∀ x∈B, X ≤ 2*x ∧ x+2*(2*n/3)<X) ∧
  (∀ x∈C, X ≤ 2*x ∧ x+2*(2*n/3)<X)) := by
  intro N a hN _ h8 ha _ hn X I R n J u C eq F K D _ _ G same S T hs ht _ h2
  let KK := CyclotomicField ((3:ℕ)^a) ℚ
  let : IsCyclotomicExtension {3^a} ℚ KK := CyclotomicField.isCyclotomicExtension (3^a) ℚ
  let ζ := IsCyclotomicExtension.zeta (3^a) ℚ KK
  have hz : IsPrimitiveRoot ζ (3^a) := IsCyclotomicExtension.zeta_spec (3^a) ℚ KK
  have h0 : 4 ≤ u S 0 := by
    simp only [u,ite_true]
    split_ifs <;> norm_num
  have hu (W : Finset ℕ) (j : ℕ) (hj : j ≠ 0) : |u W j| ≤ 1 := by
    simp only [u,ite_eq_right hj,zero_add]
    split_ifs <;> norm_num
  have hper := top a ha ζ hz (u S) (u T) h0 (hu S) (hu T) (prod_eq a ha ζ hz _ _ 2 h2)
  let q := n/3
  have hn3 : n = 3*q := (Nat.mul_div_cancel' (dvd_pow_self 3 (by omega : a ≠ 0))).symm
  have hq : 0 < q := by have : 0 < n := pow_pos (by decide) _;omega
  let z (j : ℕ) := N/4+1+2*j
  have subF : F ⊆ R := @Finset.filter_subset ℕ (fun x => ¬∃ r : ℕ, r^2=x) (fun x => @instDecidableNot (∃ r : ℕ, r^2=x) (Classical.propDecidable _)) R
  have subS : S ⊆ R := hs.trans subF
  have subT : T ⊆ R := ht.trans subF
  have idx (x) (hx : x ∈ R) : ∃ j < n, x = z j := by
    obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hx
    have hI := (Finset.mem_filter.mp hi).2
    unfold X at hI
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    let j := (x - (N/4+1))/2
    refine ⟨j,by unfold j n; omega,?_⟩
    unfold j z
    omega
  have val (j : ℕ) :
      (z j ∈ S \ T ↔ u S j-u T j = 2) ∧ (z j ∈ T \ S ↔ u S j-u T j = -2) := by
    by_cases h : z j ∈ R
    · by_cases hS : z j ∈ S <;> by_cases hT : z j ∈ T <;>
      unfold z at h hS hT ⊢ <;> norm_num [u,h,hS,hT]
    · have hS : z j ∉ S := fun e => h (subS e)
      have hT : z j ∉ T := fun e => h (subT e)
      unfold z at h hS hT ⊢
      norm_num [u,h,hS,hT]
  have block (W : Finset ℕ) (sub : W ⊆ R) (b : ℤ)
      (ev : ∀ j, z j ∈ W ↔ u S j - u T j = b) :
      ∃ B : Finset ℕ, W = B.biUnion (col n) ∧ ∀ x ∈ B, X ≤ 2*x ∧ x+2*(2*n/3)<X := by
    let B := ((Finset.range q).filter fun j => z j ∈ W).image z
    have all (j : ℕ) (hj : j < q) (i) (hi : i < 3) : z (j+i*q) ∈ W ↔ z j ∈ W := by
      rw [ev,ev,hper j hj i hi]
    have last (j : ℕ) : z (j+2*q) = z j+2*(2*n/3) := by unfold z; omega
    have mid (j : ℕ) : z (j+1*q) = z j+2*n/3 := by unfold z; omega
    refine ⟨B,?_,?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := idx x (sub hx)
        have hi : j/q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
        have e := all (j % q) (Nat.mod_lt _ hq) _ hi
        rw [Nat.mod_add_div'] at e
        refine Finset.mem_biUnion.mpr ⟨z (j % q),Finset.mem_image.mpr
          ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),e.mp hx⟩,rfl⟩,?_⟩
        rcases Nat.lt_or_ge j q with h|h
        · simp [col,Nat.mod_eq_of_lt h]
        · simp only [col,Finset.mem_insert,Finset.mem_singleton,z]
          rw [Nat.mod_eq_sub_mod h]
          by_cases h' : j-q < q
          · rw [Nat.mod_eq_of_lt h']
            omega
          · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
            omega
      · intro hx
        obtain ⟨y,hy,h⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hj,hW⟩ := Finset.mem_filter.mp hj
        have lt := Finset.mem_range.mp hj
        simp only [col,Finset.mem_insert,Finset.mem_singleton,← last,← mid] at h
        rcases h with rfl|rfl|rfl
        · exact hW
        · exact (all j lt _ (by decide : 1 < 3)).mpr hW
        · exact (all j lt _ (by decide : 2 < 3)).mpr hW
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hj,hW⟩ := Finset.mem_filter.mp hj
      have h := sub ((all j (Finset.mem_range.mp hj) _ (by decide : 2 < 3)).mpr hW)
      rw [last] at h
      have hI := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      exact ⟨by unfold X z; omega,hI.2⟩
  obtain ⟨B,hB,eB⟩ := block (S \ T) (Finset.sdiff_subset.trans subS) 2 (fun j => (val j).1)
  obtain ⟨A,hA,eA⟩ := block (T \ S) (Finset.sdiff_subset.trans subT) (-2) (fun j => (val j).2)
  exact ⟨B,A,hB,hA,eB,eA⟩
end DB1418

namespace DB1418

private lemma semi {x : ℕ} (hx : 1 < x) (hr : x < x.minFac^3)
    (hs : ¬∃ r : ℕ, r^2 = x) (hn : ¬x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p*q = x := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime hx.ne'
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p < q := by
    apply lt_of_le_of_ne (Nat.minFac_le_div (by omega) hn)
    exact fun e => hs ⟨p,by rw [sq]; exact (congrArg (p*·) e).trans he⟩
  refine ⟨p,q,hp,?_,hpq,he⟩
  by_contra hq
  have qpos : 0 < q := hp.pos.trans hpq
  have qp : q.minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hm : p ≤ q.minFac := Nat.minFac_le_of_dvd qp.two_le
    ((Nat.minFac_dvd q).trans (show q ∣ x from ⟨p,(mul_comm q p).trans he |>.symm⟩))
  have hb : p^2 ≤ q := (Nat.pow_le_pow_left hm _).trans (Nat.minFac_sq_le_self qpos hq)
  have h₃ : p^3 ≤ x := by rw [pow_succ',←he]; exact Nat.mul_le_mul_left p hb
  exact hr.not_ge h₃

private def sat (D : ℕ) (c : ℚ) (d : ℕ) : ℚ := min ((D:ℚ)/d) (3/2*c)
def wt (D : ℕ) (c : ℚ) (x : ℕ) : ℚ :=
  ∏ d ∈ (Finset.Icc 1 D).filter Nat.Prime, if d ∣ x then sat D c d else 1

lemma balance (D : ℕ) (c : ℚ) (hD : 1 ≤ D) (S T : Finset ℕ)
    (he : ∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) :
    (S \ T).card = (T \ S).card ∧
    (∏ x ∈ S \ T, wt D c x) = ∏ x ∈ T \ S, wt D c x := by
  constructor
  · exact Finset.card_sdiff_eq_card_sdiff_iff.mpr (by
      simpa using he 1 (Finset.mem_Icc.mpr ⟨le_rfl,hD⟩))
  unfold wt
  rw [Finset.prod_comm,Finset.prod_comm (s := T \ S)]
  refine Finset.prod_congr rfl fun d hd => ?_
  have sub (U V : Finset ℕ) : ((U \ V).filter fun x => d ∣ x) =
      (U.filter fun x => d ∣ x) \ (V.filter fun x => d ∣ x) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [←Finset.prod_filter,←Finset.prod_filter,Finset.prod_const,Finset.prod_const,sub,sub,
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (he _ (Finset.mem_filter.mp hd).1)]

lemma wtPrime {X D x : ℕ} (c : ℚ) (hD : 2*D < X) (hx : X ≤ 2*x) (hp : x.Prime) :
    wt D c x = 1 := by
  apply Finset.prod_eq_one
  intro d hd
  obtain ⟨hd,hpd⟩ := Finset.mem_filter.mp hd
  have hdD := (Finset.mem_Icc.mp hd).2
  exact ite_eq_right fun h => by have := (Nat.prime_dvd_prime_iff_eq hpd hp).mp h; omega

private lemma wtMul {D p q : ℕ} (c : ℚ) (hp : p.Prime) (hq : q.Prime)
    (hne : p < q) (hD : p ≤ D) :
    wt D c (p*q) = sat D c p * (if q ≤ D then sat D c q else 1) := by
  let S := (Finset.Icc 1 D).filter Nat.Prime
  have pm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hD⟩,hp⟩
  have qm : q ∈ S ↔ q ≤ D := by simp [S,hq,show 1 ≤ q from hq.pos]
  calc
    _ = ∏ d ∈ S, (if d = p then sat D c d else 1) *
                 (if d = q then sat D c d else 1) := by
        apply Finset.prod_congr rfl
        intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        simp only [hd'.dvd_mul,Nat.prime_dvd_prime_iff_eq hd' hp,Nat.prime_dvd_prime_iff_eq hd' hq]
        by_cases ep : d = p
        · simp [ep,hne.ne]
        · simp [ep]
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq',ite_eq_left pm];simp only [qm]


set_option maxHeartbeats 900000 in
lemma wtSemi {X D x : ℕ} (c : ℚ) (hc : 1 ≤ c) (he : c*X = (D:ℚ)^2)
    (hD : X ≤ D^2) (hx : 1 < x) (hX : x < X)
    (hr : x < x.minFac^3) (hs : ¬∃ r : ℕ, r^2 = x) (hn : ¬x.Prime)
    (a b : ℚ) (_ha : 1 ≤ a) (ha' : a ≤ 3/2) (hb : 3/2 ≤ b)
    (hu : a*x ≤ X) (hv : (X:ℚ) ≤ b*x) :
    a*c ≤ wt D c x ∧ wt D c x ≤ b*c := by
  obtain ⟨p,q,hp,hq,hpq,hpqx⟩ := semi hx hr hs hn
  have pd : p ≤ D := by
    by_contra! ht
    have h := Nat.mul_le_mul ht.le (ht.trans hpq).le
    rw [←sq,hpqx] at h
    omega
  have cp : 0 ≤ c := by linarith
  have p0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  have q0 : (0:ℚ) < q := by exact_mod_cast hq.pos
  have x0 : (0:ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have w : ((D:ℚ) / p) * ((D:ℚ) / q) * x = (D:ℚ)^2 := by
    rw [←hpqx,Nat.cast_mul]; field_simp
  have low : a*c ≤ ((D:ℚ)/p)*((D:ℚ)/q) := by
    apply le_of_mul_le_mul_right _ x0
    rw [w,←he,mul_comm a,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu cp
  have top : ((D:ℚ)/p)*((D:ℚ)/q) ≤ b*c := by
    apply le_of_mul_le_mul_right _ x0
    rw [w,←he,mul_comm b,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv cp
  rw [←hpqx,wtMul c hp hq hpq pd]
  have cap : (1:ℚ) ≤ 3/2*c := by linarith
  have ai : a*c ≤ 3/2*c := mul_le_mul_of_nonneg_right ha' cp
  have bi : 3/2*c ≤ b*c := mul_le_mul_of_nonneg_right hb cp
  have pp : (1:ℚ) ≤ (D:ℚ)/p := (one_le_div p0).mpr (by exact_mod_cast pd)
  unfold sat
  by_cases e : q ≤ D
  · rw [ite_eq_left e]
    have qq : (1:ℚ) ≤ (D:ℚ)/q := (one_le_div q0).mpr (by exact_mod_cast e)
    have mq := le_min qq cap
    constructor
    · by_cases a1 : (D:ℚ)/p ≤ 3/2*c
      · rw [min_eq_left a1]
        by_cases a2 : (D:ℚ)/q ≤ 3/2*c
        · rwa [min_eq_left a2]
        · rw [min_eq_right (le_of_not_ge a2)]
          exact ai.trans (le_mul_of_one_le_left (by positivity) pp)
      · rw [min_eq_right (le_of_not_ge a1)]
        exact ai.trans (le_mul_of_one_le_right (by positivity) mq)
    · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (zero_le_one.trans mq) (zero_le_one.trans pp)).trans top
  · rw [ite_eq_right e,mul_one]
    have qle : (D:ℚ)/q ≤ 1 := (div_le_one q0).mpr (by exact_mod_cast (le_of_not_ge e))
    exact ⟨le_min (low.trans (mul_le_of_le_one_right (zero_le_one.trans pp) qle)) ai,
      (min_le_right _ _).trans bi⟩
end DB1418

namespace DB1418
theorem prodBound (X n : ℕ) (hx : 0 < X) (hn : X ≤ 6*(2*n/3)) (B S : Finset ℕ)
    (hs : S = B.biUnion (col n))
    (hb : ∀ x ∈ B, X ≤ 2*x ∧ x+2*(2*n/3)<X)
    (c : ℚ) (hc : 1 ≤ c) (w : ℕ → ℚ)
    (hpr : ∀ x ∈ S, x.Prime → w x = 1)
    (hsemi : ∀ x ∈ S, ¬x.Prime → ∀ a b : ℚ, 1 ≤ a → a ≤ 3/2 →
      3/2 ≤ b → a*x ≤ X → (X:ℚ) ≤ b*x → a*c ≤ w x ∧ w x ≤ b*c) :
    let W := ∏ x ∈ S, w x
    let g := (S.filter Nat.Prime).card
    S.card = 3*B.card ∧ (9/5*c^3)^B.card ≤ W*(3/2*c)^g ∧ W*(2*c)^g ≤ (8*c^3)^B.card ∧
      W*(3/2*c)^g ≤ (9/2*c^3)^B.card := by
  intro W g
  let d := 2*n/3
  have hd : 0 < d := by unfold d; omega
  change X ≤ 6*d at hn
  change ∀ x ∈ B, X ≤ 2*x ∧ x + 2*d < X at hb
  have colmem (x z : ℕ) : z ∈ col n x ↔ z = x ∨ z = x+d ∨ z = x+2*d := by
    simp [col,d]
  have disj : Set.PairwiseDisjoint (↑B) (col n) := by
    intro x hx y hy ne
    rw [Function.onFun,Finset.disjoint_left]
    intro z hzx hzy
    have a := hb x hx
    have b := hb y hy
    have e := (colmem x z).mp hzx
    have f := (colmem y z).mp hzy
    omega
  have split (x : ℕ) : col n x = {x,x+d,x+2*d} := rfl
  have na (x : ℕ) : x ∉ ({x+d,x+2*d} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have nb (x : ℕ) : x+d ∉ ({x+2*d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard (x : ℕ) : (col n x).card = 3 := by
    rw [split,Finset.card_insert_of_notMem (na x),Finset.card_insert_of_notMem (nb x),
      Finset.card_singleton]
  have cc : S.card = 3 * B.card := by
    rw [hs,Finset.card_biUnion disj]
    simp [hcard,Nat.mul_comm]
  let F := fun (u : ℚ) (x : ℕ) => w x * if x.Prime then (u*c) else 1
  have fp (u : ℚ) : W*(u*c)^g = ∏ x ∈ B, ∏ z ∈ col n x, F u z := by
    rw [← Finset.prod_biUnion disj,← hs]
    unfold W F g
    rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const]
  have pos : 0 ≤ c := by linarith
  have point (x : ℕ) (hm : x ∈ S) (a b : ℚ)
      (ha : 1 ≤ a) (ha' : a ≤ 3/2) (hb : 3/2 ≤ b) (hb' : b ≤ 2)
      (h1 : a*x ≤ X) (h2 : (X:ℚ) ≤ b*x) :
      a*c ≤ F (3/2) x ∧ F (3/2) x ≤ b*c ∧ 0 ≤ F 2 x ∧ F 2 x ≤ 2*c := by
    by_cases h : x.Prime
    · simp only [F,hpr x hm h, h,ite_true, one_mul]
      exact ⟨mul_le_mul_of_nonneg_right ha' pos,mul_le_mul_of_nonneg_right hb pos,
        by positivity,le_rfl⟩
    · simp only [F,h,ite_false,mul_one]
      have he := hsemi x hm h a b ha ha' hb h1 h2
      exact ⟨he.1,he.2,(mul_nonneg (by linarith : 0 ≤ a) pos).trans he.1,
        he.2.trans (mul_le_mul_of_nonneg_right hb' pos)⟩
  have bounds (x : ℕ) (hxb : x ∈ B) :
      9/5*c^3 ≤ ∏ z ∈ col n x, F (3/2) z ∧
      (∏ z ∈ col n x, F (3/2) z) ≤ 9/2*c^3 ∧
      0 ≤ ∏ z ∈ col n x, F 2 z ∧
      (∏ z ∈ col n x, F 2 z) ≤ 8*c^3 := by
    have mem (z : ℕ) (hz : z = x ∨ z = x+d ∨ z = x+2*d) : z ∈ S := by
      rw [hs]
      exact Finset.mem_biUnion.mpr ⟨x,hxb,(colmem x z).mpr hz⟩
    obtain ⟨hx1,hx2⟩ := hb _ hxb
    have hx0 := (show (X:ℚ) ≤ 2*x by exact_mod_cast hx1)
    have hdx := (show (x:ℚ)+2*d < X by exact_mod_cast hx2)
    have hdn := (show (X:ℚ) ≤ 6*d by exact_mod_cast hn)
    have A := point x (mem _ (Or.inl rfl)) (3/2) 2
      (by norm_num) le_rfl (by norm_num) le_rfl (by linarith) hx0
    have B := point (x+d) (mem _ (Or.inr (Or.inl rfl))) (6/5) (3/2)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith)
    have C := point (x+2*d) (mem _ (Or.inr (Or.inr rfl))) 1 (3/2)
      le_rfl (by norm_num) le_rfl (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith)
    have triple (u : ℚ) : (∏ z ∈ col n x, F u z) = F u x * (F u (x+d) * F u (x+2*d)) := by
      rw [split,Finset.prod_insert (na x),Finset.prod_insert (nb x),Finset.prod_singleton]
    rw [triple,triple]
    have hA := (show 0 ≤ (3/2:ℚ)*c by positivity).trans A.1
    have hB := (show 0 ≤ (6/5:ℚ)*c by positivity).trans B.1
    have hC := (show 0 ≤ 1*c by positivity).trans C.1
    refine ⟨?_,?_,mul_nonneg A.2.2.1 (mul_nonneg B.2.2.1 C.2.2.1),?_⟩
    · rw [show 9/5*c^3 = (3/2*c) * (6/5*c * (1*c)) by ring]
      gcongr
      · exact A.1
      · exact B.1
      · exact C.1
    · rw [show 9/2*c^3 = (2*c)* (3/2*c * (3/2*c)) by ring]
      gcongr
      · exact A.2.1
      · exact B.2.1
      · exact C.2.1
    · rw [show 8*c^3 = (2*c)* (2*c * (2*c)) by ring]
      exact mul_le_mul A.2.2.2 (mul_le_mul B.2.2.2 C.2.2.2 C.2.2.1 (by positivity))
        (mul_nonneg B.2.2.1 C.2.2.1) (by positivity)
  rw [fp,fp]
  refine ⟨cc,?_,?_,?_⟩
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x h => (bounds x h).1
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun x h => (bounds x h).2.2.1) fun x h => (bounds x h).2.2.2
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun x h => (show 0 ≤ 9/5*c^3 by positivity).trans
      (bounds x h).1) fun x h => (bounds x h).2.1
end DB1418


namespace DB1418
set_option maxHeartbeats 1300000 in
theorem arith (X D m g δ K : ℕ) (hx : 0 < X) (hk : 1 ≤ K) (hd : 2^(K-1)*X ≤ D^2)
    (hm : 0 < m) (_hp : 0 < δ) (W : ℚ) :
    let c := (D:ℚ)^2/X
    (9/5*c^3)^m ≤ W*(3/2*c)^g →
    W*(2*c)^(g+δ) ≤ (8*c^3)^m →
    W*(3/2*c)^(g+δ) ≤ (9/2*c^3)^m →
    9^m*4^g*(2*D^2)^δ ≤ 40^m*3^g*X^δ ∧ (δ=1 → K+2 ≤ 3*m) := by
  intro c h₁ h₂ h₃
  have hc0 : (2:ℚ)^(K-1) ≤ c := (le_div_iff₀ (by positivity : (0:ℚ)<X)).mpr (by exact_mod_cast hd)
  have hc : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have cx : c*X = D^2 := div_mul_cancel₀ _ (by positivity : (X:ℚ) ≠ 0)
  constructor
  · have he : (9/5*c^3)^m * (2*c)^(g+δ) ≤ (8*c^3)^m * (3/2*c)^g := calc
      _ ≤ W*(3/2*c)^g*(2*c)^(g+δ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = W*(2*c)^(g+δ)*(3/2*c)^g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
    have res : (9:ℚ)^m*4^g*(2*(D:ℚ)^2)^δ ≤ 40^m*3^g*(X:ℚ)^δ := by
      apply le_of_mul_le_mul_left _ (show 0 < (c^3)^m*c^g by positivity)
      rw [← cx]
      calc
        _ = ((9/5*c^3)^m * (2*c)^(g+δ)) * (5^m*2^g*(X:ℚ)^δ) := by
          rw [show (9:ℚ)^m = (9/5)^m * 5^m by rw [← mul_pow]; norm_num,
            show (4:ℚ)^g = 2^g * 2^g by rw [← mul_pow]; norm_num]
          simp only [pow_add,mul_pow]
          ring
        _ ≤ ((8*c^3)^m * (3/2*c)^g) * (5^m*2^g*(X:ℚ)^δ) := by gcongr
        _ = _ := by
          rw [show (40:ℚ)^m = 8^m * 5^m by rw [← mul_pow]; norm_num,
            show (3:ℚ)^g = (3/2)^g * 2^g by rw [← mul_pow]; norm_num]
          simp only [mul_pow]
          ring
    exact_mod_cast res
  · intro e
    subst δ
    rw [pow_succ] at h₃
    have he : (9/5*c^3)^m * (3/2*c) ≤ (9/2*c^3)^m := calc
      _ ≤ W*(3/2*c)^g*(3/2*c) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ _ := by rw [mul_assoc];exact h₃
    have h : 3/2*c ≤ (5/2:ℚ)^m := by
      apply le_of_mul_le_mul_left _ (show 0 < (9/5*c^3)^m by positivity)
      rw [← mul_pow,show 9/5*c^3*(5/2) = 9/2*c^3 by ring]
      exact he
    have small : (5/2:ℚ)^m ≤ 5/2*8^(m-1) := by
      calc
        _ = (5/2:ℚ) * (5/2)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
        _ ≤ _ := by gcongr; norm_num
    have final : (2:ℚ)^(K+1) < 2^(3*m) := calc
      _ = (2:ℚ)^(K-1)*4 := by rw [show K+1=K-1+2 by omega,pow_add];ring
      _ ≤ c*4 := by gcongr
      _ < 8*8^(m-1) := by linarith [show 0 < (8:ℚ)^(m-1) by positivity]
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hm,pow_mul];norm_num
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp final
end DB1418


theorem Conjectures.TriangleLogSaving.Db06 : (open scoped Classical in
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
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
∀ K D : ℕ, 1 ≤ K → (2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
∀ S T : Finset ℕ, S ⊆ F → T ⊆ F → same S T → eq S T 2 →
let g := G (S \ T)
∀ δ : ℕ, 0 < δ → G (T \ S) = g+δ →
 ∃ m : ℕ, (S \ T).card = 3*m ∧
  9^m * 4^g * (2*D^2)^δ ≤ 40^m * 3^g * X^δ ∧
  (δ=1 → K+2 ≤ (S \ T).card)) := by
  classical
  intro N a hN he h8 ha hn hn' X I R n J u C eq F K D hk hd G same S T hs ht hst heq g δ hδ hg
  obtain ⟨B,E,hb,he',hb',he''⟩ :=
    DB1418.cols N a hN he h8 ha hn hn' K D hk hd S T hs ht hst heq
  obtain ⟨dx,dl,_⟩ := hd
  have hx : 0 < X := by omega
  have hD : X ≤ D^2 := calc
    X ≤ 2^(K-1)*X := Nat.le_mul_of_pos_left X (by positivity)
    _ ≤ _ := dl
  have pos : 0 < D := by
    by_contra! h
    have e : D = 0 := by omega
    rw [e] at hD
    norm_num at hD
    omega
  let c := (D:ℚ)^2/X
  have hxq : (0:ℚ) < X := by exact_mod_cast hx
  have hc : 1 ≤ c := (one_le_div hxq).mpr (by exact_mod_cast hD)
  have hc' : c*X = (D:ℚ)^2 := div_mul_cancel₀ _ hxq.ne'
  have nn : X ≤ 6*(2*n/3) := by
    have dv : 3 ∣ n := dvd_pow_self _ (by omega)
    have hh := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv 2)
    change N ≤ 8*n at hn'
    omega
  let w := DB1418.wt D c
  have data (x : ℕ) (h : x ∈ F) :
      X ≤ 2*x ∧ 1 < x ∧ x < X ∧ x < x.minFac^3 ∧ ¬∃ r : ℕ, r^2 = x := by
    obtain ⟨h,hh⟩ := (@Finset.mem_filter ℕ (fun x => ¬∃ r : ℕ, r^2 = x) (fun x => @instDecidableNot (∃ r : ℕ, r^2=x) (Classical.propDecidable _)) R x).mp h
    obtain ⟨h,_,h₁⟩ := Finset.mem_filter.mp h
    obtain ⟨_,h₂,h₃⟩ := Finset.mem_filter.mp h
    exact ⟨by omega,by omega,h₃,by omega,hh⟩
  have pr (x : ℕ) (h : x ∈ F) (hp : x.Prime) : w x = 1 :=
    DB1418.wtPrime c dx (data _ h).1 hp
  have sem (x : ℕ) (h : x ∈ F) (np : ¬x.Prime) :
      ∀ a b : ℚ, 1 ≤ a → a ≤ 3/2 → 3/2 ≤ b → a*x ≤ X → (X:ℚ) ≤ b*x →
        a*c ≤ w x ∧ w x ≤ b*c := by
    obtain ⟨_,hh,hx',hr,ns⟩ := data _ h
    exact DB1418.wtSemi c hc hc' hD hh hx' hr ns np
  obtain ⟨cnt,lo,_⟩ := DB1418.prodBound X n hx nn B (S \ T) hb hb' c hc w
    (fun x h => pr x (hs (Finset.mem_sdiff.mp h).1))
    (fun x h => sem x (hs (Finset.mem_sdiff.mp h).1))
  obtain ⟨cnt',_,up,up'⟩ := DB1418.prodBound X n hx nn E (T \ S) he' he'' c hc w
    (fun x h => pr x (ht (Finset.mem_sdiff.mp h).1))
    (fun x h => sem x (ht (Finset.mem_sdiff.mp h).1))
  obtain ⟨card,bal⟩ := DB1418.balance D c pos S T hst
  have e : E.card = B.card := by omega
  have mpos : 0 < B.card := by
    have : G (T \ S) ≤ (T \ S).card := Finset.card_filter_le _ _
    omega
  change (∏ x ∈ S \ T, w x) = ∏ x ∈ T \ S, w x at bal
  change ((T \ S).filter Nat.Prime).card = g+δ at hg
  rw [e,hg,←bal] at up up'
  refine ⟨B.card,cnt,?_⟩
  rw [cnt]
  exact DB1418.arith X D B.card g δ K hx hk dl mpos hδ (∏ x ∈ S \ T, w x) lo up up'
