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
namespace DA1407
open DC1397
lemma shift {K : Type} [Field K] [NumberField K] {n : ℕ} [IsCyclotomicExtension {n} ℚ K]
    (hn : 1 < n) (ho : Odd n) (ζ : K) (hz : IsPrimitiveRoot ζ n) (u v : ℕ → ℤ)
    (he : spec n ζ u ^ 2 * spec n ((ζ^2)⁻¹) u = spec n ζ v ^ 2 * spec n ((ζ^2)⁻¹) v) :
    ∃ k < n, spec n ζ (fun j => u j - v ((j+k) % n)) = 0 := by
  let : NeZero n := ⟨by omega⟩
  by_cases hu : spec n ζ u = 0
  · refine ⟨0, by omega, DC1397.shift ζ hz _ _ 0 (by omega) ?_⟩
    rw [hu,mul_zero]
    by_contra hv
    obtain ⟨r,_,heq⟩ := ratio hz ho v u hv he.symm
    exact mul_ne_zero (pow_ne_zero r (hz.ne_zero (NeZero.ne n))) hv (heq.symm.trans hu)
  · obtain ⟨r,hr,heq⟩ := ratio hz ho u v hu he
    exact ⟨r,hr,DC1397.shift ζ hz u v r hr heq⟩
end DA1407

namespace DC1397

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma periodic_zero {n m : ℕ} (hm : 0 < m) (h : m < n) (hd : m ∣ n)
    (ζ : K) (hz : IsPrimitiveRoot ζ n) (u : ℕ → ℤ) :
    spec n ζ (fun j => u (j % m)) = 0 := by
  obtain ⟨p, rfl⟩ := hd
  have geom : (∑ i ∈ Finset.range p, (ζ ^ m) ^ i) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hm.ne' h))
    rw [zero_mul,geom_sum_mul,←pow_mul,hz.pow_eq_one,sub_self]
  have aux (k : ℕ) : spec (m*k) ζ (fun j => u (j % m)) =
      (∑ i ∈ Finset.range k, (ζ ^ m) ^ i) * spec m ζ u := by
    induction k with
    | zero => simp [spec]
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,add_mul,←ih]
      unfold spec
      rw [Finset.sum_range_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have em : (m*k+j) % m = j := by
        rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
      simp only [em,pow_add,pow_mul]
      ring
  rw [aux,geom,zero_mul]

set_option maxHeartbeats 900000 in
lemma period_iff {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (ζ : K)
    (hz : IsPrimitiveRoot ζ (p^a)) (u : ℕ → ℤ) :
    spec (p^a) ζ u = 0 ↔ ∀ j < p^a/p, ∀ i < p, u (j+i*(p^a/p)) = u j := by
  let n := p^a
  let m := p^a/p
  have hme : m = p^(a-1) := by
    unfold m
    conv_lhs =>
      rw [show p^a = p*p^(a-1) from (pow_succ' p (a-1)).symm.trans
        (by rw [Nat.sub_add_cancel ha]) |>.symm]
    exact Nat.mul_div_cancel_left _ hp.pos
  have en : m*p = n := by
    unfold n
    rw [hme,←pow_succ,Nat.sub_add_cancel ha]
  have hm : 0 < m := hme.symm ▸ pow_pos hp.pos _
  have hmn : m < n := en ▸ (lt_mul_of_one_lt_right hm hp.one_lt)
  have ep := periodic_zero hm hmn (show m ∣ n from ⟨p,en.symm⟩) ζ hz u
  change spec n ζ u = 0 ↔ ∀ j < m, ∀ i < p, u (j+i*m) = u j
  constructor
  · intro he
    let : NeZero n := ⟨by omega⟩
    have hdeg : (minpoly ℚ ζ).natDegree = n-m := by
      rw [← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)),
        Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp ha,← hme, Nat.mul_sub, en, Nat.mul_one]
    let c (j : ℕ) := u j - u (j % m)
    have hzero : spec n ζ c = 0 := by
      have H : spec n ζ c = spec n ζ u - spec n ζ (fun j => u (j % m)) := by
        simp only [spec,c,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
      rw [H,he,ep,sub_self]
    have hi : (∑ j ∈ Finset.range m, (c j : K) * ζ ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [c,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    have hs : (∑ j ∈ Finset.range (n-m), (c (m+j) : K) * ζ ^ j) = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero m (hz.ne_zero (by omega)))
      unfold spec at hzero
      nth_rw 1 [show n = m + (n-m) by omega] at hzero
      rw [Finset.sum_range_add,hi,zero_add] at hzero
      rw [zero_mul,Finset.sum_mul,← hzero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    have li := linearIndependent_pow (K := ℚ) ζ
    rw [hdeg] at li
    have ht : (∑ j : Fin (n-m), (c (m+j.val) : ℚ) • ζ ^ j.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (c (m+j) : ℚ) • ζ ^ j)]
      simpa only [Algebra.smul_def,map_intCast] using hs
    intro j hj i hi
    by_cases h : i = 0
    · simp [h]
    have hl : m ≤ i*m := Nat.le_mul_of_pos_left m (by omega)
    have hr : j+i*m < n := by
      have hh := Nat.mul_le_mul_left m (show i+1 ≤ p by omega)
      rw [Nat.mul_succ,en,Nat.mul_comm m i] at hh
      omega
    have h0 := Fintype.linearIndependent_iff.mp li (fun t => (c (m+t.val) : ℚ)) ht
      ⟨j+i*m-m,by omega⟩
    have h1 : c (m+(j+i*m-m)) = 0 := by exact_mod_cast h0
    rw [show m+(j+i*m-m) = j+i*m by omega] at h1
    simpa only [c,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj,sub_eq_zero] using h1
  · intro h
    rw [← ep]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi : j/m < p := (Nat.div_lt_iff_lt_mul hm).mpr
      (by rw [Nat.mul_comm,en];exact Finset.mem_range.mp hj)
    have e := h (j % m) (Nat.mod_lt _ hm) (j/m) hi
    rw [Nat.mul_comm (j/m) m,Nat.mod_add_div] at e
    rw [e]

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

end DC1397
namespace DA1407
open DC1397
set_option maxHeartbeats 1500000 in
theorem aux {K : Type} [Field K] [NumberField K] (p a : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (ha : 1 ≤ a) [IsCyclotomicExtension {p^a} ℚ K]
    (ζ : K) (hz : IsPrimitiveRoot ζ (p^a))
    (per : ∀ ξ : K, IsPrimitiveRoot ξ (p^a) → ∀ w : ℕ → ℤ,
      spec (p^a) ξ w = 0 ↔ ∀ j < p^a/p, ∀ i < p, w (j+i*(p^a/p)) = w j)
    (u v : ℕ → ℤ) :
    let n := p^a
    let q := n/p
    (∀ h ∈ Finset.range n, corr n 2 u h - corr n 2 v h =
        corr n 2 u ((h+q) % n) - corr n 2 v ((h+q) % n)) ↔
    ∃ k < n, ∀ j < q, ∀ i < p, u (j+i*q) - v ((j+i*q+k) % n) = u j - v ((j+k) % n) := by
  intro n q
  have hn : 1 < n := one_lt_pow₀ hp.one_lt (by omega)
  have hq : n = p*q := (Nat.mul_div_cancel' (dvd_pow_self p (by omega))).symm
  have hpos : 0 < q := Nat.div_pos (le_self_pow₀ hp.pos (by omega)) hp.pos
  have hlt : q < n := Nat.div_lt_self (by omega) hp.one_lt
  have odd : Odd n := Odd.pow (hp.odd_of_ne_two (by omega))
  let _ : NeZero (p^a) := ⟨by exact (show 0 < n by omega).ne'⟩
  let ρ := (ζ^2)⁻¹
  have hr : IsPrimitiveRoot ρ n := (hz.pow_of_coprime 2 (by change Nat.Coprime 2 n; simp [odd])).inv
  let d := fun h => corr n 2 u h - corr n 2 v h
  have ed : spec n ζ d =
      spec n ζ u ^ 2 * spec n ρ u - spec n ζ v ^ 2 * spec n ρ v := by
    have h (w : ℕ → ℤ) : spec n ζ (corr n 2 w) = spec n ζ w ^ 2 * spec n ρ w := by
      simpa only [ρ,show (2-1:ℕ)=1 by decide,pow_one,sq] using spec_corr ζ hz 2 w
    rw [← h,← h]
    simp only [d,spec,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  constructor
  · intro he
    have e : ζ^q * spec n ζ d = spec n ζ d := by
      refine Eq.trans (congrArg (ζ^q * ·) ?_) (rot ζ hz d q)
      exact Finset.sum_congr rfl fun j hj => congrArg (fun z : ℤ => (z : K) * ζ ^ j) (he j hj)
    have h0 : spec n ζ d = 0 :=
      (mul_eq_zero.mp (show (ζ^q-1)*spec n ζ d = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
        (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hpos.ne' hlt))
    obtain ⟨k,hk,hk'⟩ := DA1407.shift hn odd ζ hz u v (sub_eq_zero.mp (ed.symm.trans h0))
    exact ⟨k,hk,(per ζ hz _).mp hk'⟩
  · rintro ⟨k,_,h⟩
    have ep (ξ : K) (hξ : IsPrimitiveRoot ξ n) : spec n ξ v = ξ^k * spec n ξ u := by
      have e := (per ξ hξ (fun j => u j - v ((j+k) % n))).mpr h
      have ee : spec n ξ u = spec n ξ (fun j => v ((j+k) % n)) := by
        apply sub_eq_zero.mp
        simpa only [spec,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] using e
      rw [ee,rot ξ hξ]
    have he : spec n ζ d = 0 := by
      rw [ed,ep ζ hz,ep ρ hr]
      have hζ : ζ ≠ 0 := hz.ne_zero (by exact NeZero.ne _)
      simp only [ρ,inv_pow,← pow_mul, Nat.mul_comm 2 k]
      rw [mul_pow,← pow_mul,Nat.mul_comm k 2]
      field_simp
      ring
    have hh := (per ζ hz d).mp he
    have e (x : ℕ) (hx : x < n) : d x = d (x % q) := by
      have hdiv : x/q < p := (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [← hq])
      have e0 : d (x % q+x/q*q) = d (x % q) := hh (x % q) (Nat.mod_lt x hpos) (x/q) hdiv
      rwa [Nat.mod_add_div'] at e0
    intro x hx
    change d x = d ((x+q) % n)
    rw [e x (Finset.mem_range.mp hx),e _ (Nat.mod_lt _ (by omega)),
      Nat.mod_mod_of_dvd _ (show q ∣ n from ⟨p,by rw [Nat.mul_comm]; exact hq⟩),
      Nat.add_mod_right]

end DA1407
theorem DA1407.equiv (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a) (u v : ℕ → ℤ) :
    let n := p^a
    let I := Finset.range n
    let D := fun (w : ℕ → ℤ) (b h : ℕ) =>
      ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I, if (x+(b-1)*y) % n = (h+b*z) % n then w x*w y*w z else 0
    let q := n/p
    let eqTop := fun (u v : ℕ → ℤ) =>
      ∀ h ∈ I, D u 2 h - D v 2 h = D u 2 ((h+q) % n) - D v 2 ((h+q) % n)
    eqTop u v ↔ ∃ k < n, ∀ j < q, ∀ i < p, u (j+i*q) - v ((j+i*q+k) % n) = u j - v ((j+k) % n) := by
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let K := CyclotomicField (p^a) ℚ
  let _ : IsCyclotomicExtension {p^a} ℚ K := CyclotomicField.isCyclotomicExtension (p^a) ℚ
  let ζ := IsCyclotomicExtension.zeta (p^a) ℚ K
  have hz : IsPrimitiveRoot ζ (p^a) := IsCyclotomicExtension.zeta_spec (p^a) ℚ K
  exact DA1407.aux p a hp hp3 ha ζ hz (DC1397.period_iff hp ha) u v

namespace DA1407
theorem count (p q : ℕ) (hq : 0 < q) (S : Finset ℕ) (hs : S ⊆ Finset.range q) :
    ((Finset.range (p*q)).filter fun x => x % q ∈ S).card = p*S.card := by
  rw [← Finset.card_range p,← Finset.card_product,Finset.card_range]
  refine Finset.card_bij (fun x _ => (x/q,x % q)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hn,hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hq).mpr (Finset.mem_range.mp hn)),hx'⟩
  · intro x _ y _ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    calc
      x = x % q + q*(x/q) := (Nat.mod_add_div x q).symm
      _ = y % q + q*(y/q) := by rw [h₁,h₂]
      _ = y := Nat.mod_add_div y q
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hlt := Finset.mem_range.mp (hs hj)
    have hm : (j + q*i) % q = j := by simp [Nat.mod_eq_of_lt hlt]
    have hd : (j + q*i)/q = i := by rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hlt,zero_add]
    refine ⟨j+q*i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [hm]⟩,Prod.ext hd hm⟩
    rw [← Nat.div_lt_iff_lt_mul hq,hd]
    exact Finset.mem_range.mp hi

theorem lower (p q : ℕ) (_hp : 3 ≤ p) (hq : 1 ≤ q) :
    let n := p*q
    let I := Finset.range n
    let ok := fun (A : Finset ℕ) (u : ℕ → ℤ) =>
      ∀ x ∈ I, if x ∈ A then u x = 1 ∨ u x = -1 else u x = 0
    let dist := fun (u v : ℕ → ℤ) => (I.filter fun x => u x ≠ v x).card
    ∀ A : Finset ℕ, A ⊆ I →
    let F := ((Finset.range q).filter fun r => ∀ i < p, r+i*q ∈ A).card
    ∃ u v : ℕ → ℤ, ok A u ∧ ok A v ∧
      (∀ j < q, ∀ i < p, u (j+i*q) - v (j+i*q) = u j - v j) ∧ dist u v = p*F := by
  intro n I ok dist A _ F
  let S := (Finset.range q).filter fun r => ∀ i < p, r+i*q ∈ A
  let u := fun x => if x ∈ A then (1 : ℤ) else 0
  let v := fun x => if x % q ∈ S then (-1 : ℤ) else u x
  have sub (x : ℕ) (hx : x < n) (h : x % q ∈ S) : x ∈ A := by
    have hh := (Finset.mem_filter.mp h).2 (x/q) ((Nat.div_lt_iff_lt_mul hq).mpr hx)
    rwa [mul_comm (x/q),Nat.mod_add_div] at hh
  have diff (x : ℕ) (hx : x < n) : u x - v x = if x % q ∈ S then 2 else 0 := by
    by_cases h : x % q ∈ S
    · norm_num [u,v,h,sub x hx h]
    · simp [v,h]
  refine ⟨u,v,?_,?_,?_,?_⟩
  · intro x _
    by_cases h : x ∈ A <;> simp [h,u]
  · intro x hx
    by_cases h : x % q ∈ S
    · simp [h,v,sub x (Finset.mem_range.mp hx) h]
    · by_cases e : x ∈ A <;> simp [h,e,v,u]
  · intro j hj i hi
    have hm : j+i*q < n := by
      unfold n
      have h := Nat.mul_le_mul_right q hi
      rw [Nat.succ_mul] at h
      omega
    rw [diff _ hm,diff j (by omega)]
    simp
  · have eq : I.filter (fun x => u x ≠ v x) = I.filter (fun x => x % q ∈ S) := by
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      rw [← sub_ne_zero,diff x (Finset.mem_range.mp hx)]
      by_cases h : x % q ∈ S <;> simp [h]
    unfold dist
    rw [eq]
    exact count p q hq S (Finset.filter_subset _ _)

end DA1407

namespace DA1407
private lemma perGcd {B : Type} (f : ℕ → B) {m n q : ℕ}
    (hm : ∀ x, f (x+m) = f x) (hn : ∀ x, f (x+n) = f x)
    (hd : Nat.gcd m n ∣ q) : ∀ x, f (x+q) = f x := by
  let T : (ℕ → B) → (ℕ → B) := fun g x => g (x+1)
  have it (r x : ℕ) : (T^[r] f) x = f (x+r) := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      change (T^[r] f) (x+1) = _
      rw [ih]
      congr 1
      omega
  have per (r : ℕ) (h : ∀ x, f (x+r) = f x) : Function.IsPeriodicPt T r f := by
    change T^[r] f = f
    funext x
    rw [it,h]
  have h : T^[q] f = f := ((per _ hm).gcd (per _ hn)).trans_dvd hd
  exact fun x => (it _ x).symm.trans (congrFun h x)

private lemma perMul {B : Type} (f : ℕ → B) {m : ℕ} (hm : ∀ x, f (x+m) = f x) :
    ∀ r x, f (x+r*m) = f x := by
  intro r x
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul,← Nat.add_assoc,hm,ih]

theorem gdvd (p a k : ℕ) (hp : p.Prime) (hk : k < p^a) (hne : k ≠ 0) :
    Nat.gcd k (p^a) ∣ p^a / p := by
  obtain ⟨l,hl,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right k (p^a))
  have lt : l < a := by
    by_contra! e
    have h : p^a ∣ k := by rw [← le_antisymm hl e,←he]; exact Nat.gcd_dvd_left _ _
    exact hk.not_ge (Nat.le_of_dvd (by omega) h)
  rw [he,show a = a-1+1 by omega,pow_succ,Nat.mul_div_cancel _ hp.pos]
  exact pow_dvd_pow _ (by omega)

theorem upper (p q : ℕ) (hp : Odd p) (hq : 0 < q) (A : Finset ℕ)
    (u v : ℕ → ℤ)
    (hu : ∀ x ∈ Finset.range (p*q), if x ∈ A then u x = 1 ∨ u x = -1 else u x = 0)
    (hv : ∀ x ∈ Finset.range (p*q), if x ∈ A then v x = 1 ∨ v x = -1 else v x = 0)
    (k : ℕ) (hk : k < p*q) (hg : k ≠ 0 → k.gcd (p*q) ∣ q)
    (hper : ∀ j < q, ∀ i < p, u (j+i*q) - v ((j+i*q+k) % (p*q)) = u j - v ((j+k) % (p*q))) :
    ((Finset.range (p*q)).filter fun x => u x ≠ v x).card ≤
      p*((Finset.range q).filter fun r => ∀ i < p, r+i*q ∈ A).card := by
  let n := p*q
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  let S := (Finset.range q).filter fun r => ∀ i < p, r+i*q ∈ A
  have hS : S ⊆ Finset.range q := Finset.filter_subset _ _
  rw [←count p q hq S hS]
  have diff (x : ℕ) :
      u (x % n) - v ((x+k) % n) = u (x % q) - v ((x % q+k) % n) := by
    have hd := hper ((x % n) % q) (Nat.mod_lt _ hq) (x % n/q)
      ((Nat.div_lt_iff_lt_mul hq).mpr (Nat.mod_lt _ hn))
    change u _ - v (_ % n) = u _ - v (_ % n) at hd
    rw [Nat.mul_comm (x % n/q),Nat.mod_add_div,Nat.mod_add_mod,
      Nat.mod_mod_of_dvd x (show q ∣ n from dvd_mul_left q p)] at hd
    exact hd
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxi,hne⟩ := Finset.mem_filter.mp hx
  have hx' : x < n := Finset.mem_range.mp hxi
  have hxA : x ∈ A := by
    by_contra h
    have u0 : u x = 0 := by simpa [h] using hu x hxi
    have v0 : v x = 0 := by simpa [h] using hv x hxi
    exact hne (u0.trans v0.symm)
  refine Finset.mem_filter.mpr ⟨hxi,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),?_⟩⟩
  intro i hi
  have hy : x % q + i*q < n := by
    have hi' := Nat.mul_le_mul_right q hi
    rw [Nat.succ_mul] at hi'
    have hr := Nat.mod_lt x hq
    unfold n
    omega
  by_cases h0 : k = 0
  · have dh := (diff x).trans (show u (x % q) - v ((x % q+k) % n) =
        u (x % q+i*q) - v ((x % q+i*q+k) % n) from (hper _ (Nat.mod_lt _ hq) i hi).symm)
    rw [h0,add_zero,add_zero,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy] at dh
    by_contra h
    have p₁ := hu _ (Finset.mem_range.mpr hy)
    have p₂ := hv _ (Finset.mem_range.mpr hy)
    rw [ite_eq_right h] at p₁ p₂
    rw [p₁,p₂,sub_self,sub_eq_zero] at dh
    exact hne dh
  let f : ℕ → ZMod 2 := fun t => if t % n ∈ A then 1 else 0
  have cast (w : ℕ → ℤ) (hw : ∀ x ∈ Finset.range n, if x ∈ A then w x = 1 ∨ w x = -1 else w x = 0)
      (t : ℕ) : (w (t % n) : ZMod 2) = f t := by
    have e := hw _ (Finset.mem_range.mpr (Nat.mod_lt t hn))
    by_cases h : t % n ∈ A
    · rw [ite_eq_left h] at e
      rcases e with e|e <;> simp [e,f,h,show (-1 : ZMod 2) = 1 by decide]
    · rw [ite_eq_right h] at e
      simp [e,f,h]
  have fn (x : ℕ) : f (x+n) = f x := by simp [f]
  let d := fun t => f (t+q) - f t
  have dk (t : ℕ) : d (t+k) = d t := by
    have e := diff (t+q)
    rw [Nat.add_mod_right,←diff t] at e
    have g := congrArg (fun z : ℤ => (z : ZMod 2)) e
    simp only [Int.cast_sub,cast u hu,cast v hv] at g
    unfold d
    rw [show t+k+q = t+q+k by omega]
    exact (sub_eq_sub_iff_sub_eq_sub.mp g).symm
  have dn (t : ℕ) : d (t+n) = d t := by unfold d; rw [show t+n+q = t+q+n by omega,fn,fn]
  have fq2 (t : ℕ) : f (t+2*q) = f t := by
    rw [two_mul,←add_assoc]
    exact (show ∀ a b c : ZMod 2, a-b = b-c → a=c by decide) _ _ _
      (perGcd d dk dn (hg h0) t)
  obtain ⟨r,hr⟩ := hp
  have fq (t : ℕ) : f (t+q) = f t := by
    calc
      _ = f ((t+q) + r*(2*q)) := (perMul f fq2 r _).symm
      _ = f (t+n) := by unfold n; rw [hr]; congr 1; ring
      _ = f t := fn t
  have eq : f (x % q+i*q) = f x := by
    rw [perMul f fq i,←perMul f fq (x/q) (x % q),Nat.mod_add_div']
  by_contra h
  simp [f,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy,hxA,h] at eq
end DA1407


theorem Conjectures.TriangleLogSaving.Da04 : (open scoped Classical in
∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
let n := p^a
let I := Finset.range n
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
let q := n/p
let eqTop := fun (u v : ℕ → ℤ) =>
 ∀ h ∈ I, D u 2 h - D v 2 h = D u 2 ((h+q) % n) - D v 2 ((h+q) % n)
let ok := fun (A : Finset ℕ) (u : ℕ → ℤ) =>
 ∀ x ∈ I, if x ∈ A then u x = 1 ∨ u x = -1 else u x = 0
let dist := fun (u v : ℕ → ℤ) => (I.filter fun x => u x ≠ v x).card
∀ A : Finset ℕ, A ⊆ I →
let F := ((Finset.range q).filter fun r => ∀ i < p, r+i*q ∈ A).card
(∀ u v : ℕ → ℤ, ok A u → ok A v → eqTop u v → dist u v ≤ p*F) ∧
 ∃ u v : ℕ → ℤ, ok A u ∧ ok A v ∧ eqTop u v ∧ dist u v = p*F) := by
  intro p a hp hp3 ha n I D q eqTop ok dist A hA F
  have hn : 0 < n := pow_pos hp.pos _
  have mul : p*q = n := Nat.mul_div_cancel' (dvd_pow_self _ (by omega))
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at mul; omega)
  constructor
  · intro u v hu hv he
    obtain ⟨k,hk,hper⟩ := (DA1407.equiv p a hp hp3 ha u v).mp he
    have h := DA1407.upper p q (hp.odd_of_ne_two (by omega)) hq A u v
    rw [mul] at h
    exact h hu hv k hk (DA1407.gdvd p a k hp hk) hper
  · have h := DA1407.lower p q hp3 hq
    rw [mul] at h
    obtain ⟨u,v,hu,hv,hper,hdis⟩ := h A hA
    refine ⟨u,v,hu,hv,(DA1407.equiv p a hp hp3 ha u v).mpr ⟨0,hn,?_⟩,hdis⟩
    intro j hj i hi
    change j < q at hj
    have hlt : j+i*q < n := by
      have hi' := Nat.mul_le_mul_right q hi
      rw [Nat.succ_mul,mul] at hi'
      omega
    change u (j+i*q) - v ((j+i*q+0) % n) = u j - v ((j+0) % n)
    rw [add_zero,add_zero,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (by omega : j < n)]
    exact hper _ hj _ hi

