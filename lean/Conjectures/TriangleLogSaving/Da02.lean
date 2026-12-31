import Mathlib

open Finset Polynomial IsCyclotomicExtension
namespace LayerDA
variable {K : Type} [Field K] [CharZero K] {q p n : ℕ}
noncomputable def F (n : ℕ) (u : ℕ → ℤ) (z : K) := ∑ x ∈ range n, (u x : K) * z^x

def D (n : ℕ) (u : ℕ → ℤ) (h : ℕ) : ℤ :=
  ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n,
    if (x+(2-1)*y) % n = (h+2*z) % n then u x*u y*u z else 0

def M (n : ℕ) (u : ℕ → ℤ) (q r : ℕ) : ℤ :=
  ∑ x ∈ range n, if x  %  q = r  %  q then u x else 0

def L (p n : ℕ) (u : ℕ → ℤ) (i r : ℕ) : ℤ :=
  (p:ℤ)*M n u (p^i) r - M n u (p^(i-1)) r


theorem modpow {z : K} (hz : z^n = 1) {a b : ℕ} (e : a % n=b % n) :
    z^a = z^b := (pow_eq_pow_mod a hz).trans ((congrArg _ e).trans (pow_eq_pow_mod b hz).symm)

theorem resid (hn : 0 < n) (x y : ℕ) :
    ∃ h ∈ range n, x % n = (h+y) % n := by
  let w := x+n*y-y
  have hw : w+y=x+n*y := Nat.sub_add_cancel (by nlinarith)
  exact ⟨w % n, mem_range.mpr (Nat.mod_lt _ hn), by rw [Nat.mod_add_mod,hw,Nat.add_mul_mod_self_left]⟩

theorem transform (hn : 0 < n) (u : ℕ → ℤ) {z : K} (hz : z^n=1) :
    F n (D n u) z = F n u z ^ 2 * F n u (z⁻¹^2) := by
  have nz : z ≠ 0 := fun h => by rw [h,zero_pow hn.ne'] at hz; exact zero_ne_one hz
  have term (x y w : ℕ) :
      (∑ h ∈ range n, ((if (x+y) % n = (h+2*w) % n then u x*u y*u w else 0:ℤ):K)*z^h) =
      (u x:K)*z^x*((u y:K)*z^y)*((u w:K)*(z⁻¹^2)^w) := by
    obtain ⟨j,hj,he⟩ := resid hn (x+y) (2*w)
    rw [sum_eq_single_of_mem j hj,if_pos he]
    · have ht := modpow hz he
      rw [pow_add,pow_add,pow_mul] at ht
      rw [show z^j=z^x*z^y*(z⁻¹^2)^w by
        rw [ht,inv_pow,inv_pow,mul_inv_cancel_right₀ (by positivity)]]
      push_cast
      ring
    · intro i hi ne
      have hno : (x+y) % n ≠ (i+2*w) % n := by
        intro h
        have h' : i % n = j % n := Nat.ModEq.add_right_cancel' (2*w) (h.symm.trans he)
        rw [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at h'
        exact ne h'
      rw [if_neg hno,Int.cast_zero,zero_mul]
  unfold F D
  simp only [Int.cast_sum, show (2:ℕ)-1=1 by rfl, one_mul, sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ (x : ℕ), (∑ h ∈ range n, ∑ y ∈ range n, ∑ w ∈ range n,
      ((if (x+y) % n=(h+2*w) % n then u x*u y*u w else 0:ℤ):K)*z^h) =
      ∑ y ∈ range n, ∑ w ∈ range n, (u x:K)*z^x*((u y:K)*z^y)*((u w:K)*(z⁻¹^2)^w) from by
    intro x
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    exact sum_congr rfl (fun w _ => term x y w)]
  simp only [← mul_sum, ← sum_mul, sq]

section
variable {E : Type} [Field E] [NumberField E] [NeZero q] [IsCyclotomicExtension {q} ℚ E]
theorem rat (σ : E ≃ₐ[ℚ] E) {x : E} (h : x^2*σ x=1) : IsOfFinOrder x := by
  have nx : x ≠ 0 := by intro h0; simp [h0] at h
  have hh : (σ^2) x = x^4 := by
    rw [sq,AlgEquiv.mul_apply]
    have hh := congrArg σ h
    rw [map_mul,map_pow,map_one] at hh
    have en : σ x ≠ 0 := by simpa using nx
    apply mul_left_cancel₀ (pow_ne_zero 2 en)
    rw [hh,show σ x ^ 2 * x^4 = (x^2*σ x)^2 by ring,h,one_pow]
  have hpow (j : ℕ) : ((σ^2)^j) x = x^(4^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,AlgEquiv.mul_apply,hh,map_pow,ih,pow_succ (4:ℕ),pow_mul]
  obtain ⟨j,hj,ej⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (σ^2))
  have hp := hpow j
  rw [ej] at hp
  change x=x^(4^j) at hp
  have hz : 1 < (4:ℕ)^j := one_lt_pow₀ (by norm_num) hj.ne'
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨4^j-1,by omega,?_⟩
  apply mul_right_cancel₀ nx
  rw [one_mul,← pow_succ,Nat.sub_add_cancel hz.le,hp.symm]

theorem phase (ho : Odd q) (σ : E ≃ₐ[ℚ] E) {z : E} (hz : IsPrimitiveRoot z q)
    {a b : E} (he : a^2*σ a = b^2*σ b) : ∃ s < q, a=b*z^s := by
  by_cases hb : b=0
  · have ha : a=0 := by
      by_contra h
      have ha' : σ a ≠ 0 := by simpa using h
      rw [hb,map_zero,mul_zero] at he
      exact mul_ne_zero (pow_ne_zero 2 h) ha' he
    exact ⟨0,NeZero.pos _,by simp [ha,hb]⟩
  let x := a/b
  have h : x^2*σ x=1 := by
    unfold x
    rw [map_div₀,div_pow,div_mul_div_comm,he,div_self]
    exact mul_ne_zero (pow_ne_zero 2 hb) (by simpa using hb)
  have h2 : (x^q)^2=1 := by
    obtain ⟨s,_,hs|hs⟩ := IsPrimitiveRoot.exists_pow_or_neg_mul_pow_of_isOfFinOrder ho hz (rat σ h)
    · rw [hs,pow_right_comm z s q,hz.pow_eq_one,one_pow,one_pow]
    · rw [hs,ho.neg_pow,pow_right_comm,hz.pow_eq_one,one_pow,neg_sq,one_pow]
  have hq : x^q=1 := by
    have hp := congrArg (fun a => a^q) h
    rw [mul_pow,pow_right_comm x,h2,one_mul,← map_pow,one_pow] at hp
    exact σ.injective (hp.trans (map_one σ).symm)
  obtain ⟨s,hs,e⟩ := hz.eq_pow_of_pow_eq_one hq
  exact ⟨s,hs,by rw [e]; unfold x; field_simp⟩

theorem act (σ : E ≃ₐ[ℚ] E) (u : ℕ → ℤ) (n : ℕ) (x : E) :
    σ (F n u x) = F n u (σ x) := by simp [F]
end

theorem avg {z : K} (hq : 0<q) (hz : IsPrimitiveRoot z q) (n : ℕ) (u : ℕ → ℤ) (r : ℕ) :
    (∑ k ∈ range q, F n u (z^k) / (z^k)^r) = (q:K) * M n u q r := by
  have h0 := hz.ne_zero hq.ne'
  unfold F M
  simp only [sum_div,Int.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  let t := z^x / z^r
  have te : t^q=1 := by
    unfold t
    rw [div_pow,pow_right_comm z x,pow_right_comm z r,hz.pow_eq_one,one_pow,one_pow,div_one]
  have ee : t=1 ↔ x % q=r % q := by
    rw [show t=z^x/z^r by rfl,div_eq_one_iff_eq (pow_ne_zero _ h0)]
    exact ⟨fun h => hz.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      (((pow_eq_pow_mod x hz.pow_eq_one).symm.trans h).trans (pow_eq_pow_mod r hz.pow_eq_one)),
      modpow hz.pow_eq_one⟩
  simp_rw [show ∀ k : ℕ, (u x:K)*(z^k)^x/(z^k)^r = (u x:K)*t^k from by
    intro k; unfold t; rw [div_pow,pow_right_comm z k x,pow_right_comm z k r,mul_div_assoc]]
  rw [← mul_sum]
  split
  · rename_i h
    simp [ee.mpr h,mul_comm]
  · rename_i h
    have hh := geom_sum_mul t q
    rw [te,sub_self] at hh
    rw [(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (mt ee.mp h))]
    simp

theorem proj {i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    {z : K} (hz : IsPrimitiveRoot z (p^i)) (n : ℕ) (u : ℕ → ℤ) (r : ℕ) :
    (∑ k ∈ (range (p^i)).filter (fun k => ¬p ∣ k), F n u (z^k) / (z^k)^r) =
      (p^(i-1):ℕ) * (L p n u i r : K) := by
  have pp := hp.pos
  have ee : p^i=p*p^(i-1) := by rw [← pow_succ',Nat.sub_add_cancel hi]
  have hq := pow_pos pp i
  have ht := hz.pow hq ee
  let f := fun k : ℕ => F n u (z^k) / (z^k)^r
  have eq : (∑ k ∈ (range (p^i)).filter (fun k => p ∣ k), f k) =
      (p^(i-1):ℕ)*(M n u (p^(i-1)) r : K) := by
    rw [← avg (by positivity) ht]
    symm
    refine sum_bij (fun a _ => p*a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter,mem_range,ee]
      exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) pp,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ e => mul_left_cancel₀ hp.ne_zero e
    · intro b hb
      rw [mem_filter,mem_range,ee] at hb
      obtain ⟨h,a,rfl⟩ := hb
      exact ⟨a,mem_range.mpr (Nat.lt_of_mul_lt_mul_left h),rfl⟩
    · intro a _
      simp only [f,pow_mul]
  have tot := sum_filter_add_sum_filter_not (range (p^i)) (fun x => p ∣ x) f
  rw [eq,show (∑ k ∈ range (p^i), f k) = _ from avg hq hz n u r] at tot
  unfold L
  push_cast at tot ⊢
  have ec : (p:K)^i=p*p^(i-1) := by rw [← pow_succ',Nat.sub_add_cancel hi]
  rw [ec] at tot
  unfold f at tot
  linear_combination tot

theorem recover {i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    {z : K} (hz : IsPrimitiveRoot z (p^i)) (n : ℕ) (u : ℕ → ℤ) (s : ℕ) :
    (∑ r ∈ range (p^i), z^r * ((p^(i-1):ℕ) * (L p n u i (r+s) : K))) =
      (p^i:ℕ) * (F n u z / z^s) := by
  have hq : 1 < p^i := one_lt_pow₀ hp.one_lt (by omega)
  have nz := hz.ne_zero (by omega)
  have m : 1 ∈ (range (p^i)).filter (fun k => ¬p ∣ k) :=
    mem_filter.mpr ⟨mem_range.mpr hq,hp.not_dvd_one⟩
  simp_rw [← proj hp hi hz, mul_sum]
  rw [sum_comm,sum_eq_single_of_mem 1 m]
  · simp only [pow_one,pow_add]
    simp_rw [show ∀ r : ℕ, z^r * (F n u z / (z^r*z^s)) = F n u z / z^s from by
      intro r; field_simp]
    simp [nsmul_eq_mul]
  · intro k hk ne
    have hne : z / z^k ≠ 1 := by
      rw [Ne,div_eq_one_iff_eq (pow_ne_zero _ nz)]
      intro e
      exact ne (hz.pow_inj (mem_range.mp (mem_filter.mp hk).1) hq (e.symm.trans (pow_one z).symm))
    have hh := geom_sum_mul (z / z^k) (p^i)
    rw [div_pow,pow_right_comm z k (p^i),hz.pow_eq_one,one_pow,div_one,sub_self] at hh
    have he := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
    simp_rw [show ∀ r : ℕ, z^r * (F n u (z^k) / (z^k)^(r+s)) =
        (z/z^k)^r * (F n u (z^k) / (z^k)^s) from by
      intro r; rw [div_pow,pow_add]; ring]
    rw [← sum_mul,he,zero_mul]

theorem layers {i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hin : p^i ≤ n)
    {E : Type} [Field E] [NumberField E] [NeZero (p^i)] [IsCyclotomicExtension {p^i} ℚ E]
    (u v : ℕ → ℤ) (s : ℕ) :
    let z := zeta (p^i) ℚ E
    (∀ r ∈ range n, L p n v i r = L p n u i (r+s)) ↔ F n u z = F n v z * z^s := by
  intro z
  have hz : IsPrimitiveRoot z (p^i) := zeta_spec _ _ _
  have pp := hp.pos
  have nz := hz.ne_zero (by positivity)
  constructor
  · intro h
    have e := recover hp hi hz n v 0
    have eq := recover hp hi hz n u s
    simp only [add_zero,pow_zero,div_one] at e
    have mm : (p^i:ℕ) * (F n u z / z^s) = (p^i:ℕ) * (F n v z) := by
      rw [← eq,← e]
      apply sum_congr rfl
      intro r hr
      rw [h r (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hr) hin))]
    exact (div_eq_iff (pow_ne_zero _ nz)).mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) mm)
  · intro h r _
    apply Int.cast_injective (α:=E)
    apply mul_left_cancel₀ (show ((p^(i-1):ℕ):E) ≠ 0 from Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
    rw [← proj hp hi hz,← proj hp hi hz]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have hkz := hz.pow_of_coprime k (((hp.coprime_iff_not_dvd.mpr hk').symm).pow_right i)
    let σ := fromZetaAut hkz (cyclotomic.irreducible_rat (pow_pos pp i))
    have es : σ z = z^k := fromZetaAut_spec _ _
    have h' := congrArg σ h
    rw [act,map_mul,act,map_pow,es] at h'
    rw [h',pow_add]
    field_simp

theorem oneLayer {i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hi : 1 ≤ i)
    (hn : 0 < n) (hd : p^i ∣ n) (u v : ℕ → ℤ) :
    (∀ r ∈ range n, L p n (D n v) i r = L p n (D n u) i r) ↔
    ∃ s ∈ range n, ∀ r ∈ range n, L p n v i r = L p n u i (r+s) := by
  have pp := hp.pos
  have ho : Odd (p^i) := (hp.odd_of_ne_two (by omega)).pow
  haveI : NeZero (p^i) := ⟨by positivity⟩
  haveI : NeZero ((p^i:ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
  letI : IsCyclotomicExtension {p^i} ℚ (CyclotomicField (p^i) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p^i) ℚ
  let z := zeta (p^i) ℚ (CyclotomicField (p^i) ℚ)
  have hz : IsPrimitiveRoot z (p^i) := zeta_spec (p^i) ℚ (CyclotomicField (p^i) ℚ)
  have h2 := hz.inv.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)
  let σ := fromZetaAut h2 (cyclotomic.irreducible_rat (pow_pos pp i))
  have hs : σ z = z⁻¹^2 := fromZetaAut_spec h2 (cyclotomic.irreducible_rat (pow_pos pp i))
  have zn := (hz.pow_eq_one_iff_dvd n).mpr hd
  have le := Nat.le_of_dvd hn hd
  have tr (w : ℕ → ℤ) : F n (D n w) z = F n w z ^ 2 * σ (F n w z) := by
    rw [act,hs,transform hn w zn]
  have H := layers hp hi le (E:=(CyclotomicField (p^i) ℚ)) (D n u) (D n v) 0
  change (∀ r ∈ range n, L p n (D n v) i r = L p n (D n u) i (r+0)) ↔ F n (D n u) z = F n (D n v) z * z^0 at H
  simp only [add_zero,pow_zero,mul_one,tr] at H
  rw [H]
  constructor
  · intro h
    obtain ⟨s,hq,he⟩ := phase ho σ hz h
    exact ⟨s,mem_range.mpr (hq.trans_le le),(layers hp hi le (E:=(CyclotomicField (p^i) ℚ)) u v s).mpr he⟩
  · rintro ⟨s,_,e⟩
    have eq : F n u z = F n v z * z^s := (layers hp hi le (E:=(CyclotomicField (p^i) ℚ)) u v s).mp e
    have nz := hz.ne_zero (by positivity)
    rw [eq,map_mul,map_pow,hs,inv_pow,inv_pow,← pow_mul, mul_comm (2:ℕ) s,pow_mul]
    field_simp

theorem totals (hn : 0 < n) (u : ℕ → ℤ) :
    (∑ x ∈ range n, D n u x) = (∑ x ∈ range n, u x)^3 := by
  have h := transform hn u (z:=(1:ℚ)) (one_pow n)
  apply Int.cast_injective (α:=ℚ)
  push_cast
  simp only [F,one_pow,inv_one,mul_one] at h
  rw [h]
  ring

theorem lastM (u : ℕ → ℤ) {r : ℕ} (hr : r ∈ range n) : M n u n r = u r := by
  unfold M
  refine (sum_eq_single_of_mem r hr ?_).trans (by simp)
  intro x hx he
  rw [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hr),if_neg he]

theorem finish {a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (u v : ℕ → ℤ) :
    let N := p^a
    (∀ h ∈ range N, D N u h = D N v h) ↔
    ((∑ x ∈ range N, u x) = (∑ x ∈ range N, v x) ∧
    ∀ i ∈ Icc 1 a, ∃ s ∈ range N, ∀ r ∈ range N, L p N v i r = L p N u i (r+s)) := by
  intro N
  have hn : 0 < N := pow_pos hp.pos a
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have he := sum_congr rfl h
      rw [totals hn,totals hn] at he
      exact (show Odd 3 by decide).strictMono_pow.injective he
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      apply (oneLayer hp hp3 h1 hn (pow_dvd_pow p h2) u v).mp
      intro r _
      have eq (q : ℕ) : M N (D N u) q r = M N (D N v) q r := by
        apply sum_congr rfl
        intro x hx
        rw [h x hx]
      unfold L
      rw [eq,eq]
  · rintro ⟨ht,hl⟩ x hx
    have H (i : ℕ) (h : i ≤ a) : M N (D N v) (p^i) x = M N (D N u) (p^i) x := by
      induction i with
      | zero => simp [M,Nat.mod_one,totals hn,ht]
      | succ i ih =>
        have m := (oneLayer hp hp3 (Nat.succ_pos i) hn (pow_dvd_pow p h) u v).mpr
          (hl _ (mem_Icc.mpr ⟨by omega,h⟩)) x hx
        unfold L at m
        rw [Nat.succ_sub_one,ih (by omega)] at m
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) (sub_left_inj.mp m)
    have h := H a le_rfl
    change M N (D N v) N x = M N (D N u) N x at h
    rw [lastM _ hx,lastM _ hx] at h
    exact h.symm

end LayerDA

set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Da02 : (open scoped Classical in
∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
let n := p^a
let I := Finset.range n
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
let M := fun (u : ℕ → ℤ) (i r : ℕ) =>
 ∑ x ∈ I, if x % (p^i) = r % (p^i) then u x else 0
let L := fun (u : ℕ → ℤ) (i r : ℕ) => (p:ℤ)*M u i r - M u (i-1) r
∀ u v : ℕ → ℤ,
 (∀ h ∈ I, D u 2 h = D v 2 h) ↔
 ((∑ x ∈ I, u x) = (∑ x ∈ I, v x) ∧
  ∀ i ∈ Finset.Icc 1 a, ∃ s ∈ I, ∀ r ∈ I, L v i r = L u i (r+s))) := by
  intro p a hp h3 ha n I D M L u v
  exact LayerDA.finish (a:=a) hp h3 u v
