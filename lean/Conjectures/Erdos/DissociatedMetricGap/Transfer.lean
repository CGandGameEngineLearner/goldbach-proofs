import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Recursive
import Conjectures.Erdos.DissociatedMetricGap.Pivot

open Finset
open scoped Classical
namespace Gap963

variable {I : Type} [Fintype I] {P q r t h K : ℕ} {S : Finset ℕ}
    {L : I → ℕ} {c : I → ℤ}

/-- The lower congruences expose a zero count and clear an entire multiple
    of the upper modulus. No coprimality is required. -/
theorem Coherent.separate (hc : Coherent P q L c) (hp : 0 < P)
    {b : Fin r → ℕ} (hb : Oz.BalancedModular q b)
    (e a : I → ℤ) (d u : Fin r → ℤ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hlink : (∑ i, e i) = 0 → (∑ i, d i) = 0)
    (hrel : (∑ i, e i * (c i + (L i : ℤ) * a i)) +
      (∑ i, d i * ((P:ℤ)*b i + ((P*q:ℕ):ℤ) * u i)) = 0) :
    e = 0 ∧ d = 0 := by
  let V := ∑ i, e i * (c i + (L i : ℤ) * a i)
  let D := ∑ i, d i * (b i : ℤ)
  let Z := ∑ i, d i * u i
  have htop : (∑ i, d i * ((P:ℤ)*b i + ((P*q:ℕ):ℤ) * u i)) =
      (P:ℤ) * (D + q*Z) := by
    unfold D Z
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [htop] at hrel
  have hv : (P:ℤ) ∣ V := ⟨-(D+q*Z), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hrel⟩
  obtain ⟨he₀,⟨w,hw⟩,he'⟩ := hc e a he hv
  have hd₀ : d = 0 := by
    apply hb d hd (hlink he₀)
    refine ⟨-(Z+w), ?_⟩
    change D = _
    apply mul_left_cancel₀ (show (P:ℤ) ≠ 0 by omega)
    rw [hw] at hrel
    linear_combination hrel
  refine ⟨he' ?_,hd₀⟩
  simpa only [hd₀, D, Z, Pi.zero_apply, zero_mul, sum_const_zero,
    mul_zero, zero_add, add_zero] using hrel

def Packet (K h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = h ∧
    ∃ x : I → ℕ, (∀ i, x i ∈ S) ∧ Oz.Guard K x

private theorem raw_cost {A m s : ℕ}
    (hc : ((m*s^9 : ℕ) : ℝ) ≤ (A:ℝ) * (Budget h * 2^h)) :
    16384*m*s^9 ≤ 2^237*A*2^h := by
  have hb : Budget h ≤ 2^223 := by
    unfold Budget
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (reserve_bounds h).1.le)
  have hn : m*s^9 ≤ A * (2^223 * 2^h) := by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      hb (show 0 ≤ (2:ℝ)^h by positivity)) (by positivity : (0:ℝ) ≤ A))
  calc
    _ = 2^14*(m*s^9) := by rw [mul_assoc]; rfl
    _ ≤ 2^14*(A*(2^223*2^h)) := Nat.mul_le_mul_left _ hn
    _ = _ := by rw [show 237 = 14+223 from rfl, pow_add]; ac_rfl

/-- Without an upper code the construction still supplies a uniform floor bound. -/
theorem packet_basic (h : ℕ) (hk : 0 < K) (hs : Clear K S)
    (hcard : 2^237 * 2^h ≤ S.card) : Packet K h S := by
  obtain ⟨P,_,_,J,inst,hJ,s,M,c,hs',hM,hz,hc,hw⟩ := code_all h 1 Nat.zero_lt_one
  have hbudget (i : J) : 16384 * M i * (s i)^8 ≤ S.card := by
    refine le_trans ?_ hcard
    have hh := raw_cost (hc i)
    rw [mul_one] at hh
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hs' i) (by decide : 8 ≤ 9))).trans hh
  have hz' : (∑ i, 1 / (s i : ℝ)) < 1 := by linarith only [hz,(reserve_bounds h).1]
  obtain ⟨x,a,hx,hx'⟩ := sample_close hk (fun _ => S) s M c (fun _ => hs) hs' hM hbudget hz'
  refine ⟨J,inst,hJ,x,hx,?_⟩
  intro e he h
  have hv := hx' e he h
  exact (hw e a he (by rw [hv]; exact dvd_zero _)).2.2 hv

private theorem upper_cost (hroom : Room t P) (ht : 4096 ≤ t) (hr : r ≤ h)
    (hpow : h^10 ≤ t^96) (q : ℕ) :
    2^238 * q * 2^t + 2*h*((4*r+1)*(16384*(P*q)*(2*h)^8)) ≤ 2^239 * q * 2^t := by
  by_cases hh : h = 0
  · subst h
    rw [mul_zero,zero_mul,add_zero]
    gcongr
    decide
  have hb : 2*h*((4*r+1)*(16384*(P*q)*(2*h)^8)) ≤ 2^238 * q * 2^t := by
    calc
      _ ≤ 2*h*((5*h)*(16384*(P*q)*(2*h)^8)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 41943040 * q * (P * h^10) := by ring
      _ ≤ 2^238 * q * 2^t := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        ((Nat.mul_le_mul_left _ hpow).trans (hroom ht))
  apply (Nat.add_le_add_left hb _).trans
  rw [← two_mul, show 239 = 238 + 1 from rfl, pow_succ _ 238]
  exact le_of_eq (by ac_rfl)

private theorem low_cost {m s : ℕ} (hs : 0 < s) {U : Finset ℕ} (z a : ℕ)
    (hc : ((m*s^9 : ℕ) : ℝ) ≤ (q:ℝ) * (Budget t * 2^t))
    (hu : 2^238*q*2^t ≤ U.card)
    (hh : U.card ≤ 2*s*(U.filter (fun x => a ≤ x ∧ s*(x-a) ≤ z)).card) :
    16384 * m * s^8 ≤ (U.filter (fun x => a ≤ x ∧ s*(x-a) ≤ z)).card := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  apply le_trans _ (hu.trans hh)
  calc
    _ = 2 * (16384*m*s^9) := by ring
    _ ≤ 2 * (2^237*q*2^t) := Nat.mul_le_mul_left _ (raw_cost hc)
    _ = _ := by rw [show 238 = 237+1 from rfl,pow_succ _ 237]; ac_rfl

private theorem combined_reciprocal (s : I → ℕ) (hpos : 0 < h)
    (hr : r ≤ h) (hss : (∑ i, 1 / (s i : ℝ)) ≤ 1/16) :
    (∑ i, 1 / ((Sum.elim s (fun _ : Fin r => 2*h) i : ℕ) : ℝ)) < 1 := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,mul_one]
  have hh : (r:ℝ) / (2*h) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (r:ℝ) ≤ h by exact_mod_cast hr]
  linarith only [hh,hss]

private theorem protected_packet
    (hk : 0 < K) (hS : Clear K S)
    {U V : Finset ℕ} (hU : U ⊆ S) (hV : V ⊆ S)
    (hI : Fintype.card I = t) (hr : 0 < r)
    (s : I → ℕ) (hs : ∀ i, 0 < s i) (hL : ∀ i, 0 < L i)
    (hss : (∑ i, 1 / (s i : ℝ)) ≤ 1/16)
    (hcost : ∀ i, ((L i*(s i)^9 : ℕ) : ℝ) ≤ (q:ℝ) * (Budget t * 2^t))
    (hc : Coherent P q L c) (hp : 0 < P) (hq : 0 < q)
    {b : Fin r → ℕ} (hb : Oz.BalancedModular q b)
    (hu : 2^238*q*2^t ≤ U.card)
    (hv : 16384*(P*q)*(2*(t+r))^8 ≤ V.card)
    (hle : ∀ x ∈ U, ∀ y ∈ V, x ≤ y) (hn : Oz.Narrow (4*r) V) :
    Packet K (t+r) S := by
  let h := t+r
  have hh : 0 < h := Nat.add_pos_right t hr
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hv)
  have hmin := hS.1 _ (hV hz)
  have hz' : 0 < z := by omega
  obtain ⟨a,_,ha⟩ := common_anchor U hz' (card_pos.mp
    (lt_of_lt_of_le (by positivity) hu)) (fun x hx => hle x hx z hz)
  let T := fun i => U.filter (fun x => a ≤ x ∧ s i * (x-a) ≤ z)
  have hlow : ∀ i, T i ⊆ U := fun i => filter_subset _ _
  let W := Sum.elim T (fun _ : Fin r => V)
  have hW (j) : W j ⊆ S := by
    cases j with
    | inl i => exact (hlow i).trans hU
    | inr i => exact hV
  have hR := combined_reciprocal s hh (Nat.le_add_left r t) hss
  obtain ⟨x,u,hx,hrep⟩ := sample_close hk W (Sum.elim s (fun _ => 2*h))
    (Sum.elim L (fun _ => P*q)) (Sum.elim c (fun j => (P:ℤ)*b j))
    (fun i => hS.mono (hW i))
    (by rintro (i|j); exact hs i; exact Nat.mul_pos (by decide) hh)
    (by rintro (i|j); exact hL i; exact Nat.mul_pos hp hq)
    (by
      rintro (i|j)
      · exact low_cost (hs i) z a (hcost i) hu (ha _ (hs i))
      · exact hv)
    hR
  refine ⟨I ⊕ Fin r,inferInstance,by simp [hI],x,fun i => hW i (hx i),?_⟩
  intro e he hnear
  have ht := hrep e he hnear
  rw [Fintype.sum_sum_type] at ht hnear
  have hd := hc.separate hp hb (fun i => e (.inl i)) (fun i => u (.inl i))
    (fun j => e (.inr j)) (fun j => u (.inr j)) (fun i => he _) (fun j => he _)
    (fun hbal => force_balance (a := a) (by omega : 4*K ≤ z) hz' hr
      (fun i => x (.inl i)) s (fun j => x (.inr j)) hs hss
      (fun i => (mem_filter.mp (show x (.inl i) ∈ T i from hx _)).2)
      (fun j => by simpa using hn _ (show x (.inr j) ∈ V from hx _) _ hz)
      _ _ (fun i => he _) (fun j => he _) hbal hnear) ht
  ext i
  cases i with
  | inl i => exact congrFun hd.1 i
  | inr j => exact congrFun hd.2 j

/-- An arbitrary balanced code can be used at a constant overhead, independent
    of its length. The number of auxiliary labels may be much smaller. -/
theorem packet_transfer (hk : 0 < K) (hS : Clear K S) (ht : 4096 ≤ t)
    (hr : 0 < r) (hpow : (t+r)^10 ≤ t^96)
    (hq : 0 < q) {b : Fin r → ℕ} (hb : Oz.BalancedModular q b)
    (hcard : 2^239*q*2^t ≤ S.card) : Packet K (t+r) S := by
  obtain ⟨P,hp,hroom,J,inst,hJ,s,M,c,hs,hM,hz,hc,hw⟩ := code_all t q hq
  have hv : 0 < 16384*(P*q)*(2*(t+r))^8 := by positivity
  have hcost := (upper_cost hroom ht (Nat.le_add_left r t) hpow q).trans hcard
  rcases Oz.pool_choice S (K := K) (fun x hx => by have := hS.1 x hx; omega)
      hv hcost with ⟨U,hU,V,hV,hu,hn,hle,hn'⟩ | ⟨T,hT,hT',ha⟩
  · exact protected_packet hk hS hU hV hJ hr s hs hM
      (by linarith only [hz,(reserve_bounds t).1]) hc hw hp hq hb hu hn hle hn'
  · choose x hx using fun i => card_pos.mp (hv.trans_le (hT' i))
    exact ⟨Fin (t+r),inferInstance,Fintype.card_fin _,x,fun i => hT i (hx i),ha x hx⟩

end Gap963
