import Mathlib

noncomputable section
namespace PeelHead
open Finset ArithmeticFunction

def cN : ℕ → ℕ → ℕ → ℝ := fun N m n =>
      ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
        if Nat.gcd d1 d2 ∣ N then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) /
            ((Nat.lcm d1 d2 : ℝ) * ((m / d1 : ℕ) : ℝ) * ((n / d2 : ℕ) : ℝ))
        else 0

theorem peel : ∀ (n Y : ℕ), 1 ≤ n →
      ArithmeticFunction.vonMangoldt n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ Y),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) +
        (∑ d ∈ n.divisors.filter (fun d => Y < d ∧ d < n),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) := by
  intro n Y hn
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [log_apply,intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius d : ℝ) * Real.log k)]
  rw [← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ Y)]
  congr 1
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro d hd
  have h := Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
  by_cases he : d = n
  · subst d; simp [Nat.div_self hn]
  · simp [show d < n by omega]

theorem crt : ∀ (d e N : ℕ), 1 ≤ d → 1 ≤ e → 1 ≤ N →
      ((Finset.range (Nat.lcm d e)).filter (fun i => d ∣ i ∧ i % e = N % e)).card =
        if Nat.gcd d e ∣ N then 1 else 0 := by
  intro d e N hd he _
  split
  next h =>
    have eq := (Nat.modEq_zero_iff_dvd.mpr h).symm
    let w := Nat.chineseRemainder' eq
    have hw := Nat.chineseRemainder'_lt_lcm eq (by omega) (by omega)
    rw [card_eq_one]
    refine ⟨w.val,?_⟩
    ext i
    rw [mem_filter,mem_range,mem_singleton,Nat.modEq_zero_iff_dvd.symm]
    constructor
    · rintro ⟨hi,hi₁,hi₂⟩
      exact (Nat.mod_lcm (hi₁.trans w.prop.1.symm)
        ((show i ≡ N [MOD e] from hi₂).trans w.prop.2.symm)).eq_of_lt_of_lt hi hw
    · rintro rfl; exact ⟨hw,w.prop⟩
  next h =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨_,hi,he⟩ := mem_filter.mp hi
    have eq : i ≡ N [MOD e] := he
    exact h (Nat.modEq_zero_iff_dvd.mp ((eq.symm.of_dvd (Nat.gcd_dvd_right d e)).trans
      (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left d e).trans hi))))

def f (N u v : ℕ) : ℝ := (moebius u:ℝ) * (moebius v:ℝ) *
  (if u.gcd v ∣ N then (u.gcd v : ℝ) else 0)

def H (N m n : ℕ) := ∑ u ∈ m.divisors, ∑ v ∈ n.divisors, f N u v

lemma normal (N m n : ℕ) : cN N m n = H N m n / ((m:ℝ) * n) := by
  unfold cN H
  simp only [sum_div]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have huv : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hu)
  have ht : ((u.gcd v:ℕ):ℝ) * ((u.lcm v : ℝ) * ((m/u:ℕ):ℝ) * ((n/v:ℕ):ℝ)) = (m:ℝ) * n := by
    exact_mod_cast (show (u.gcd v) * (u.lcm v * (m/u) * (n/v)) = m*n from by
      rw [← mul_assoc, ← mul_assoc, Nat.gcd_mul_lcm, mul_right_comm u v, mul_assoc,
        Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1, Nat.mul_div_cancel' (Nat.mem_divisors.mp hv).1])
  unfold f
  split
  · rw [← ht, mul_comm _ ((u.gcd v:ℕ):ℝ), mul_div_mul_left _ _ (by positivity : (u.gcd v:ℝ) ≠ 0)]
  · simp

lemma liftDiv {a b : ℕ} (hab : a.Coprime b) (F : ℕ → ℝ) :
    (∑ x ∈ (a*b).divisors, F x) = ∑ i ∈ a.divisors, ∑ j ∈ b.divisors, F (i*j) := by
  rw [hab.divisors_mul,sum_map]
  exact (sum_attach _ (fun w : ℕ × ℕ => F (w.1*w.2))).trans (sum_product _ _ _)

lemma fprod {a b c d : ℕ} (N : ℕ) (hab : a.Coprime b) (had : a.Coprime d)
    (hcb : c.Coprime b) (hcd : c.Coprime d) :
    f N (a*b) (c*d) = f N a c * f N b d := by
  have hg := hab.of_dvd (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b d)
  have hiff : (a.gcd c * b.gcd d ∣ N) ↔ a.gcd c ∣ N ∧ b.gcd d ∣ N :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => hg.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  unfold f
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    isMultiplicative_moebius.map_mul_of_coprime hcd, hcd.gcd_mul,
    hcb.symm.gcd_mul_right_cancel, had.gcd_mul_left_cancel]
  simp only [hiff]
  push_cast
  by_cases h : a.gcd c ∣ N <;> by_cases h' : b.gcd d ∣ N <;> simp [h,h'] <;> ring

lemma Hprod {a b c d : ℕ} (N : ℕ) (hab : a.Coprime b) (had : a.Coprime d)
    (hcb : c.Coprime b) (hcd : c.Coprime d) :
    H N (a*b) (c*d) = H N a c * H N b d := by
  unfold H
  rw [liftDiv hab,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  simp only [liftDiv hcd]
  rw [sum_comm, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun v hv => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  exact fprod N (hab.of_dvd (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hx).1)
    (had.of_dvd (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hy).1)
    (hcb.of_dvd (Nat.mem_divisors.mp hv).1 (Nat.mem_divisors.mp hx).1)
    (hcd.of_dvd (Nat.mem_divisors.mp hv).1 (Nat.mem_divisors.mp hy).1)

lemma two {p : ℕ} (hp : p.Prime) (a : ℕ) (F : ℕ → ℝ)
    (hz : ∀ u, moebius u = 0 → F u = 0) :
    ∑ x ∈ (p^a).divisors, F x = F 1 + if a = 0 then 0 else F p := by
  rw [Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  cases a with
  | zero => simp
  | succ a =>
    rw [sum_range_succ', sum_range_succ']
    have h : ∀ i ∈ range a, F (p^(i+1+1)) = 0 := fun i _ =>
      hz _ (by rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)])
    rw [sum_eq_zero h]
    simp [add_comm]

lemma Hpp {p : ℕ} (N a b : ℕ) (hp : p.Prime) :
    H N (p^a) (p^b) = if a = 0 ∧ b = 0 then 1 else if a = 0 ∨ b = 0 then 0
      else (if p ∣ N then (p:ℝ) else 0) - 1 := by
  have h (x : ℕ) : ∑ y ∈ (p^b).divisors, f N x y =
      f N x 1 + if b = 0 then 0 else f N x p :=
    two hp _ _ (by intro y hy; simp [f,hy])
  unfold H
  rw [two hp a _ (by intro x hx; simp [f,hx]),h,h]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [f,ha,hb,moebius_apply_prime hp] <;> ring

theorem pp : ∀ (N p a b : ℕ), 1 ≤ N → p.Prime →
      cN N (p ^ a) (p ^ b) =
        if a = 0 ∧ b = 0 then 1
        else if a = 0 ∨ b = 0 then 0
        else ((if p ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) ^ (a + b)) := by
  intro N p a b _ hp
  rw [normal,Hpp N a b hp]
  push_cast
  rw [← pow_add]
  split
  next h => simp [h.1,h.2]
  next => split <;> simp

def smooth (X : ℕ) (s : Finset ℕ) := (Icc 1 X).filter (fun m => m.primeFactors ⊆ s)

lemma remove {p X : ℕ} {s : Finset ℕ} (hp : p.Prime) (m : ℕ) (h : m ∈ smooth X (insert p s)) :
    (m.factorization p, m / p ^ m.factorization p) ∈ Icc 0 X ×ˢ smooth X s := by
  obtain ⟨hm,hh⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have hz : m ≠ 0 := by omega
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(Nat.factorization_lt p hz).le.trans h2⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ordCompl_pos p hz,
      (Nat.le_of_dvd h1 (Nat.ordCompl_dvd _ _)).trans h2⟩,?_⟩⟩
  intro q hq
  rcases mem_insert.mp (hh (Nat.primeFactors_mono (Nat.ordCompl_dvd m p) hz hq)) with rfl|hq'
  · exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp hz) (Nat.mem_primeFactors.mp hq).2.1).elim
  · exact hq'

lemma strip {p X : ℕ} {s : Finset ℕ} (hp : p.Prime) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ m ∈ smooth X (insert p s), w m ≤
      ∑ a ∈ Icc 0 X, ∑ m ∈ smooth X s, w (p^a*m) := by
  let g (m : ℕ) := (m.factorization p, m / p ^ m.factorization p)
  let h (z : ℕ × ℕ) := p^z.1 * z.2
  have hg : Function.LeftInverse h g := fun m => Nat.ordProj_mul_ordCompl_eq_self m p
  let U := smooth X (insert p s)
  have hs : U.image g ⊆ Icc 0 X ×ˢ smooth X s := image_subset_iff.mpr (remove hp)
  calc
    _ = ∑ z ∈ U.image g, w (h z) := by
      rw [sum_image hg.injective.injOn]
      exact sum_congr rfl fun x _ => by rw [hg x]
    _ ≤ ∑ z ∈ Icc 0 X ×ˢ smooth X s, w (h z) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hw _)
    _ = _ := by rw [sum_product]

def w (N : ℕ) (σ : ℝ) (m n : ℕ) := |cN N m n| * (m:ℝ)^σ * (n:ℝ)^σ

lemma wn (N : ℕ) (σ : ℝ) (m n : ℕ) : 0 ≤ w N σ m n := by unfold w; positivity

lemma wprod {p X : ℕ} {s : Finset ℕ} (N : ℕ) (σ : ℝ) (hp : p.Prime) (hs : p ∉ s)
    (a b : ℕ) {m n : ℕ} (hm : m ∈ smooth X s) (hn : n ∈ smooth X s) :
    w N σ (p^a*m) (p^b*n) = w N σ (p^a) (p^b) * w N σ m n := by
  have co (k : ℕ) (hk : k ∈ smooth X s) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr fun hd => hs ((mem_filter.mp hk).2 (Nat.mem_primeFactors.mpr
      ⟨hp,hd,ne_of_gt (mem_Icc.mp (mem_filter.mp hk).1).1⟩))
  have ca := co _ hm
  have cb := co _ hn
  unfold w
  rw [normal,normal,normal,Hprod N (ca.pow_left a) (cb.pow_left a) (ca.pow_left b) (cb.pow_left b)]
  simp only [abs_div,abs_mul,Nat.cast_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),div_eq_mul_inv,mul_inv_rev]
  ring

def factor (N X : ℕ) (σ : ℝ) (p : ℕ) :=
  1 + (if p ∣ N then (p:ℝ)-1 else 1) *
    (∑ a ∈ Icc 1 X, 1 / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2

lemma fact {N X p : ℕ} (σ : ℝ) (hp : p.Prime) (hX : 1 ≤ X) :
    (∑ a ∈ Icc 0 X, ∑ b ∈ Icc 0 X, w N σ (p^a) (p^b)) = factor N X σ p := by
  let u (a : ℕ) := 1 / ((p:ℝ)^((1-σ)*(a:ℝ)))
  let C := if p ∣ N then (p:ℝ)-1 else 1
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hu (a : ℕ) : u a = ((p:ℝ)^a)^σ / (p:ℝ)^a := by
    unfold u
    rw [mul_comm,Real.rpow_natCast_mul h0.le,Real.rpow_sub (by positivity),Real.rpow_one]
    simp [div_eq_mul_inv]
  have hC : |(if p ∣ N then (p:ℝ) else 0)-1| = C := by
    unfold C
    split <;> simp [abs_of_nonneg (sub_nonneg.mpr h1)]
  have z (a b : ℕ) : w N σ (p^a) (p^b) = if a = 0 ∧ b = 0 then 1
      else if a = 0 ∨ b = 0 then 0 else C*u a*u b := by
    unfold w
    rw [normal,Hpp N a b hp]
    push_cast
    split
    next h => simp [h.1,h.2]
    next =>
      split
      · simp
      rw [abs_div,hC,abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)^a * p^b),hu,hu]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hi : Icc 0 X = insert 0 (Icc 1 X) := by ext; simp only [mem_Icc,mem_insert]; omega
  rw [hi,sum_insert (by simp)]
  have left : ∑ b ∈ insert 0 (Icc 1 X), w N σ (p^0) (p^b) = 1 := by
    rw [sum_insert (by simp),z,sum_eq_zero (fun b hb => by
      rw [z]; simp [show b ≠ 0 by have := (mem_Icc.mp hb).1; omega])]
    simp
  rw [left]
  unfold factor
  congr 1
  change _ = C * (∑ a ∈ Icc 1 X, u a)^2
  have ee : C * (∑ a ∈ Icc 1 X, u a) = ∑ a ∈ Icc 1 X, C*u a := mul_sum _ _ _
  rw [sq,← mul_assoc,ee,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≠ 0 := ne_of_gt (mem_Icc.mp ha).1
  rw [sum_insert (by simp),z, if_neg (by simp [ha']),if_pos (by simp),zero_add,mul_sum]
  exact sum_congr rfl fun b hb => by rw [z]; simp [ha',show b ≠ 0 by have := (mem_Icc.mp hb).1; omega]

theorem euler : ∀ (N X : ℕ) (σ : ℝ), 1 ≤ N → 1 ≤ X → 0 ≤ σ → σ < 1 / 2 →
      (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, |cN N m n| * (m : ℝ) ^ σ * (n : ℝ) ^ σ) ≤
        ∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (1 + (if p ∣ N then (p : ℝ) - 1 else 1) *
            (∑ a ∈ Finset.Icc 1 X, 1 / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2) := by
  intro N X σ _ hX _ _
  let S := (Icc 2 X).filter Nat.Prime
  have hs : smooth X S = Icc 1 X := by
    apply filter_eq_self.mpr
    intro m hm p hp
    have h := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.two_le,(Nat.le_of_dvd (mem_Icc.mp hm).1 h.2.1).trans
      (mem_Icc.mp hm).2⟩,h.1⟩
  change (∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 X, w N σ m n) ≤ ∏ p ∈ S, factor N X σ p
  rw [← hs]
  suffices aux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      (∑ m ∈ smooth X s, ∑ n ∈ smooth X s, w N σ m n) ≤ ∏ p ∈ s, factor N X σ p from
    aux S fun p hp => (mem_filter.mp hp).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have he : smooth X ∅ = {1} := by
      ext m
      simp [smooth,Nat.primeFactors_eq_empty]
      <;> omega
    simp [he,w,normal,H,f]
  | @insert p s hps ih =>
    intro hp
    have h := hp p (mem_insert_self _ _)
    specialize ih (fun q hq => hp q (mem_insert_of_mem hq))
    rw [prod_insert hps,← fact (N:=N) σ h hX]
    refine le_trans (strip h _ (fun m => sum_nonneg fun n _ => wn N σ m n)) ?_
    refine le_trans (sum_le_sum (fun a _ => sum_le_sum fun m _ =>
      strip h (w N σ (p^a*m)) (wn N σ _))) ?_
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun b _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (wn N σ (p^a) (p^b)))
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [mul_sum]
    exact sum_le_sum fun n hn => (wprod N σ h hps a b hm hn).le

end PeelHead
end

namespace PeelTail

open Finset

theorem difference : (∀ (r d h : ℕ), 1 ≤ r → h ≤ r →
      (∑ i ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - i) * (Nat.choose r i : ℝ) * ((1 + d + i : ℕ) : ℝ) ^ h) =
        if h = r then (Nat.factorial r : ℝ) else 0) := by
  intro r d h _ hh
  have hs := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun x : ℝ => x ^ h) r (1 + (d : ℝ))
  simp only [nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] at hs
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← hs]
  rcases hh.eq_or_lt with rfl | hlt
  · rw [fwdDiff_iter_eq_factorial, if_pos rfl]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt, if_neg hlt.ne]
    rfl

theorem jet : (∀ (Ppp Pout E O γ : ℝ), 0 ≤ Pout → 0 ≤ E → 0 ≤ O → 1 < γ →
      let B : ℝ := Ppp - Pout + E + O
      let D : ℝ := E + γ * O
      let θ : ℝ := 1 - 1 / γ
      Ppp = Pout + B - D + θ * γ * O ∧
      (0 < D →
        let J : ℝ := 4 * E * γ * O / D ^ 2
        0 ≤ 1 - J ∧
        (D / 2) * (1 - Real.sqrt (1 - J)) = min E (γ * O) ∧
        Pout + B - D + (θ * D / 2) * (1 - Real.sqrt (1 - J)) ≤ Ppp ∧
        (let z : ℝ := (D - B) / (θ * D); 0 < z → z < 1 / 2 → (J > 4 * z * (1 - z) ↔ 0 < B - D + θ * min E (γ * O))))) := by
  intro Ppp Pout E O γ _ _ _ hγ B D θ
  have hγ0 : 0 < γ := by linarith
  have hθ : 0 < θ := sub_pos.mpr ((div_lt_one hγ0).mpr hγ)
  have he : Ppp = Pout + B - D + θ * γ * O := by
    dsimp [B, D, θ]
    field_simp
    ring
  refine ⟨he, ?_⟩
  intro hD J
  have hsq : 1 - J = ((E - γ * O) / D)^2 := by
    dsimp only [J]
    field_simp
    dsimp only [D]
    ring
  have hnn : 0 ≤ 1 - J := hsq.symm ▸ sq_nonneg _
  have hm : D / 2 * (1 - Real.sqrt (1 - J)) = min E (γ * O) := by
    rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hD]
    rcases le_total E (γ * O) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      field_simp
      dsimp only [D]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      field_simp
      dsimp only [D]
      ring
  refine ⟨hnn, hm, ?_, ?_⟩
  · have hb := mul_le_mul_of_nonneg_left (min_le_right E (γ * O)) hθ.le
    rw [← hm] at hb
    linarith
  intro z _ hz
  have hz' : θ * D * z = D - B := by
    dsimp only [z]
    field_simp
  have hthr : J > 4 * z * (1 - z) ↔ Real.sqrt (1 - J) < 1 - 2 * z := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ 1 - 2*z), Real.sq_sqrt hnn]
    constructor <;> intro h <;> linarith
  rw [hthr, ← hm]
  have hp : 0 < θ * D := mul_pos hθ hD
  rw [← mul_lt_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

lemma sum_reflect (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Ioo 0 N, f (N - n) = ∑ n ∈ Ioo 0 N, f n := by
  refine sum_bij' (fun n _ => N - n) (fun n _ => N - n) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    intro n hn
    obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hn
    try rw [mem_Ioo]
    omega

lemma sum_paired (N : ℕ) (f : ℕ → ℂ) (hmid : ∀ n, 2*n = N → f n = 0) :
    ∑ n ∈ Ioo 0 N, f n =
      ∑ n ∈ (Ioo 0 N).filter (fun n => 2*n < N), (f n + f (N - n)) := by
  let g := fun n => if 2*n < N then f (N - n) else 0
  rw [sum_add_distrib, sum_filter, sum_filter, ← sum_reflect N g, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n hn
  obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hn
  dsimp only [g]
  rw [Nat.sub_sub_self hnN.le]
  split_ifs <;> first | omega | (simp; done) | (simp; exact hmid n (by omega))

lemma odd_of_unit {N n : ℕ} (hu : IsUnit (n : ZMod (2*N))) : Odd n := by
  exact Nat.coprime_two_right.mp
    (Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime _ _).mp hu)).1

lemma char_flip {N n : ℕ} (hN : Even N) (hn : n < N)
    (χ : DirichletCharacter ℂ (2*N)) (hχ : χ (-1) = -1) :
    χ ((N - n : ℕ) : ZMod (2*N)) =
      -1 * χ ((1 + N : ℕ) : ZMod (2*N)) * χ (n : ZMod (2*N)) := by
  by_cases h : Odd n
  · obtain ⟨k,rfl⟩ := h
    have hzero : (2 : ZMod (2*N)) * (N : ZMod (2*N)) = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*N)
    have he : ((N - (2*k + 1) : ℕ) : ZMod (2*N)) =
        (-1) * ((1 + N : ℕ) : ZMod (2*N)) * ((2*k + 1 : ℕ) : ZMod (2*N)) := by
      rw [Nat.cast_sub hn.le]
      push_cast
      linear_combination (↑k + 1) * hzero
    rw [he, map_mul, map_mul, hχ]
  · have h' : ¬ Odd (N - n) := by
      rw [Nat.odd_iff] at h ⊢
      rw [Nat.even_iff] at hN
      omega
    rw [χ.map_nonunit (mt odd_of_unit h'), χ.map_nonunit (mt odd_of_unit h), mul_zero]

theorem parity : (∀ (N : ℕ) (φ lam : ℕ → ℝ),
      8 ≤ N → Even N →
      (∀ n < N, φ (N - n) = φ n) →
      (∀ n, lam n = 1 ∨ lam n = -1) →
      let wAdv : ℕ → ℝ := fun n =>
        if 2 * n < N then (1 + lam n) * φ n
        else if N < 2 * n ∧ n < N then (1 - lam (N - n)) * φ n
        else 0
      (∀ n, 0 ≤ φ n → 0 ≤ wAdv n) ∧
      (∑ n ∈ Finset.Ioo 0 N, wAdv n * wAdv (N - n)) = 0 ∧
      (∀ χ : DirichletCharacter ℂ (2 * N),
        χ (-1) = -1 → χ ((1 + N : ℕ) : ZMod (2 * N)) = 1 →
        (∑ n ∈ Finset.Ioo 0 N, (wAdv n : ℂ) * χ n) =
          2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => 2 * n < N),
            ((lam n * φ n : ℝ) : ℂ) * χ n) ∧
      (∀ χ : DirichletCharacter ℂ (2 * N),
        χ (-1) = -1 → χ ((1 + N : ℕ) : ZMod (2 * N)) = -1 →
        (∑ n ∈ Finset.Ioo 0 N, (wAdv n : ℂ) * χ n) =
          2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => 2 * n < N), (φ n : ℂ) * χ n)) := by
  intro N φ lam _ hN hφ hlam wAdv
  have hlo (n : ℕ) (hn : 2 * n < N) :
      wAdv n = (1 + lam n) * φ n := if_pos hn
  have hmid (n : ℕ) (hn : 2 * n = N) : wAdv n = 0 := by
    dsimp only [wAdv]
    rw [if_neg (by omega), if_neg (by omega)]
  have hhi (n : ℕ) (hn : 0 < n) (hn' : 2 * n < N) :
      wAdv (N - n) = (1 - lam n) * φ n := by
    dsimp only [wAdv]
    rw [if_neg (by omega), if_pos (by omega), Nat.sub_sub_self (by omega : n ≤ N),
      hφ n (by omega)]
  have hzero (n : ℕ) (hn : 0 < n) (hn' : 2 * n < N) : wAdv n * wAdv (N - n) = 0 := by
    rw [hlo n hn', hhi n hn hn']
    rcases hlam n with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    dsimp only [wAdv]
    split_ifs
    · rcases hlam n with h | h <;> rw [h] <;> nlinarith
    · rcases hlam (N-n) with h | h <;> rw [h] <;> nlinarith
    · exact le_rfl
  · refine sum_eq_zero ?_
    intro n hn
    obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hn
    rcases lt_trichotomy (2*n) N with h | h | h
    · exact hzero n hn0 h
    · rw [hmid n h, zero_mul]
    · have ht := hzero (N-n) (by omega) (by omega)
      rw [Nat.sub_sub_self hnN.le, mul_comm] at ht
      exact ht
  all_goals
    intro χ hχ hs
    rw [sum_paired N _ (by intro n hn; simp [hmid n hn]), mul_sum]
    refine sum_congr rfl ?_
    intro n hn
    obtain ⟨hnI, hn'⟩ := mem_filter.mp hn
    obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hnI
    rw [hlo n hn', hhi n hn0 hn', char_flip hN hnN χ hχ, hs]
    push_cast
    ring

end PeelTail

theorem Conjectures.Goldbach.RoughDivisorPeelingNormalJetAndParitySieve : (
by
  classical
  exact
    let cN : ℕ → ℕ → ℕ → ℝ := fun N m n =>
      ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
        if Nat.gcd d1 d2 ∣ N then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) /
            ((Nat.lcm d1 d2 : ℝ) * ((m / d1 : ℕ) : ℝ) * ((n / d2 : ℕ) : ℝ))
        else 0
    (∀ (n Y : ℕ), 1 ≤ n →
      ArithmeticFunction.vonMangoldt n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ Y),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) +
        (∑ d ∈ n.divisors.filter (fun d => Y < d ∧ d < n),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ))) ∧
    (∀ (d e N : ℕ), 1 ≤ d → 1 ≤ e → 1 ≤ N →
      ((Finset.range (Nat.lcm d e)).filter (fun i => d ∣ i ∧ i % e = N % e)).card =
        if Nat.gcd d e ∣ N then 1 else 0) ∧
    (∀ (N p a b : ℕ), 1 ≤ N → p.Prime →
      cN N (p ^ a) (p ^ b) =
        if a = 0 ∧ b = 0 then 1
        else if a = 0 ∨ b = 0 then 0
        else ((if p ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) ^ (a + b))) ∧
    (∀ (N X : ℕ) (σ : ℝ), 1 ≤ N → 1 ≤ X → 0 ≤ σ → σ < 1 / 2 →
      (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, |cN N m n| * (m : ℝ) ^ σ * (n : ℝ) ^ σ) ≤
        ∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (1 + (if p ∣ N then (p : ℝ) - 1 else 1) *
            (∑ a ∈ Finset.Icc 1 X, 1 / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2)) ∧
    (∀ (r d h : ℕ), 1 ≤ r → h ≤ r →
      (∑ i ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - i) * (Nat.choose r i : ℝ) * ((1 + d + i : ℕ) : ℝ) ^ h) =
        if h = r then (Nat.factorial r : ℝ) else 0) ∧
    (∀ (Ppp Pout E O γ : ℝ), 0 ≤ Pout → 0 ≤ E → 0 ≤ O → 1 < γ →
      let B : ℝ := Ppp - Pout + E + O
      let D : ℝ := E + γ * O
      let θ : ℝ := 1 - 1 / γ
      Ppp = Pout + B - D + θ * γ * O ∧
      (0 < D →
        let J : ℝ := 4 * E * γ * O / D ^ 2
        0 ≤ 1 - J ∧
        (D / 2) * (1 - Real.sqrt (1 - J)) = min E (γ * O) ∧
        Pout + B - D + (θ * D / 2) * (1 - Real.sqrt (1 - J)) ≤ Ppp ∧
        (let z : ℝ := (D - B) / (θ * D); 0 < z → z < 1 / 2 → (J > 4 * z * (1 - z) ↔ 0 < B - D + θ * min E (γ * O))))) ∧
    (∀ (N : ℕ) (φ lam : ℕ → ℝ),
      8 ≤ N → Even N →
      (∀ n < N, φ (N - n) = φ n) →
      (∀ n, lam n = 1 ∨ lam n = -1) →
      let wAdv : ℕ → ℝ := fun n =>
        if 2 * n < N then (1 + lam n) * φ n
        else if N < 2 * n ∧ n < N then (1 - lam (N - n)) * φ n
        else 0
      (∀ n, 0 ≤ φ n → 0 ≤ wAdv n) ∧
      (∑ n ∈ Finset.Ioo 0 N, wAdv n * wAdv (N - n)) = 0 ∧
      (∀ χ : DirichletCharacter ℂ (2 * N),
        χ (-1) = -1 → χ ((1 + N : ℕ) : ZMod (2 * N)) = 1 →
        (∑ n ∈ Finset.Ioo 0 N, (wAdv n : ℂ) * χ n) =
          2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => 2 * n < N),
            ((lam n * φ n : ℝ) : ℂ) * χ n) ∧
      (∀ χ : DirichletCharacter ℂ (2 * N),
        χ (-1) = -1 → χ ((1 + N : ℕ) : ZMod (2 * N)) = -1 →
        (∑ n ∈ Finset.Ioo 0 N, (wAdv n : ℂ) * χ n) =
          2 * ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => 2 * n < N), (φ n : ℂ) * χ n))
) := by
  classical
  intro cN
  exact ⟨PeelHead.peel, PeelHead.crt, PeelHead.pp, PeelHead.euler,
    PeelTail.difference, PeelTail.jet, PeelTail.parity⟩
