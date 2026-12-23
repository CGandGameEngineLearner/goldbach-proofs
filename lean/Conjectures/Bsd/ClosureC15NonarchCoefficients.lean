import Mathlib

/-
Nonarchimedean coefficient estimates, following openai/math
OAI/NumberTheory/BSD/RADCOM/EC/Local/Sharp.lean (Apache-2.0, revision
25d68c071b4859f800ddbe07a3d51f37830104d2): Fourier extraction on circles and
the parity splitting over the two points with the same x coordinate.
-/

namespace Conjectures.Bsd.C15NonarchAux
open Filter Topology

variable {F : Type} [Field F] (v : AbsoluteValue F ℝ)
  (hv : ∀ x y : F, v (x + y) ≤ max (v x) (v y))
include hv

theorem nat_le_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hv _ _).trans (max_le ih (by simp))

theorem int_le_one (z : ℤ) : v (z : F) ≤ 1 := by
  cases z with
  | ofNat n => simpa using nat_le_one v hv n
  | negSucc n =>
    rw [Int.cast_negSucc, AbsoluteValue.map_neg]
    exact_mod_cast nat_le_one v hv (n + 1)

theorem add_eq_left {s t : F} (h : v t < v s) : v (s + t) = v s := by
  refine le_antisymm ((hv s t).trans (max_le le_rfl h.le)) ?_
  have e := hv (s + t) (-t)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at e
  rcases le_max_iff.mp e with e | e
  · exact e
  · exact absurd e (not_le.mpr h)

theorem sum_le {α : Type} (S : Finset α) (f : α → F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ k ∈ S, v (f k) ≤ A) : v (∑ k ∈ S, f k) ≤ A := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (Finset.mem_insert_self a S))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem exists_unit (M : ℕ) : ∃ N : ℕ, M < N ∧ v (N : F) = 1 := by
  obtain ⟨q₁, h₁, p₁⟩ := Nat.exists_infinite_primes (M + 1)
  obtain ⟨q₂, h₂, p₂⟩ := Nat.exists_infinite_primes (q₁ + 1)
  by_contra hno
  push Not at hno
  have l₁ : v (q₁ : F) < 1 := lt_of_le_of_ne (nat_le_one v hv q₁) (hno q₁ (by omega))
  have l₂ : v (q₂ : F) < 1 := lt_of_le_of_ne (nat_le_one v hv q₂) (hno q₂ (by omega))
  have cop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes p₁ p₂).mpr (by omega)
  have bez := Nat.gcd_eq_gcd_ab q₁ q₂
  rw [cop.gcd_eq_one] at bez
  have e : (1 : F) = (q₁ : F) * ((q₁.gcdA q₂ : ℤ) : F) + (q₂ : F) * ((q₁.gcdB q₂ : ℤ) : F) := by
    have := congrArg (fun z : ℤ => (z : F)) bez
    push_cast at this
    exact this
  have k := hv ((q₁ : F) * ((q₁.gcdA q₂ : ℤ) : F)) ((q₂ : F) * ((q₁.gcdB q₂ : ℤ) : F))
  rw [← e, map_one, map_mul, map_mul] at k
  have a₁ : v (q₁ : F) * v ((q₁.gcdA q₂ : ℤ) : F) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (int_le_one v hv _)) l₁
  have a₂ : v (q₂ : F) * v ((q₁.gcdB q₂ : ℤ) : F) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (int_le_one v hv _)) l₂
  exact absurd k (not_le.mpr (max_lt a₁ a₂))

theorem cauchy [IsAlgClosed F] [CharZero F] {ι : Type} (s : Finset ι) (p : ι → ℕ) (c : ι → F)
    (inj : Set.InjOn p s) (x : F) {A : ℝ}
    (h : ∀ z, v z = v x → v (∑ i ∈ s, c i * z ^ p i) ≤ A)
    {i : ι} (hi : i ∈ s) :
    v (c i * x ^ p i) ≤ A := by
  obtain ⟨n, l, r⟩ := exists_unit v hv (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F n
  have vζ : v ζ = 1 := by
    rw [← pow_left_inj₀ (v.nonneg _) zero_le_one pos.ne', ← map_pow, hζ.pow_eq_one,
      map_one, one_pow]
  have hA : 0 ≤ A := (v.nonneg _).trans (h x rfl)
  let G (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, G k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at vζ)
    unfold G
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n, pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k : ℕ) : v (G k) ≤ A := by
    have a : G k = (∑ j ∈ s, c j * (x * ζ ^ k) ^ p j) / (ζ ^ p i) ^ k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [div_pow, mul_pow, pow_right_comm ζ k]; ring)
    rw [a, map_div₀, map_pow, map_pow, vζ, one_pow, one_pow, div_one]
    exact h _ (by simp [vζ])
  have ub := sum_le v hv (Finset.range n) G hA (fun k _ ↦ b k)
  rw [sum, map_mul, r, mul_one] at ub
  exact ub

theorem curve_abs {a b x y : F} (ha : v a ≤ 1) (hb : v b ≤ 1) (hx : 1 < v x)
    (e : y ^ 2 = x ^ 3 + a * x + b) : v y ^ 2 = v x ^ 3 := by
  have x0 : 0 ≤ v x := v.nonneg _
  have h2 : 1 < v x ^ 2 := one_lt_pow₀ hx (by norm_num)
  have h3 : 1 < v x ^ 3 := one_lt_pow₀ hx (by norm_num)
  have c1 : v x < v x ^ 3 := by
    calc v x = v x * 1 := (mul_one _).symm
      _ < v x * v x ^ 2 := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = v x ^ 3 := by ring
  have hax : v (a * x) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_left x0 ha
  have hrest : v (a * x + b) < v (x ^ 3) := by
    rw [map_pow]
    refine lt_of_le_of_lt (hv _ _) (max_lt (lt_of_le_of_lt hax c1) ?_)
    exact lt_of_le_of_lt hb h3
  have := add_eq_left v hv hrest
  rw [← add_assoc] at this
  rw [← map_pow, e, this, map_pow]

end Conjectures.Bsd.C15NonarchAux

namespace Conjectures.Bsd.C15NonarchAux

theorem parity {F : Type} [Field F] (k : ℕ) (u e : Fin k → ℕ) (c : Fin k → F) (x y : F)
    (he : ∀ i, e i ≤ 1) (i : Fin k) :
    2 * ((Finset.univ.filter (fun j : Fin k => e j = e i)).sum
      (fun j => c j * x ^ (u j))) * y ^ (e i) =
    Finset.univ.sum (fun j => c j * x ^ (u j) * y ^ (e j)) +
    (-1 : F) ^ (e i) * Finset.univ.sum (fun j => c j * x ^ (u j) * (-y) ^ (e j)) := by
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := he i
  have hj := he j
  rcases (show e i = 0 ∨ e i = 1 by omega) with h | h <;>
    rcases (show e j = 0 ∨ e j = 1 by omega) with h' | h' <;>
    rw [h, h'] <;> norm_num <;> ring

end Conjectures.Bsd.C15NonarchAux

open Filter Topology Conjectures.Bsd.C15NonarchAux in
theorem Conjectures.Bsd.ClosureC15NonarchCoefficients : (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (v : AbsoluteValue F ℝ),
  (∀ x y : F, v (x+y) ≤ max (v x) (v y)) →
  (∀ M : ℕ, ∃ N : ℕ, M < N ∧ v (N : F) = 1) ∧
  (∀ (k : ℕ) (s : Finset (Fin k)) (u : Fin k → ℕ) (c : Fin k → F)
    (x : F) (B : ℝ), Set.InjOn u (↑s : Set (Fin k)) →
    (∀ z : F, v z = v x → v (s.sum (fun i => c i * z^(u i))) ≤ B) →
    ∀ i ∈ s, v (c i * x^(u i)) ≤ B) ∧
  (∀ (a b x y : F), v a ≤ 1 → v b ≤ 1 → 1 < v x →
    y^2 = x^3 + a*x + b → (v y)^2 = (v x)^3) ∧
  (∀ (k : ℕ) (u e : Fin k → ℕ) (c : Fin k → F) (x y : F),
    (∀ i, e i ≤ 1) → ∀ i : Fin k,
    2 * ((Finset.univ.filter (fun j : Fin k => e j = e i)).sum
      (fun j => c j * x^(u j))) * y^(e i) =
    Finset.univ.sum (fun j => c j * x^(u j) * y^(e j)) +
    (-1 : F)^(e i) * Finset.univ.sum (fun j => c j * x^(u j) * (-y)^(e j))) ∧
  (∀ (n k : ℕ) (a b : F) (u e : Fin k → ℕ) (c : Fin k → F) (B : ℝ),
    v a ≤ 1 → v b ≤ 1 → 0 ≤ B →
    (∀ i, e i ≤ 1) → Function.Injective (fun i => (u i,e i)) →
    (∀ i, 2*u i + 3*e i ≤ n) →
    (∀ (t : ℝ), 0 < t → t < 1 → ∀ x y : F,
      v x * t^2 = 1 → y^2 = x^3 + a*x + b →
      v (Finset.univ.sum (fun j => c j * x^(u j) * y^(e j))) * t^n ≤ B) →
    (∀ (t : ℝ), 0 < t → t < 1 → (∃ z : F, v z = t) →
      ∀ i : Fin k, v (c i) * t^(n - (2*u i + 3*e i)) ≤ B / v (2 : F)) ∧
    ((∃ z : F, 0 < v z ∧ v z < 1) →
      ∀ i : Fin k, v (c i) ≤ B / v (2 : F)))) := by
  intro F _ _ _ v hv
  have circle : ∀ (n k : ℕ) (a b : F) (u e : Fin k → ℕ) (c : Fin k → F) (B : ℝ),
      v a ≤ 1 → v b ≤ 1 → 0 ≤ B →
      (∀ i, e i ≤ 1) → Function.Injective (fun i => (u i,e i)) →
      (∀ i, 2*u i + 3*e i ≤ n) →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ x y : F,
        v x * t^2 = 1 → y^2 = x^3 + a*x + b →
        v (Finset.univ.sum (fun j => c j * x^(u j) * y^(e j))) * t^n ≤ B) →
      (∀ (t : ℝ), 0 < t → t < 1 → (∃ z : F, v z = t) →
        ∀ i : Fin k, v (c i) * t^(n - (2*u i + 3*e i)) ≤ B / v (2 : F)) := by
    intro n k a b u e c B ha hb hB he inj hn hev t ht ht1 ⟨w, hw⟩ i
    set j := n - (2 * u i + 3 * e i) with hj
    have hj' : 2 * u i + 3 * e i + j = n := by have := hn i; omega
    have v2 : 0 < v (2 : F) := v.pos (by norm_num)
    let x := (w ^ 2)⁻¹
    have xabs : v x * t ^ 2 = 1 := by
      rw [map_inv₀, map_pow, hw, inv_mul_cancel₀ (by positivity)]
    let s := Finset.univ.filter (fun l => e l = e i)
    have sinj : Set.InjOn u s := by
      simp only [s, Set.InjOn, Finset.mem_coe, Finset.mem_filter]
      rintro l ⟨-, hl⟩ m ⟨-, hm⟩ hlm
      exact inj (Prod.ext hlm (hl.trans hm.symm))
    let T := t ^ (2 * u i + j)
    have tpos : 0 < T := by positivity
    have eqT : v (c i) * t ^ j = v (c i * x ^ u i) * T := by
      rw [map_mul, map_pow, mul_assoc]
      congr 1
      unfold T
      rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow, xabs, one_pow, one_mul]
    rw [eqT, ← le_div_iff₀ tpos]
    apply cauchy v hv s u c sinj x _ (by simp [s])
    intro z hz
    have zt : v z * t ^ 2 = 1 := by rw [hz, xabs]
    have zbig : 1 < v z := by
      have : v z = (t ^ 2)⁻¹ := by field_simp; linarith
      rw [this]
      exact one_lt_inv₀ (by positivity) |>.mpr (by nlinarith)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 + a * z + b) (by norm_num : 0 < 2)
    have ye : y ^ 2 = z ^ 3 + a * z + b := hy
    have yabs : v y * t ^ 3 = 1 := by
      have c := curve_abs v hv ha hb zbig ye
      have h6 : (v y * t ^ 3) ^ 2 = 1 := by
        rw [mul_pow, c, ← pow_mul, show t ^ (3 * 2) = (t ^ 2) ^ 3 by ring, ← mul_pow, zt,
          one_pow]
      exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).mp h6
    have yi : v y ^ e i * t ^ (3 * e i) = 1 := by
      rw [pow_mul, ← mul_pow, yabs, one_pow]
    have ye' : (-y) ^ 2 = z ^ 3 + a * z + b := by rw [neg_sq]; exact ye
    let S := ∑ l ∈ s, c l * z ^ u l
    have par := parity k u e c z y he i
    have pair : v (2 * S * y ^ e i) * t ^ n ≤ B := by
      change v (2 * (Finset.univ.filter (fun l => e l = e i)).sum (fun l => c l * z ^ u l) *
        y ^ e i) * t ^ n ≤ B
      rw [par]
      refine (mul_le_mul_of_nonneg_right (hv _ _) (by positivity)).trans ?_
      rw [map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
        max_mul_of_nonneg _ _ (by positivity)]
      exact max_le (hev t ht ht1 z y zt ye) (hev t ht ht1 z (-y) zt ye')
    rw [le_div_iff₀ tpos, le_div_iff₀ v2]
    calc v S * T * v 2 = v S * T * v 2 * (v y ^ e i * t ^ (3 * e i)) := by rw [yi, mul_one]
      _ = v (2 * S * y ^ e i) * t ^ n := by
        rw [map_mul, map_mul, map_pow, ← hj']
        unfold T
        ring
      _ ≤ B := pair
  refine ⟨exists_unit v hv, fun k s u c x B inj h i hi => cauchy v hv s u c inj x h hi,
    fun a b x y ha hb hx e => curve_abs v hv ha hb hx e,
    fun k u e c x y he i => parity k u e c x y he i, ?_⟩
  intro n k a b u e c B ha hb hB he inj hn hev
  have first := circle n k a b u e c B ha hb hB he inj hn hev
  refine ⟨first, ?_⟩
  rintro ⟨z, hz0, hz1⟩ i
  set j := n - (2 * u i + 3 * e i)
  let P₀ := v z
  let t (m : ℕ) := P₀ ^ ((m : ℝ)⁻¹)
  have lim : Tendsto t atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := P₀)).rpow
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop (𝕜 := ℝ)) (.inl hz0.ne')
  suffices h' : v (c i) * (1 : ℝ) ^ j ≤ B / v 2 by simpa using h'
  apply le_of_tendsto ((lim.pow j).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have tm : 0 < t m := Real.rpow_pos_of_pos hz0 _
  have tm' : t m < 1 := Real.rpow_lt_one hz0.le hz1 (by positivity)
  have tv : ∃ w : F, v w = t m := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hm
    refine ⟨w, ?_⟩
    unfold t P₀
    rw [← hw, map_pow, Real.pow_rpow_inv_natCast (v.nonneg _) hm.ne']
  exact first (t m) tm tm' tv i
