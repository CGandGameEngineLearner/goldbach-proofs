import Mathlib

namespace UpperClock

theorem logEstimate (t x y b : ℝ) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (h : t*x ≤ t*y+b*y) : t*(Real.log x - Real.log y) ≤ b := by
  rw [← Real.log_div hx.ne' hy.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) ht)
  field_simp
  linarith

theorem powerEstimate (a b d D u v : ℕ) (hd : 0 < d) (lr : 2^a ≤ 3^b+d)
    (rl : 3^b ≤ 2^a+d) (r : 3^b ≤ 2*2^a)
    (sep : 1 ≤ (D : ℝ) * (b : ℝ)^u * |(a : ℝ)*Real.log 2 - (b : ℝ)*Real.log 3|^v) :
    (b*3^b/d)^v ≤ D*2^v*b^(u+v) := by
  let t := b*3^b/d
  have h : t*d ≤ b*3^b := (Nat.le_div_iff_mul_le hd).mp le_rfl
  have e₁ : t*2^a ≤ t*3^b+2*b*3^b := by
    nlinarith only [h,Nat.mul_le_mul_left t lr,Nat.zero_le (b*3^b)]
  have e₂ : t*3^b ≤ t*2^a+2*b*2^a := by
    nlinarith only [h,Nat.mul_le_mul_left t rl,Nat.mul_le_mul_left b r]
  have e : (t:ℝ)*|(a:ℝ)*Real.log 2-(b:ℝ)*Real.log 3| ≤ 2*b := by
    rw [← Real.log_pow,← Real.log_pow,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t),← abs_mul]
    apply abs_le.mpr
    constructor
    · rw [neg_le,← mul_neg, neg_sub]
      exact logEstimate _ _ _ _ (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast e₂)
    · exact logEstimate _ _ _ _ (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast e₁)
  have z : (t:ℝ)^v ≤ (D:ℝ)*2^v*(b:ℝ)^(u+v) := by
    calc
      _ ≤ (t:ℝ)^v*((D : ℝ)*b^u*|(a:ℝ)*Real.log 2-b*Real.log 3|^v) :=
        le_mul_of_one_le_right (by positivity) sep
      _ = (D : ℝ)*b^u*((t:ℝ)*|(a:ℝ)*Real.log 2-b*Real.log 3|)^v := by rw [mul_pow]; ring
      _ ≤ (D : ℝ)*b^u*(2*(b:ℝ))^v :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e v) (by positivity)
      _ = _ := by rw [mul_pow,pow_add];ring
  exact_mod_cast z

theorem supPower (s : Finset ℕ) (f : ℕ → ℕ) (v a : ℕ) (hv : 0 < v)
    (h : ∀ b ∈ s, f b ^ v ≤ a) : s.sup f ^ v ≤ a := by
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e, zero_pow hv.ne']
  obtain ⟨b,hb,hf⟩ := Finset.sup_mem_of_nonempty (f:=f) e
  rw [← hf]
  exact h b hb

end UpperClock

open UpperClock

theorem Conjectures.Collatz.CrossPowers : (by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∀ u v p q D : ℕ, 0 < v → 0 < q → 0 < D → q*(u+v) < p*v →
      (∀ a b : ℕ, 0 < a → 0 < b →
        1 ≤ (D : ℝ) * (b : ℝ)^u * |(a : ℝ)*Real.log 2 - (b : ℝ)*Real.log 3|^v) →
      ((∃ C : ℕ, ∀ x n : ℕ, Q x n → n^p ≤ C*(max x (T^[n] x))^q) ↔ (∃ N : ℕ, cutoff N)))) := by
  intro A J K U R T Q cutoff u v p q D hv hq hD hp sep
  let B := D*2^v*2^(u+v)
  have sep' (b : ℕ) (hb : 0 < b) : J b ^ v ≤ D*2^v*b^(u+v) ∧ U b ^ v ≤ D*2^v*b^(u+v) := by
    let l := Nat.log 2 (3^b)
    have la : 0 < l := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((by decide : 2^1 ≤ (3:ℕ)^1).trans (Nat.pow_le_pow_right (by decide) hb))
    have le : 2^l < 3^b := by
      refine (Nat.pow_log_le_self 2 (by positivity)).lt_of_ne ?_
      intro e
      have t : Even (2^l) := Nat.even_pow.mpr ⟨by decide, la.ne'⟩
      rw [e] at t
      exact Nat.not_even_iff_odd.mpr (show Odd ((3:ℕ)^b) from Odd.pow (by decide : Odd (3:ℕ))) t
    have gt : 3^b < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
    constructor
    · apply powerEstimate (l+1) b (2^(l+1)-3^b) D u v <;> first | exact sep _ _ (by omega) hb | omega
    · apply powerEstimate l b (3^b-2^l) D u v
      · omega
      · omega
      · omega
      · rw [pow_succ'] at gt;omega
      exact sep l b la hb
  have bound (n : ℕ) (hn : 0 < n) : R n ^ v ≤ 2^v*B*n^(u+v) := by
    let c := B*n^(u+v)
    have maxb (b : ℕ) (hb : b ≤ 2*n) : D*2^v*b^(u+v) ≤ c := by
      apply (Nat.mul_le_mul_left (D*2^v) (Nat.pow_le_pow_left hb (u+v))).trans
      rw [mul_pow]
      unfold c B
      exact le_of_eq (by ring)
    have hb : 0 < B := by unfold B; positivity
    have nk : n^v ≤ c :=
      (Nat.pow_le_pow_right hn (by omega : v ≤ u+v)).trans
        (Nat.le_mul_of_pos_left _ hb)
    have k : K n ^ v ≤ c := by
      apply supPower _ _ _ _ hv
      intro b he
      obtain ⟨h,g⟩ := Finset.mem_Ioc.mp he
      exact (sep' b (by omega)).1.trans (maxb b g)
    have w : (Finset.Icc 1 (2*n)).sup U ^ v ≤ c := by
      apply supPower _ _ _ _ hv
      intro b he
      obtain ⟨h,g⟩ := Finset.mem_Icc.mp he
      exact (sep' b h).2.trans (maxb b g)
    let m := max (max (K n) n) ((Finset.Icc 1 (2*n)).sup U)
    have hm : m^v ≤ c := by
      unfold m; simp only [max_def];split_ifs <;> assumption
    have rle : R n ≤ 2*m := by unfold R m;omega
    apply (Nat.pow_le_pow_left rle v).trans
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C^v * (2^v*(2^v*B))^q, ?_⟩
    intro x n gx
    have a := hC x n gx
    obtain ⟨_,hn,_,_,hm,hr⟩ := gx
    have em := hm.trans (Nat.mul_le_mul_left 2 hr)
    have hvb : max x (T^[n] x) ^ v ≤ 2^v*(2^v*B)*n^(u+v) := by
      apply (Nat.pow_le_pow_left em v).trans
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_left _ (bound n hn)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=(u+v)*q) hn)
    calc
      n*n^((u+v)*q) = n^((u+v)*q+1) := (pow_succ' _ _).symm
      _ ≤ n^(p*v) := Nat.pow_le_pow_right hn (by rw [mul_comm (u+v)];exact hp)
      _ = (n^p)^v := pow_mul _ _ _
      _ ≤ (C*max x (T^[n] x)^q)^v := Nat.pow_le_pow_left a v
      _ = C^v*(max x (T^[n] x)^v)^q := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm q v]
      _ ≤ C^v*(2^v*(2^v*B)*n^(u+v))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvb q)
      _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]
  · rintro ⟨N,hN⟩
    refine ⟨N^p,?_⟩
    intro x n g
    exact (Nat.pow_le_pow_left (hN x n g) p).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (g.1.trans_le (le_max_left _ _))))
