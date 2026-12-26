import Mathlib

namespace Envelope
lemma lower (m b : ℕ) :
    ((m:ℤ)+b) * (m:ℤ)^b ≤ (m:ℤ) * ((m:ℤ)+1)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    push_cast
    rw [pow_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (m:ℤ)+1)
    nlinarith [show 0 ≤ (b:ℤ) * (m:ℤ)^b by positivity]

lemma upper (m b : ℕ) (hb : b ≤ 2*m) :
    (2*(m:ℤ)+1-b) * ((m:ℤ)+1)^b ≤ (2*(m:ℤ)+1+b) * (m:ℤ)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := ih (by omega)
    have hs : 0 < 2*(m:ℤ)+1-b := by omega
    have ht : (2*(m:ℤ)-b)*((m:ℤ)+1)*(2*(m:ℤ)+1+b) ≤
        (2*(m:ℤ)+2+b)*m*(2*(m:ℤ)+1-b) := by nlinarith [sq_nonneg (b:ℤ)]
    push_cast
    rw [pow_succ, pow_succ]
    apply le_of_mul_le_mul_right _ hs
    have he := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (2*(m:ℤ)-b)*((m:ℤ)+1) by apply mul_nonneg <;> omega)
    have hf := mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℤ)^b by positivity)
    linarith only [he,hf]

lemma upcase {m v w b n : ℕ} (hm : 0 < m) (hn : b ≤ 2*n) (ha : n < m)
    (h : v*m^b ≤ w*(m+1)^b) (hw : w < v) :
    (m-n)*(v-w) ≤ b*w := by
  have hh := upper m b (by omega)
  have hh' : (v:ℤ)*m^b ≤ (w:ℤ)*((m:ℤ)+1)^b := by exact_mod_cast h
  have h₁ := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*(m:ℤ)+1-b by omega)
  have h₃ : (2*(m:ℤ)+1-b)*v ≤ (2*(m:ℤ)+1+b)*w := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℤ)^b)
    linarith only [h₁,h₂]
  have h₄ : ((m:ℤ)-n)*(v-w) ≤ (b:ℤ)*w := by
    nlinarith only [h₃,mul_nonneg (by omega : 0 ≤ 2*(n:ℤ)+1-b) (by omega : 0 ≤ (v:ℤ)-w)]
  have : ((↑(m-n):ℤ) * (↑(v-w):ℤ)) ≤ (b:ℤ)*w := by
    rw [Int.natCast_sub ha.le,Int.natCast_sub hw.le]; exact h₄
  exact_mod_cast this

lemma lowcase {m v w b : ℕ} (hm : 0 < m) (hw : w < v)
    (h : m*(v-w) ≤ b*w) : v*m^b ≤ w*(m+1)^b := by
  have h' : (m:ℤ)*(v-w) ≤ (b:ℤ)*w := by
    rw [← Int.natCast_sub hw.le]
    exact_mod_cast h
  have ht := mul_le_mul_of_nonneg_left (lower m b) (Int.natCast_nonneg w)
  have hu := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (m:ℤ)^b)
  have : (v:ℤ)*(m:ℤ)^b ≤ (w:ℤ)*((m:ℤ)+1)^b := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℤ))
    linarith only [ht,hu]
  exact_mod_cast this
end Envelope

theorem Conjectures.Collatz.CrossEnvelope : (by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let W : ℕ → ℕ → Prop := fun n m => ∃ a b : ℕ, 0 < b ∧ b ≤ 2*n ∧ 3^b < 2^a ∧ 2^a * m^b ≤ 3^b * (m+1)^b;
    ∀ n m : ℕ, 0 < n → 0 < m → 2*n ≤ K n ∧ (m ≤ K n → W n m) ∧ (W n m → m ≤ K n + n))) := by
  intro A J K W n m hn hm
  have hA (b : ℕ) : 3^b < 2^(A b) := Nat.lt_pow_succ_log_self (by decide) _
  have hd (b : ℕ) : 0 < 2^(A b)-3^b := Nat.sub_pos_of_lt (hA b)
  have hi : 2*n ∈ Finset.Ioc n (2*n) := Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩
  constructor
  · refine le_trans ?_ (show J (2*n) ≤ K n from Finset.le_sup hi)
    apply (Nat.le_div_iff_mul_le (hd _)).mpr
    have hh : 2 ^ A (2*n) ≤ 2 * 3^(2*n) := by
      unfold A
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by positivity))
    exact Nat.mul_le_mul_left _ (by omega)
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_sup (Finset.Ioc n (2*n)) ⟨_,hi⟩ J
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hb
    exact ⟨A b,b,by omega,h₂,hA b,Envelope.lowcase hm (hA b)
      ((Nat.le_div_iff_mul_le (hd b)).mp (h.trans_eq he))⟩
  · rintro ⟨a,b,hb,hb',hw,h⟩
    by_cases hmn : m ≤ n
    · omega
    obtain ⟨u,hu,h₁,h₂⟩ : ∃ u : ℕ, 0 < u ∧ n < b*u ∧ b*u ≤ 2*n := by
      by_cases h₁ : n < b
      · exact ⟨1,by decide,by simpa,by simpa⟩
      refine ⟨n/b+1,Nat.succ_pos _,?_,?_⟩ <;> rw [Nat.mul_add,mul_one] <;>
        have := Nat.div_add_mod n b <;> have := Nat.mod_lt n hb <;> omega
    have hf := Nat.pow_lt_pow_left hw hu.ne'
    rw [← pow_mul, ← pow_mul] at hf
    have hl : A (b*u) ≤ a*u := Nat.log_lt_of_lt_pow (by positivity) hf
    have he := Nat.pow_le_pow_left h u
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at he
    have he' := (Nat.mul_le_mul_right (m^(b*u))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hl)).trans he
    have hk : J (b*u) ≤ K n := Finset.le_sup (Finset.mem_Ioc.mpr ⟨h₁,h₂⟩)
    have hfinal : m-n ≤ J (b*u) := (Nat.le_div_iff_mul_le (hd _)).mpr
      (Envelope.upcase hm h₂ (by omega) he' (hA _))
    omega
