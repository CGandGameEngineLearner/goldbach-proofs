import Mathlib

/-!
Filtration calculus for 3 by 3 matrices over `Z[A,B,C]` (for Lemma reflection24).

`low n p` : every monomial of `p` has total degree at least `n` (that is, `p` lies in `m^n`).
`Lead l W U` : `U` lies in `m^l` and `W = 1 + U` modulo `m^(l+1)`.
Main facts: leading terms add under products, negate under inverses, scale under powers,
and the leading term of a group commutator is the matrix commutator.
-/

namespace SurfaceCore

open MvPolynomial

/-- Polynomials in the three letters `A, B, C`. -/
abbrev P3 := MvPolynomial (Fin 3) ℤ

/-- Three by three matrices over `P3`. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) P3

/-- `p` lies in the `n`-th power of the ideal of the letters. -/
def low (n : ℕ) (p : P3) : Prop := ∀ s ∈ p.support, n ≤ s.degree

theorem low_zero (n : ℕ) : low n 0 := by
  intro s hs; simp at hs

theorem low_zero_left (p : P3) : low 0 p := fun _ _ => Nat.zero_le _

theorem low_mono {m n : ℕ} (h : m ≤ n) {p : P3} (hp : low n p) : low m p :=
  fun s hs => h.trans (hp s hs)

theorem low_add {n : ℕ} {p q : P3} (hp : low n p) (hq : low n q) : low n (p + q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

theorem low_neg {n : ℕ} {p : P3} (hp : low n p) : low n (-p) := by
  intro s hs
  rw [MvPolynomial.support_neg] at hs
  exact hp s hs

theorem low_sub {n : ℕ} {p q : P3} (hp : low n p) (hq : low n q) : low n (p - q) := by
  rw [sub_eq_add_neg]; exact low_add hp (low_neg hq)

theorem low_mul {m n : ℕ} {p q : P3} (hp : low m p) (hq : low n q) : low (m + n) (p * q) := by
  intro s hs
  have := MvPolynomial.support_mul p q hs
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp this
  rw [map_add]
  exact Nat.add_le_add (hp x hx) (hq y hy)

theorem low_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → P3) (h : ∀ i ∈ s, low n (f i)) :
    low n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using low_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact low_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem low_zsmul {n : ℕ} (z : ℤ) {p : P3} (hp : low n p) : low n (z • p) := by
  intro s hs
  exact hp s (MvPolynomial.support_smul hs)

theorem low_X (i : Fin 3) : low 1 (X i : P3) := by
  intro s hs
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
  subst hs
  simp [Finsupp.degree_single]

/-- Matrix version. -/
def mlow (n : ℕ) (M : M3) : Prop := ∀ i j, low n (M i j)

theorem mlow_zero (n : ℕ) : mlow n 0 := fun _ _ => low_zero n

theorem mlow_zero_left (M : M3) : mlow 0 M := fun _ _ => low_zero_left _

theorem mlow_mono {m n : ℕ} (h : m ≤ n) {M : M3} (hM : mlow n M) : mlow m M :=
  fun i j => low_mono h (hM i j)

theorem mlow_add {n : ℕ} {M N : M3} (hM : mlow n M) (hN : mlow n N) : mlow n (M + N) :=
  fun i j => low_add (hM i j) (hN i j)

theorem mlow_neg {n : ℕ} {M : M3} (hM : mlow n M) : mlow n (-M) :=
  fun i j => low_neg (hM i j)

theorem mlow_sub {n : ℕ} {M N : M3} (hM : mlow n M) (hN : mlow n N) : mlow n (M - N) :=
  fun i j => low_sub (hM i j) (hN i j)

theorem mlow_mul {m n : ℕ} {M N : M3} (hM : mlow m M) (hN : mlow n N) : mlow (m + n) (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact low_sum _ _ (fun k _ => low_mul (hM i k) (hN k j))

theorem mlow_zsmul {n : ℕ} (z : ℤ) {M : M3} (hM : mlow n M) : mlow n (z • M) :=
  fun i j => by simpa using low_zsmul z (hM i j)

theorem mlow_nsmul {n : ℕ} (z : ℕ) {M : M3} (hM : mlow n M) : mlow n (z • M) := by
  have := mlow_zsmul (z : ℤ) hM
  simpa using this

/-- `W = 1 + U` modulo `m^(l+1)`, with `U` in `m^l`. -/
def Lead (l : ℕ) (W U : M3) : Prop := mlow l U ∧ mlow (l + 1) (W - 1 - U)

theorem Lead.sub_one {l : ℕ} {W U : M3} (h : Lead l W U) : mlow l (W - 1) := by
  have := mlow_add (mlow_mono (Nat.le_succ l) h.2) h.1
  simpa using this

theorem lead_one (l : ℕ) : Lead l 1 0 := ⟨mlow_zero l, by simpa using mlow_zero (l + 1)⟩

theorem lead_mul {l : ℕ} (hl : 1 ≤ l) {W₁ W₂ U₁ U₂ : M3} (h₁ : Lead l W₁ U₁)
    (h₂ : Lead l W₂ U₂) : Lead l (W₁ * W₂) (U₁ + U₂) := by
  refine ⟨mlow_add h₁.1 h₂.1, ?_⟩
  have e : W₁ * W₂ - 1 - (U₁ + U₂) = (W₁ - 1 - U₁) + (W₂ - 1 - U₂) + (W₁ - 1) * (W₂ - 1) := by
    noncomm_ring
  rw [e]
  refine mlow_add (mlow_add h₁.2 h₂.2) (mlow_mono (by omega) (mlow_mul h₁.sub_one h₂.sub_one))

theorem lead_inv {l : ℕ} (hl : 1 ≤ l) {W V U : M3} (hWV : W * V = 1) (h : Lead l W U) :
    Lead l V (-U) := by
  refine ⟨mlow_neg h.1, ?_⟩
  have hV : V - 1 = -((W - 1) * V) := by
    have : V = W * V - (W - 1) * V := by noncomm_ring
    rw [hWV] at this
    calc V - 1 = (1 - (W - 1) * V) - 1 := by rw [← this]
      _ = -((W - 1) * V) := by noncomm_ring
  have hV1 : mlow l (V - 1) := by
    rw [hV]
    have := mlow_mul h.sub_one (mlow_zero_left V)
    simpa using mlow_neg this
  have e : V - 1 - -U = -((W - 1) * (V - 1)) - (W - 1 - U) := by
    have h2 : -((W - 1) * (V - 1)) - (W - 1) = V - W * V := by noncomm_ring
    rw [hWV] at h2
    calc V - 1 - -U = (-((W - 1) * (V - 1)) - (W - 1)) + U := by rw [h2]; noncomm_ring
      _ = -((W - 1) * (V - 1)) - (W - 1 - U) := by noncomm_ring
  rw [e]
  exact mlow_sub (mlow_neg (mlow_mono (by omega) (mlow_mul h.sub_one hV1))) h.2

theorem lead_pow {l : ℕ} (hl : 1 ≤ l) {W U : M3} (h : Lead l W U) (n : ℕ) :
    Lead l (W ^ n) (n • U) := by
  induction n with
  | zero => simpa using lead_one l
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact lead_mul hl ih h

/-- Leading term of a group commutator. -/
theorem lead_comm {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {W₁ W₂ V₁ V₂ U V : M3}
    (h₁ : Lead i W₁ U) (h₂ : Lead j W₂ V) (e₁ : W₁ * V₁ = 1) (e₂ : W₂ * V₂ = 1) :
    Lead (i + j) (W₁ * W₂ * V₁ * V₂) (U * V - V * U) := by
  have hV₁ := (lead_inv hi e₁ h₁).sub_one
  have hV₂ := (lead_inv hj e₂ h₂).sub_one
  refine ⟨mlow_sub (mlow_mul h₁.1 h₂.1) (by rw [add_comm]; exact mlow_mul h₂.1 h₁.1), ?_⟩
  set a := W₁ - 1
  set b := W₂ - 1
  set E₁ := W₁ - 1 - U
  set E₂ := W₂ - 1 - V
  have ha : mlow i a := h₁.sub_one
  have hb : mlow j b := h₂.sub_one
  have hkey : W₂ * W₁ * V₁ * V₂ = 1 := by
    rw [mul_assoc W₂, e₁, mul_one, e₂]
  have e : W₁ * W₂ * V₁ * V₂ - 1 - (U * V - V * U) =
      (a * b - b * a) * (V₁ * V₂ - 1) + (U * E₂ + E₁ * V + E₁ * E₂)
        - (V * E₁ + E₂ * U + E₂ * E₁) := by
    have h1 : W₁ * W₂ * V₁ * V₂ - 1 = (W₁ * W₂ - W₂ * W₁) * (V₁ * V₂) := by
      calc W₁ * W₂ * V₁ * V₂ - 1 = W₁ * W₂ * V₁ * V₂ - W₂ * W₁ * V₁ * V₂ := by rw [hkey]
        _ = (W₁ * W₂ - W₂ * W₁) * (V₁ * V₂) := by noncomm_ring
    rw [h1]
    simp only [a, b, E₁, E₂]
    noncomm_ring
  rw [e]
  have hV12 : mlow 1 (V₁ * V₂ - 1) := by
    have : V₁ * V₂ - 1 = (V₁ - 1) * (V₂ - 1) + (V₁ - 1) + (V₂ - 1) := by noncomm_ring
    rw [this]
    exact mlow_add (mlow_add (mlow_mono (by omega) (mlow_mul hV₁ hV₂)) (mlow_mono hi hV₁))
      (mlow_mono hj hV₂)
  have t1 : mlow (i + j + 1) ((a * b - b * a) * (V₁ * V₂ - 1)) :=
    mlow_mul (mlow_sub (mlow_mul ha hb) (by rw [add_comm]; exact mlow_mul hb ha)) hV12
  have hE₁ : mlow (i + 1) E₁ := h₁.2
  have hE₂ : mlow (j + 1) E₂ := h₂.2
  have t2 : mlow (i + j + 1) (U * E₂ + E₁ * V + E₁ * E₂) := by
    refine mlow_add (mlow_add ?_ ?_) ?_
    · have := mlow_mul h₁.1 hE₂; rwa [← add_assoc] at this
    · have := mlow_mul hE₁ h₂.1; exact mlow_mono (by omega) this
    · have := mlow_mul hE₁ hE₂; exact mlow_mono (by omega) this
  have t3 : mlow (i + j + 1) (V * E₁ + E₂ * U + E₂ * E₁) := by
    refine mlow_add (mlow_add ?_ ?_) ?_
    · have := mlow_mul h₂.1 hE₁; exact mlow_mono (by omega) this
    · have := mlow_mul hE₂ h₁.1; exact mlow_mono (by omega) this
    · have := mlow_mul hE₂ hE₁; exact mlow_mono (by omega) this
  exact mlow_sub (mlow_add t1 t2) t3

end SurfaceCore
