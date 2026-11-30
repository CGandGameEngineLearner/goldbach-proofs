import New.BrumerStark.HilbertExpansionUnique

/-!
# Constant terms at all cusps and the operator `U_p`

A cusp of a form `Φ(L, e)` of level `n` is a chart lattice `𝔞 z ⊕ 𝔟` with a marked vector
`e = a₀ z + b₀` (`a₀ ∈ 𝔞`, `b₀ ∈ 𝔟`) of exact order `n` in `L / n L` (`IsPrimitiveCusp`: `e ∉ q L`
for the primes `q ∣ n`); the cusps `∞` are those with `a₀ = 0`. The constant term at
the cusp is the constant coefficient of the expansion of `z ↦ Φ(𝔞 z ⊕ 𝔟, a₀ z + b₀)`
(`HasConstant`). The cusp lies above `∞` at a prime `p` (the set `C_∞(p, n)` of Dasgupta–Kakde,
*On constant terms of Eisenstein series*, §5 and Brumer–Stark §7.2.5) when `a₀ ∈ p 𝔞`.

* `HasConstant` and its calculus (sums, scalar multiples, translates, uniqueness).
* `heckeU_cuspConstant`: if the constant terms of `Φ` vanish at the cusps above `∞` at `p`, then
  the constant term of `U_p Φ` at a cusp `(𝔞, 𝔟; a₀, b₀)` not above `∞` at `p` is `ν` times the
  constant term of `Φ` at the cusp `(𝔞, p⁻¹ 𝔟; a₀, b₀)`. This is the step
  "`f|U_p (A) = N p^(k-1) f(A')`" of Proof 2 of Theorem 5.1 of *On constant terms of Eisenstein
  series*: of the superlattices of `𝔞 z ⊕ 𝔟`, the translated ones `p⁻¹ 𝔞 (z + s) ⊕ 𝔟` are cusps
  above `∞` at `p` (one of them is omitted by `U_p`), and `𝔞 z ⊕ p⁻¹ 𝔟` is the unique one that is
  not.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ) [Fintype ι]

/-- `f` has an expansion with frequencies in a fractional ideal and constant coefficient `C`. -/
def HasConstant (f : (ι → ℂ) → ℂ) (C : ℂ) : Prop :=
  ∃ (a : K → ℂ) (𝔠 : FractionalIdeal O⁰ K), 𝔠 ≠ 0 ∧ HasExpansion emb f a ∧
    (∀ ξ, a ξ ≠ 0 → ξ ∈ 𝔠) ∧ a 0 = C

omit [IsDedekindDomain O] [IsFractionRing O K] [Fintype ι] in
theorem sup_ne_zero_left {𝔠 𝔠' : FractionalIdeal O⁰ K} (h : 𝔠 ≠ 0) : 𝔠 ⊔ 𝔠' ≠ 0 := by
  intro h0
  refine h (FractionalIdeal.eq_zero_iff.2 fun x hx ↦ ?_)
  have h1 : x ∈ 𝔠 ⊔ 𝔠' := (le_sup_left : 𝔠 ≤ 𝔠 ⊔ 𝔠') hx
  rw [h0] at h1
  exact (FractionalIdeal.mem_zero_iff O⁰).1 h1

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem trChar_zero (β : K) : trChar emb 0 β = 1 := by
  simp [trChar, embTrace]

namespace HasConstant

variable {emb}

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem zero : HasConstant (O := O) emb (fun _ ↦ 0) 0 :=
  ⟨fun _ ↦ 0, 1, one_ne_zero, fun z _ ↦ by
    simp only [zero_mul]
    exact hasSum_zero,
    fun ξ h ↦ absurd rfl h, rfl⟩

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem add {f g : (ι → ℂ) → ℂ} {C C' : ℂ} (hf : HasConstant (O := O) emb f C)
    (hg : HasConstant (O := O) emb g C') : HasConstant (O := O) emb (fun z ↦ f z + g z) (C + C') := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  obtain ⟨b, 𝔠', -, hb, hsb, hb0⟩ := hg
  refine ⟨fun ξ ↦ a ξ + b ξ, 𝔠 ⊔ 𝔠', sup_ne_zero_left h𝔠, ha.add hb, fun ξ hξ ↦ ?_, by
    show a 0 + b 0 = C + C'
    rw [ha0, hb0]⟩
  by_cases h1 : a ξ = 0
  · have h2 : b ξ ≠ 0 := fun h3 ↦ hξ (by
      show a ξ + b ξ = 0
      rw [h1, h3, add_zero])
    exact (le_sup_right : 𝔠' ≤ 𝔠 ⊔ 𝔠') (hsb ξ h2)
  · exact (le_sup_left : 𝔠 ≤ 𝔠 ⊔ 𝔠') (hsa ξ h1)

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem const_mul {f : (ι → ℂ) → ℂ} {C : ℂ} (hf : HasConstant (O := O) emb f C) (c : ℂ) :
    HasConstant (O := O) emb (fun z ↦ c * f z) (c * C) := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  refine ⟨fun ξ ↦ c * a ξ, 𝔠, h𝔠, ha.const_mul c, fun ξ hξ ↦ hsa ξ fun h ↦ hξ ?_, ?_⟩
  · show c * a ξ = 0
    rw [h, mul_zero]
  · show c * a 0 = c * C
    rw [ha0]

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem translate {f : (ι → ℂ) → ℂ} {C : ℂ} (hf : HasConstant (O := O) emb f C) (s : K) :
    HasConstant (O := O) emb (fun z ↦ f (z + realPoint emb s)) C := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  refine ⟨fun ξ ↦ a ξ * trChar emb ξ s, 𝔠, h𝔠, ha.translate s, fun ξ hξ ↦ hsa ξ fun h ↦ hξ ?_, ?_⟩
  · show a ξ * trChar emb ξ s = 0
    rw [h, zero_mul]
  · show a 0 * trChar emb 0 s = C
    rw [ha0, trChar_zero, mul_one]

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- Only the values on the tube matter. -/
theorem congr_tube {f g : (ι → ℂ) → ℂ} {C : ℂ} (hf : HasConstant (O := O) emb f C)
    (h : ∀ z ∈ hilbertTube ι, g z = f z) : HasConstant (O := O) emb g C := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  exact ⟨a, 𝔠, h𝔠, fun z hz ↦ by rw [h z hz]; exact ha z hz, hsa, ha0⟩

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- Constant terms add under a finite sum of Hilbert expansions. -/
theorem sum {κ : Type*} (S : Finset κ) {f : κ → (ι → ℂ) → ℂ} {a : κ → ℂ}
    (hf : ∀ s ∈ S, HasConstant (O := O) emb (f s) (a s)) :
    HasConstant (O := O) emb (fun z ↦ ∑ s ∈ S, f s z) (∑ s ∈ S, a s) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (O := O) (emb := emb))
  | insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    exact (hf s (Finset.mem_insert_self _ _)).add (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- A finite sum of functions with constant term `0` has constant term `0`. -/
theorem sum_zero {κ : Type*} (S : Finset κ) {f : κ → (ι → ℂ) → ℂ}
    (hf : ∀ s ∈ S, HasConstant (O := O) emb (f s) 0) :
    HasConstant (O := O) emb (fun z ↦ ∑ s ∈ S, f s z) 0 := by
  simpa only [Finset.sum_const_zero] using sum S hf

/-- The constant term is determined by the function. -/
theorem unique (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥)
    {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {f : (ι → ℂ) → ℂ} {C C' : ℂ} (hf : HasConstant (O := O) emb f C)
    (hf' : HasConstant (O := O) emb f C') : C = C' := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  obtain ⟨b, 𝔠', -, hb, hsb, hb0⟩ := hf'
  have h𝔞 : D⁻¹ * (𝔠 ⊔ 𝔠') ≠ 0 := mul_ne_zero (inv_ne_zero hD) (sup_ne_zero_left h𝔠)
  have e : D * (D⁻¹ * (𝔠 ⊔ 𝔠')) = 𝔠 ⊔ 𝔠' := mul_inv_cancel_left₀ hD _
  have h1 := HasExpansion.unique emb q hq hD hdual h𝔞 ha hb
    (fun ξ hξ ↦ by rw [e]; exact (le_sup_left : 𝔠 ≤ 𝔠 ⊔ 𝔠') (hsa ξ hξ))
    (fun ξ hξ ↦ by rw [e]; exact (le_sup_right : 𝔠' ≤ 𝔠 ⊔ 𝔠') (hsb ξ hξ)) 0
  rw [← ha0, ← hb0, h1]

end HasConstant

omit [IsDedekindDomain O] [IsFractionRing O K] [Fintype ι] in
/-- For `z` in the tube, `a z + b` lies in `𝔞 z ⊕ 𝔟` exactly when `a ∈ 𝔞` and `b ∈ 𝔟`. -/
theorem chartVec_mem_chartLattice [Nonempty ι] {𝔞 𝔟 : FractionalIdeal O⁰ K} {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) {a b : K} :
    chartVec emb z a b ∈ chartLattice emb 𝔞 𝔟 z ↔ a ∈ 𝔞 ∧ b ∈ 𝔟 := by
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨h1, h2⟩ := chartVec_injective emb hz h
    rw [h1, h2]
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- The marked vector `a₀ z + b₀` of the cusp `(𝔞, 𝔟; a₀, b₀)` has exact order `n` in
`L / n L`, `L = 𝔞 z ⊕ 𝔟`: it lies in `q L` for no prime `q` dividing `n`. These are the cusps of
level `Γ₁(n)`. -/
def IsPrimitiveCusp (n : Ideal O) (𝔞 𝔟 : FractionalIdeal O⁰ K) (a₀ b₀ : K) : Prop :=
  ∀ q : Ideal O, q.IsMaximal → n ≤ q →
    ¬(a₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔞 ∧ b₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔟)

omit [IsDedekindDomain O] in
theorem sup_eq_top_of_ne {p q : Ideal O} [hp : p.IsMaximal] (hq : q.IsMaximal) (hne : q ≠ p) :
    q ⊔ p = ⊤ := by
  by_contra hcon
  have h1 : q ⊔ p = q := (hq.eq_of_le hcon le_sup_left).symm
  have h2 : p ≤ q := h1 ▸ (le_sup_right : p ≤ q ⊔ p)
  exact hne (hp.eq_of_le hq.ne_top h2).symm

/-- For `q` prime to `p`, an element of `𝔠` that lies in `q p⁻¹ 𝔠` lies in `q 𝔠`. -/
theorem mem_mul_of_mem_mul_inv_mul {p q : Ideal O} (hpq : q ⊔ p = ⊤) (hp : p ≠ ⊥)
    {𝔠 : FractionalIdeal O⁰ K} {x : K} (hx : x ∈ 𝔠)
    (hx' : x ∈ (q : FractionalIdeal O⁰ K) * ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔠)) :
    x ∈ (q : FractionalIdeal O⁰ K) * 𝔠 := by
  have h1 : (1 : O) ∈ q ⊔ p := by rw [hpq]; trivial
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h1
  have e1 : algebraMap O K y * x ∈ (q : FractionalIdeal O⁰ K) * 𝔠 :=
    mul_mem_mul (mem_coeIdeal_of_mem O⁰ hy) hx
  have e2 : algebraMap O K w * x ∈ (q : FractionalIdeal O⁰ K) * 𝔠 := by
    have h2 := mul_mem_mul (mem_coeIdeal_of_mem O⁰ hw) hx'
    rwa [mul_left_comm (q : FractionalIdeal O⁰ K),
      mul_inv_cancel_left₀ (coeIdeal_ne_zero.2 hp)] at h2
  have e : algebraMap O K y * x + algebraMap O K w * x = x := by
    rw [← add_mul, ← map_add, hyw, map_one, one_mul]
  rw [← e]
  exact fractionalIdeal_add_mem e1 e2

/-- `s (q 𝔞) ⊆ q 𝔟` for `s` with `s 𝔞 ⊆ 𝔟`. -/
theorem mul_mem_of_mem_colon {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (q : Ideal O) {s a : K}
    (hs : s ∈ colonSubgroup 𝔞 𝔟) (ha : a ∈ (q : FractionalIdeal O⁰ K) * 𝔞) :
    s * a ∈ (q : FractionalIdeal O⁰ K) * 𝔟 := by
  have h1 := mul_mem_mul ((mem_inv_mul_iff h𝔞).2 hs) ha
  have e : 𝔞⁻¹ * 𝔟 * ((q : FractionalIdeal O⁰ K) * 𝔞) = (q : FractionalIdeal O⁰ K) * 𝔟 := by
    rw [mul_comm (q : FractionalIdeal O⁰ K) 𝔞, ← mul_assoc, mul_right_comm 𝔞⁻¹ 𝔟 𝔞,
      inv_mul_cancel₀ h𝔞, one_mul, mul_comm]
  rwa [e] at h1

omit [IsDedekindDomain O] in
theorem mul_mem_spanSingleton_mul_iff {β : K} (hβ : β ≠ 0) {𝔠 : FractionalIdeal O⁰ K} {x : K} :
    β * x ∈ spanSingleton O⁰ β * 𝔠 ↔ x ∈ 𝔠 := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := (mem_singleton_mul (S := O⁰)).1 h
    rwa [mul_left_cancel₀ hβ e]
  · intro h
    exact (mem_singleton_mul (S := O⁰)).2 ⟨x, h, rfl⟩

namespace IsPrimitiveCusp

variable {n : Ideal O} {𝔞 𝔟 : FractionalIdeal O⁰ K} {a₀ b₀ : K}

/-- `(𝔞, p⁻¹ 𝔟; a₀, b₀)` is primitive when `(𝔞, 𝔟; a₀, b₀)` is and `a₀ ∉ p 𝔞`. -/
theorem inv_right {p : Ideal O} [p.IsMaximal] (hp : p ≠ ⊥) (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀)
    (hb₀ : b₀ ∈ 𝔟) (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) :
    IsPrimitiveCusp n 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀ := by
  rintro q hq hnq ⟨h1, h2⟩
  by_cases hqp : q = p
  · exact ha₀p (hqp ▸ h1)
  · exact h q hq hnq ⟨h1, mem_mul_of_mem_mul_inv_mul (sup_eq_top_of_ne hq hqp) hp hb₀ h2⟩

/-- `(p⁻¹ 𝔞, 𝔟; a₀, b₀ - s a₀)` is primitive when `(𝔞, 𝔟; a₀, b₀)` is and
`b₀ - s a₀ ∉ p 𝔟`. -/
theorem inv_left {p : Ideal O} [p.IsMaximal] (hp : p ≠ ⊥) (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀)
    (h𝔞 : 𝔞 ≠ 0) (ha₀ : a₀ ∈ 𝔞) {s : K} (hs : s ∈ colonSubgroup 𝔞 𝔟)
    (hc : b₀ - s * a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔟) :
    IsPrimitiveCusp n ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔞) 𝔟 a₀ (b₀ - s * a₀) := by
  rintro q hq hnq ⟨h1, h2⟩
  by_cases hqp : q = p
  · exact hc (hqp ▸ h2)
  · have h3 := mem_mul_of_mem_mul_inv_mul (sup_eq_top_of_ne hq hqp) hp ha₀ h1
    refine h q hq hnq ⟨h3, ?_⟩
    have h4 := fractionalIdeal_add_mem h2 (mul_mem_of_mem_colon h𝔞 q hs h3)
    rwa [sub_add_cancel] at h4

omit [IsDedekindDomain O] in
theorem smul (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {β : K} (hβ : β ≠ 0) :
    IsPrimitiveCusp n (spanSingleton O⁰ β * 𝔞) (spanSingleton O⁰ β * 𝔟) (β * a₀) (β * b₀) := by
  rintro q hq hnq ⟨h1, h2⟩
  rw [mul_left_comm, mul_mem_spanSingleton_mul_iff hβ] at h1 h2
  exact h q hq hnq ⟨h1, h2⟩

omit [IsDedekindDomain O] in
theorem dilate (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {α : K} (hα : α ≠ 0) :
    IsPrimitiveCusp n (spanSingleton O⁰ α * 𝔞) 𝔟 (α * a₀) b₀ := by
  rintro q hq hnq ⟨h1, h2⟩
  rw [mul_left_comm, mul_mem_spanSingleton_mul_iff hα] at h1
  exact h q hq hnq ⟨h1, h2⟩

theorem translate (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) (h𝔞 : 𝔞 ≠ 0) {s m : K}
    (hs : s ∈ colonSubgroup 𝔞 𝔟) (hm : m ∈ (n : FractionalIdeal O⁰ K) * 𝔟) :
    IsPrimitiveCusp n 𝔞 𝔟 a₀ (b₀ + s * a₀ + m) := by
  rintro q hq hnq ⟨h1, h2⟩
  refine h q hq hnq ⟨h1, ?_⟩
  have hm' : m ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
    mul_le_mul_left ((coeIdeal_le_coeIdeal K).2 hnq) 𝔟 hm
  have h3 := fractionalIdeal_sub_mem (fractionalIdeal_sub_mem h2 hm')
    (mul_mem_of_mem_colon h𝔞 q hs h1)
  have e : b₀ + s * a₀ + m - m - s * a₀ = b₀ := by ring
  rwa [e] at h3

end IsPrimitiveCusp

/-- The cusp `(𝔞, 𝔟; a₀, b₀)` lies above `∞` at every prime of `T`: `a₀ ∈ q 𝔞` for `q ∈ T`. -/
def IsAbove (T : Finset (Ideal O)) (𝔞 : FractionalIdeal O⁰ K) (a₀ : K) : Prop :=
  ∀ q ∈ T, a₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔞

theorem IsAbove.inv_mul {T : Finset (Ideal O)} {𝔞 : FractionalIdeal O⁰ K} {a₀ : K} {p : Ideal O}
    (hp : p ≠ ⊥) (h : IsAbove T 𝔞 a₀) : IsAbove T ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔞) a₀ := by
  intro q hq
  have hle : 𝔞 ≤ (p : FractionalIdeal O⁰ K)⁻¹ * 𝔞 := by
    have h1 := coeIdeal_mul_le_self p ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
    rwa [mul_inv_cancel_left₀ (coeIdeal_ne_zero.2 hp)] at h1
  exact mul_le_mul_right hle (q : FractionalIdeal O⁰ K) (h q hq)

omit [IsDedekindDomain O] in
theorem IsAbove.smul {T : Finset (Ideal O)} {𝔞 : FractionalIdeal O⁰ K} {a₀ : K}
    (h : IsAbove T 𝔞 a₀) {β : K} (hβ : β ≠ 0) : IsAbove T (spanSingleton O⁰ β * 𝔞) (β * a₀) := by
  intro q hq
  rw [mul_left_comm, mul_mem_spanSingleton_mul_iff hβ]
  exact h q hq

/-- A cusp of level `n` above `∞` at the primes of `T`. For `T = ∅` these are all the cusps of
level `n`. -/
structure IsLevelCusp (n : Ideal O) (T : Finset (Ideal O)) (𝔞 𝔟 : FractionalIdeal O⁰ K)
    (a₀ b₀ : K) : Prop where
  prim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀
  above : IsAbove T 𝔞 a₀

namespace IsLevelCusp

variable {n : Ideal O} {T : Finset (Ideal O)} {𝔞 𝔟 : FractionalIdeal O⁰ K} {a₀ b₀ : K}

theorem inv_right {p : Ideal O} [p.IsMaximal] (hp : p ≠ ⊥) (h : IsLevelCusp n T 𝔞 𝔟 a₀ b₀)
    (hb₀ : b₀ ∈ 𝔟) (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) :
    IsLevelCusp n T 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀ :=
  ⟨h.prim.inv_right hp hb₀ ha₀p, h.above⟩

theorem inv_left {p : Ideal O} [p.IsMaximal] (hp : p ≠ ⊥) (h : IsLevelCusp n T 𝔞 𝔟 a₀ b₀)
    (h𝔞 : 𝔞 ≠ 0) (ha₀ : a₀ ∈ 𝔞) {s : K} (hs : s ∈ colonSubgroup 𝔞 𝔟)
    (hc : b₀ - s * a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔟) :
    IsLevelCusp n T ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔞) 𝔟 a₀ (b₀ - s * a₀) :=
  ⟨h.prim.inv_left hp h𝔞 ha₀ hs hc, h.above.inv_mul hp⟩

omit [IsDedekindDomain O] in
theorem smul (h : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) {β : K} (hβ : β ≠ 0) :
    IsLevelCusp n T (spanSingleton O⁰ β * 𝔞) (spanSingleton O⁰ β * 𝔟) (β * a₀) (β * b₀) :=
  ⟨h.prim.smul hβ, h.above.smul hβ⟩

omit [IsDedekindDomain O] in
theorem dilate (h : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) {α : K} (hα : α ≠ 0) :
    IsLevelCusp n T (spanSingleton O⁰ α * 𝔞) 𝔟 (α * a₀) b₀ :=
  ⟨h.prim.dilate hα, h.above.smul hα⟩

theorem translate (h : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) (h𝔞 : 𝔞 ≠ 0) {s m : K}
    (hs : s ∈ colonSubgroup 𝔞 𝔟) (hm : m ∈ (n : FractionalIdeal O⁰ K) * 𝔟) :
    IsLevelCusp n T 𝔞 𝔟 a₀ (b₀ + s * a₀ + m) :=
  ⟨h.prim.translate h𝔞 hs hm, h.above⟩

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- Every cusp of level `n` is above `∞` at the primes of the empty set. -/
theorem of_prim (h : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) : IsLevelCusp n ∅ 𝔞 𝔟 a₀ b₀ :=
  ⟨h, fun q hq ↦ absurd hq (Finset.notMem_empty q)⟩

end IsLevelCusp

/-- The constant terms of `Φ` at the cusps of level `n`: `κ 𝔞 𝔟 a₀ b₀` is the constant term of
`z ↦ Φ(𝔞 z ⊕ 𝔟, a₀ z + b₀)`, for the cusps `(𝔞, 𝔟; a₀, b₀)` of level `n` above `∞` at the primes
of `T` (`T = ∅`: all the cusps of level `n`). -/
structure HasCuspConstants (n : Ideal O) (T : Finset (Ideal O))
    (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ)
    (κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ) : Prop where
  const : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
    IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
    HasConstant (O := O) emb (fun z ↦ Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
      (κ 𝔞 𝔟 a₀ b₀)

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- Constant terms at all the cusps of level `n` are constant terms at those above `∞` at `T`. -/
theorem HasCuspConstants.of_empty {n : Ideal O} {T : Finset (Ideal O)}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    (h : HasCuspConstants emb n ∅ Φ κ) : HasCuspConstants emb n T Φ κ :=
  ⟨fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc ↦
    h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ (IsLevelCusp.of_prim hc.prim)⟩

variable [Nonempty ι]

/-- If the constant terms of `Φ` vanish at the cusps above `∞` at `p`, the constant term of
`U_p Φ` at a cusp `(𝔞, 𝔟; a₀, b₀)` not above `∞` at `p` is `ν` times the constant term of `Φ` at
`(𝔞, p⁻¹ 𝔟; a₀, b₀)`. -/
theorem heckeU_cuspConstant (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥)
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    {n : Ideal O} {T : Finset (Ideal O)} (h : HasCuspConstants emb n T Φ κ)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (ν : ℂ) {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    HasConstant (O := O) emb
      (fun z ↦ heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
      (ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀) := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  have h𝔭 : 𝔭 ≠ 0 := coeIdeal_ne_zero.2 hp
  have h𝔭i : 𝔭⁻¹ ≠ 0 := inv_ne_zero h𝔭
  obtain ⟨S, hS, -⟩ := exists_cosetReps p h𝔞 h𝔟
  -- `𝔠 ≤ 𝔭⁻¹ 𝔠`
  have hle : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≤ 𝔭⁻¹ * 𝔠 := fun 𝔠 ↦ by
    have h1 := coeIdeal_mul_le_self p (𝔭⁻¹ * 𝔠)
    rwa [mul_inv_cancel_left₀ h𝔭] at h1
  -- the value of `U_p Φ` at the cusp
  have hval : ∀ z ∈ hilbertTube ι,
      heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
        ν * (Φ (chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z) (chartVec emb z a₀ b₀) +
          ∑ s ∈ S, if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
            else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
              (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀))) := by
    intro z hz
    show ν * ∑ᶠ L'' ∈ supLattices emb p (chartLattice emb 𝔞 𝔟 z),
        (if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)) = _
    rw [finsum_supLattices_chartLattice emb p hp h𝔞 h𝔟 hz hS
      fun L'' ↦ if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)]
    have e1 : chartVec emb z a₀ b₀ ∉ p • chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z := by
      rw [smul_chartLattice]
      intro h1
      exact ha₀p ((chartVec_mem_chartLattice emb hz).1 h1).1
    have e2 : ∀ s ∈ S,
        (if chartVec emb z a₀ b₀ ∈ p • chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s) then 0
          else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s)) (chartVec emb z a₀ b₀)) =
        if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
          else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
            (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀)) := by
      intro s _
      have ev : chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀) = chartVec emb z a₀ b₀ := by
        rw [chartVec_translate, sub_add_cancel]
      have hiff : chartVec emb z a₀ b₀ ∈
          p • chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s) ↔ b₀ - s * a₀ ∈ 𝔭 * 𝔟 := by
        rw [smul_chartLattice, mul_inv_cancel_left₀ h𝔭, ← ev,
          chartVec_mem_chartLattice emb (realPoint_add_mem_tube emb hz s)]
        exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨ha₀, h1⟩⟩
      rw [ev]
      by_cases hc : b₀ - s * a₀ ∈ 𝔭 * 𝔟
      · simp only [hiff.2 hc, hc, ↓reduceIte]
      · have hc' : chartVec emb z a₀ b₀ ∉
            p • chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s) := fun h1 ↦ hc (hiff.1 h1)
        simp only [hc', hc, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false e1), Finset.sum_congr rfl e2]
  -- the constant terms of the two kinds of terms
  have hfirst := h.const 𝔞 (𝔭⁻¹ * 𝔟) h𝔞 (mul_ne_zero h𝔭i h𝔟) a₀ ha₀ b₀ (hle 𝔟 hb₀)
    (hprim.inv_right hp hb₀ ha₀p)
  have hterm : ∀ s ∈ S, HasConstant (O := O) emb
      (fun z ↦ if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
        else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
          (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀))) 0 := by
    intro s hs
    by_cases hc : b₀ - s * a₀ ∈ 𝔭 * 𝔟
    · simp only [hc, ↓reduceIte]
      exact HasConstant.zero
    · simp only [hc, ↓reduceIte]
      have hsb : s * a₀ ∈ 𝔟 := hS.1 s hs a₀ ha₀
      have hpr : IsLevelCusp n T (𝔭⁻¹ * 𝔞) 𝔟 a₀ (b₀ - s * a₀) :=
        hprim.inv_left hp h𝔞 ha₀ (hS.1 s hs) hc
      have h1 := h.const (𝔭⁻¹ * 𝔞) 𝔟 (mul_ne_zero h𝔭i h𝔞) h𝔟 a₀ (hle 𝔞 ha₀) (b₀ - s * a₀)
        (fractionalIdeal_sub_mem hb₀ hsb) hpr
      rw [hvan (𝔭⁻¹ * 𝔞) 𝔟 (mul_ne_zero h𝔭i h𝔞) h𝔟 a₀ (by rwa [mul_inv_cancel_left₀ h𝔭])
        (b₀ - s * a₀) (fractionalIdeal_sub_mem hb₀ hsb) hpr] at h1
      exact h1.translate s
  have htot := (hfirst.add (HasConstant.sum_zero S hterm)).const_mul ν
  rw [add_zero] at htot
  exact htot.congr_tube hval

end New.BrumerStark
