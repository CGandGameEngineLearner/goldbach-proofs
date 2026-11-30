import New.BrumerStark.HilbertFourierUniqueness
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fourier expansions on the Hilbert tube and the two operations behind the Hecke formula

For a field `F` with real embeddings `emb i : F →+* ℝ`, `i : ι`, the function `f` on the tube
`hilbertTube ι` has the expansion `a : F → ℂ` (`HasExpansion emb f a`) when
`f z = ∑_ξ a ξ * e(ξ z)` at every point of the tube, with `e(ξ z) = exp (2πi ∑ᵢ embᵢ(ξ) zᵢ)`
(`expTr emb ξ z`).

Shimura's computation of the Fourier coefficients of `T_q f` (1978, (2.20)–(2.23)) uses two
operations on expansions, proved here for any such family of embeddings:

* `HasExpansion.dilate`: `z ↦ f (η z)` has the expansion `ξ ↦ a (ξ / η)`, for `η` totally
  positive;
* `HasExpansion.sum_translate`: for additive subgroups `B ≤ B'` of `F`, representatives `S` of
  `B' / B` and `f` with frequencies integral on `B` (`f` is `B`-periodic), the sum
  `z ↦ ∑_{s ∈ S} f (z + s)` has the expansion `|S| a ξ` at the frequencies integral on `B'` and
  `0` at the others (`sum_expTr_repr`: orthogonality of the characters of `B' / B`).
-/

noncomputable section

open scoped Classical
open Complex Finset

namespace New.BrumerStark

variable {F ι : Type*} [Field F] [Fintype ι] (emb : ι → F →+* ℝ)

/-- The character `e(ξ z) = exp (2πi ∑ᵢ embᵢ(ξ) zᵢ)`. -/
def expTr (ξ : F) (z : ι → ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ∑ i, (emb i ξ : ℂ) * z i)

/-- The point of `ℂ^ι` with the real coordinates `embᵢ(β)`. -/
def realPoint (β : F) : ι → ℂ := fun i ↦ (emb i β : ℂ)

/-- The trace form of the family of embeddings: `∑ᵢ embᵢ(x)`. -/
def embTrace (x : F) : ℝ := ∑ i, emb i x

theorem expTr_zero (z : ι → ℂ) : expTr emb 0 z = 1 := by
  simp [expTr]

theorem expTr_add_point (ξ : F) (z w : ι → ℂ) :
    expTr emb ξ (z + w) = expTr emb ξ z * expTr emb ξ w := by
  rw [expTr, expTr, expTr, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, mul_add]

theorem expTr_realPoint (ξ β : F) :
    expTr emb ξ (realPoint emb β) = Complex.exp (2 * Real.pi * I * (embTrace emb (ξ * β) : ℂ)) := by
  rw [expTr, embTrace]
  congr 2
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [realPoint, map_mul, Complex.ofReal_mul]

theorem expTr_mul_point (ξ η : F) (z : ι → ℂ) :
    expTr emb ξ (realPoint emb η * z) = expTr emb (ξ * η) z := by
  rw [expTr, expTr]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.mul_apply, realPoint, map_mul, Complex.ofReal_mul, mul_assoc]

theorem embTrace_add (x y : F) : embTrace emb (x + y) = embTrace emb x + embTrace emb y := by
  simp [embTrace, Finset.sum_add_distrib]

theorem embTrace_sub (x y : F) : embTrace emb (x - y) = embTrace emb x - embTrace emb y := by
  simp [embTrace, Finset.sum_sub_distrib]

/-- The character `β ↦ exp (2πi tr(ξ β))` of the additive group of `F`. -/
def trChar (ξ β : F) : ℂ := Complex.exp (2 * Real.pi * I * (embTrace emb (ξ * β) : ℂ))

theorem trChar_add (ξ β γ : F) : trChar emb ξ (β + γ) = trChar emb ξ β * trChar emb ξ γ := by
  rw [trChar, trChar, trChar, ← Complex.exp_add, mul_add, embTrace_add, Complex.ofReal_add,
    mul_add]

theorem trChar_eq_one_of_int {ξ β : F} {n : ℤ} (h : embTrace emb (ξ * β) = n) :
    trChar emb ξ β = 1 := by
  rw [trChar, h]
  have e : (2 * Real.pi * I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * I) := by push_cast; ring
  rw [e]
  exact Complex.exp_int_mul_two_pi_mul_I n

omit [Fintype ι] in
theorem realPoint_add_mem_tube {z : ι → ℂ} (hz : z ∈ hilbertTube ι) (β : F) :
    z + realPoint emb β ∈ hilbertTube ι := by
  intro i
  have h := hz i
  simpa [realPoint] using h

omit [Fintype ι] in
theorem realPoint_mul_mem_tube {z : ι → ℂ} (hz : z ∈ hilbertTube ι) {η : F}
    (hη : ∀ i, 0 < emb i η) : realPoint emb η * z ∈ hilbertTube ι := by
  intro i
  have h := hz i
  have e : (realPoint emb η * z) i = (emb i η : ℂ) * z i := rfl
  rw [e, Complex.im_ofReal_mul]
  exact mul_pos (hη i) h

/-- `f z = ∑_ξ a ξ * e(ξ z)` at every point of the tube. -/
def HasExpansion (f : (ι → ℂ) → ℂ) (a : F → ℂ) : Prop :=
  ∀ z ∈ hilbertTube ι, HasSum (fun ξ : F ↦ a ξ * expTr emb ξ z) (f z)

variable {emb}

namespace HasExpansion

theorem add {f g : (ι → ℂ) → ℂ} {a b : F → ℂ} (hf : HasExpansion emb f a)
    (hg : HasExpansion emb g b) : HasExpansion emb (fun z ↦ f z + g z) (fun ξ ↦ a ξ + b ξ) := by
  intro z hz
  have h := (hf z hz).add (hg z hz)
  have e : (fun ξ : F ↦ (a ξ + b ξ) * expTr emb ξ z) =
      fun ξ ↦ a ξ * expTr emb ξ z + b ξ * expTr emb ξ z := funext fun ξ ↦ add_mul _ _ _
  rw [e]
  exact h

theorem const_mul {f : (ι → ℂ) → ℂ} {a : F → ℂ} (hf : HasExpansion emb f a) (c : ℂ) :
    HasExpansion emb (fun z ↦ c * f z) (fun ξ ↦ c * a ξ) := by
  intro z hz
  have h := (hf z hz).mul_left c
  have e : (fun ξ : F ↦ c * a ξ * expTr emb ξ z) = fun ξ ↦ c * (a ξ * expTr emb ξ z) :=
    funext fun ξ ↦ mul_assoc _ _ _
  rw [e]
  exact h

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℂ) → ℂ} {a : κ → F → ℂ}
    (hf : ∀ j ∈ s, HasExpansion emb (f j) (a j)) :
    HasExpansion emb (fun z ↦ ∑ j ∈ s, f j z) (fun ξ ↦ ∑ j ∈ s, a j ξ) := by
  intro z hz
  have h := hasSum_sum fun j hj ↦ hf j hj z hz
  have e : (fun ξ : F ↦ (∑ j ∈ s, a j ξ) * expTr emb ξ z) =
      fun ξ ↦ ∑ j ∈ s, a j ξ * expTr emb ξ z := funext fun ξ ↦ Finset.sum_mul _ _ _
  rw [e]
  exact h

/-- The same function with another, pointwise equal, coefficient system. -/
theorem congr_coeff {f : (ι → ℂ) → ℂ} {a b : F → ℂ} (hf : HasExpansion emb f a)
    (h : ∀ ξ, a ξ = b ξ) : HasExpansion emb f b := by
  have e : a = b := funext h
  rw [← e]
  exact hf

/-- The expansion of a translate by a point of `F`. -/
theorem translate {f : (ι → ℂ) → ℂ} {a : F → ℂ} (hf : HasExpansion emb f a) (β : F) :
    HasExpansion emb (fun z ↦ f (z + realPoint emb β)) (fun ξ ↦ a ξ * trChar emb ξ β) := by
  intro z hz
  have h := hf (z + realPoint emb β) (realPoint_add_mem_tube emb hz β)
  have e : (fun ξ : F ↦ a ξ * trChar emb ξ β * expTr emb ξ z) =
      fun ξ ↦ a ξ * expTr emb ξ (z + realPoint emb β) := by
    funext ξ
    rw [expTr_add_point, expTr_realPoint, trChar]
    ring
  rw [e]
  exact h

/-- The expansion of `z ↦ f (η z)` for `η` totally positive: the frequencies are divided by
`η`. -/
theorem dilate {f : (ι → ℂ) → ℂ} {a : F → ℂ} (hf : HasExpansion emb f a) {η : F}
    (hη : ∀ i, 0 < emb i η) [Nonempty ι] :
    HasExpansion emb (fun z ↦ f (realPoint emb η * z)) (fun ξ ↦ a (ξ / η)) := by
  have hη0 : η ≠ 0 := by
    rintro rfl
    have h := hη (Classical.arbitrary ι)
    rw [map_zero] at h
    exact lt_irrefl _ h
  intro z hz
  have h := hf (realPoint emb η * z) (realPoint_mul_mem_tube emb hz hη)
  refine (Equiv.hasSum_iff (Equiv.mulRight₀ η hη0)).1 ?_
  have e : (fun ξ : F ↦ a (ξ / η) * expTr emb ξ z) ∘ (Equiv.mulRight₀ η hη0) =
      fun ξ ↦ a ξ * expTr emb ξ (realPoint emb η * z) := by
    funext ξ
    show a (ξ * η / η) * expTr emb (ξ * η) z = _
    rw [mul_div_cancel_right₀ _ hη0, expTr_mul_point]
  rw [e]
  exact h

end HasExpansion

variable (emb)

/-- `S` is a set of representatives of the classes of `B'` modulo `B`. -/
def IsCosetReps (B B' : AddSubgroup F) (S : Finset F) : Prop :=
  (∀ s ∈ S, s ∈ B') ∧ ∀ b ∈ B', ∃! s, s ∈ S ∧ b - s ∈ B

/-- Orthogonality of the characters of `B' / B`: for a frequency `ξ` integral on `B`, the sum of
`exp (2πi tr(ξ s))` over representatives of `B' / B` is their number when `ξ` is integral on `B'`
and `0` otherwise. -/
theorem sum_trChar_repr {B B' : AddSubgroup F} {S : Finset F} (hS : IsCosetReps B B' S) {ξ : F}
    (hξ : ∀ b ∈ B, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    ∑ s ∈ S, trChar emb ξ s =
      if ∀ b ∈ B', ∃ n : ℤ, embTrace emb (ξ * b) = n then (S.card : ℂ) else 0 := by
  have hB : ∀ b ∈ B, trChar emb ξ b = 1 := fun b hb ↦ by
    obtain ⟨n, hn⟩ := hξ b hb
    exact trChar_eq_one_of_int emb hn
  split_ifs with h
  · rw [Finset.sum_congr rfl fun s hs ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨n, hn⟩ := h s (hS.1 s hs)
    exact trChar_eq_one_of_int emb hn
  · -- some `b₀ ∈ B'` has `trChar ξ b₀ ≠ 1`; translating the representatives by `b₀` permutes them
    have hex : ∃ b₀ ∈ B', trChar emb ξ b₀ ≠ 1 := by
      by_contra hcon
      refine h fun b hb ↦ ?_
      have h1 : trChar emb ξ b = 1 := by
        by_contra hne
        exact hcon ⟨b, hb, hne⟩
      rw [trChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, ?_⟩
      have h2 : (embTrace emb (ξ * b) : ℂ) = (n : ℂ) := by
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h3 : 2 * (Real.pi : ℂ) * I * (embTrace emb (ξ * b) : ℂ) = 2 * Real.pi * I * n := by
          rw [hn]; ring
        exact mul_left_cancel₀ hpi h3
      exact_mod_cast h2
    obtain ⟨b₀, hb₀, hne⟩ := hex
    -- the representative of `s + b₀`
    have hrep : ∀ s : S, ∃ t : S, (s : F) + b₀ - t ∈ B := fun s ↦ by
      obtain ⟨t, ⟨htS, ht⟩, -⟩ := hS.2 (s + b₀) (B'.add_mem (hS.1 s s.2) hb₀)
      exact ⟨⟨t, htS⟩, ht⟩
    choose φ hφ using hrep
    have hinj : Function.Injective φ := by
      intro s s' hss
      have h1 := hφ s
      have h2 := hφ s'
      rw [hss] at h1
      have h3 : (s : F) - s' ∈ B := by
        have := B.sub_mem h1 h2
        have e : (s : F) + b₀ - (φ s' : F) - ((s' : F) + b₀ - (φ s' : F)) = (s : F) - s' := by ring
        rwa [e] at this
      -- both `s` and `s'` represent `s`
      obtain ⟨t, -, hun⟩ := hS.2 s (hS.1 s s.2)
      have e1 : (s : F) = t := hun s ⟨s.2, by rw [sub_self]; exact B.zero_mem⟩
      have e2 : (s' : F) = t := hun s' ⟨s'.2, h3⟩
      exact Subtype.ext (e1.trans e2.symm)
    have hbij : Function.Bijective φ := Finite.injective_iff_bijective.1 hinj
    have hterm : ∀ s : S, trChar emb ξ (φ s) = trChar emb ξ s * trChar emb ξ b₀ := by
      intro s
      have h1 := hB _ (hφ s)
      have e : (s : F) + b₀ = ((s : F) + b₀ - (φ s : F)) + φ s := by ring
      rw [← trChar_add, e, trChar_add, h1, one_mul]
    have hsum : ∑ s ∈ S, trChar emb ξ s = (∑ s ∈ S, trChar emb ξ s) * trChar emb ξ b₀ := by
      calc ∑ s ∈ S, trChar emb ξ s = ∑ s : S, trChar emb ξ (s : F) :=
            (Finset.sum_coe_sort S fun s ↦ trChar emb ξ s).symm
        _ = ∑ s : S, trChar emb ξ (φ s : F) :=
            ((Equiv.ofBijective φ hbij).sum_comp fun s : S ↦ trChar emb ξ (s : F)).symm
        _ = ∑ s : S, trChar emb ξ (s : F) * trChar emb ξ b₀ :=
            Finset.sum_congr rfl fun s _ ↦ hterm s
        _ = (∑ s : S, trChar emb ξ (s : F)) * trChar emb ξ b₀ := (Finset.sum_mul _ _ _).symm
        _ = (∑ s ∈ S, trChar emb ξ s) * trChar emb ξ b₀ := by
            rw [Finset.sum_coe_sort S fun s ↦ trChar emb ξ s]
    have hzero : (∑ s ∈ S, trChar emb ξ s) * (1 - trChar emb ξ b₀) = 0 := by
      rw [mul_sub, mul_one, ← hsum, sub_self]
    rcases mul_eq_zero.1 hzero with h0 | h1
    · exact h0
    · exact absurd (sub_eq_zero.1 h1).symm hne

/-- Summing the translates of a `B`-periodic expansion over representatives of `B' / B` keeps the
frequencies integral on `B'`, multiplied by the index, and kills the others. -/
theorem HasExpansion.sum_translate {f : (ι → ℂ) → ℂ} {a : F → ℂ} (hf : HasExpansion emb f a)
    {B B' : AddSubgroup F} {S : Finset F} (hS : IsCosetReps B B' S)
    (ha : ∀ ξ, a ξ ≠ 0 → ∀ b ∈ B, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    HasExpansion emb (fun z ↦ ∑ s ∈ S, f (z + realPoint emb s))
      (fun ξ ↦ if ∀ b ∈ B', ∃ n : ℤ, embTrace emb (ξ * b) = n then (S.card : ℂ) * a ξ else 0) := by
  refine (HasExpansion.sum S fun s _ ↦ hf.translate s).congr_coeff fun ξ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases h0 : a ξ = 0
  · rw [h0, zero_mul, mul_zero, ite_self]
  · rw [sum_trChar_repr emb hS (ha ξ h0)]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]

end New.BrumerStark
