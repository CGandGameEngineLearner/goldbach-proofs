import New.BrumerStark.HilbertOrdinaryCuspNumberField
import New.BrumerStark.OrdinaryPartIntegral

/-!
# The ordinary projector on a finite-dimensional Hecke-stable space of forms

`E` is an algebraically closed field with a non-archimedean absolute value and an embedding
`ι : E → ℂ` (`ℂ_p` or `ℚ̄_p`), `M` a finite-dimensional `E`-vector space with a realization
`real : M → (functions of marked lattices)`, `ι`-semilinear at the cusps of level `n`, and commuting endomorphisms `u p`,
`p ∈ P` (primes dividing the level `n`), such that (`IsHeckeModule`):

* every `real v` has the laws (A0), (A1) of level `n` and weight `k > 1` and a constant term at
  every cusp of level `n`;
* `real (u p v) = U_p (real v)` on the standard charts `(𝔠 z ⊕ O, 1)`;
* the eigenvalues of the `u p` have absolute value `≤ 1`, and `‖N(p)‖ < 1`.

`ordinaryProjector` is the projector of `M` onto the sum of the simultaneous generalized
eigenspaces of the `u p` whose eigenvalues are all units, along the sum of the others
(`OrdinaryPart`): Hida's `e = lim U^(n!)`, defined algebraically.

* `ordinaryProjector_mem_boundary`: if the constant terms of `real v` vanish at the cusps above
  `∞` at all primes of `P` (`C_∞(P, n)`), then those of `real (e v)` vanish at **all** cusps of
  level `n`, and `e v` is again in the space of forms vanishing on `C_∞(P, n)`. This is
  Theorem 5.1 of Dasgupta–Kakde, *On constant terms of Eisenstein series* (the last assertion of
  Theorem 8.15 of the Brumer–Stark paper).
* `ordinaryProjector_mem_lattice`: `e` maps into itself every additive subgroup of `M` stable
  under the scalars of absolute value `≤ 1` and under the `u p` (`e` is a product of polynomials
  in the `u p` with integral coefficients, `OrdinaryPartIntegral`).
* `commute_ordinaryProjector`: `e` commutes with everything that commutes with the `u p`.

Auxiliary statements: the formula for `U_p` at a cusp (`heckeU_apply_cusp`), `U_p` only reads the
values at the cusps (`heckeU_congr_cusps`), and the realization intertwines `u p` and `U_p` at
every cusp and for every power of `u p - lam` (`IsHeckeModule.real_hecke_cusp`,
`IsHeckeModule.iterate_eq`).
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal NumberField NumberField.InfinitePlace

namespace New.BrumerStark

section General

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] {emb : ι → K →+* ℝ} [Fintype ι] [Nonempty ι]

omit [IsDedekindDomain O] [IsFractionRing O K] [Nonempty ι] in
theorem IsLevelFunction.sub {n : Ideal O} {k : ℤ}
    {Φ₁ Φ₂ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} (h₁ : IsLevelFunction emb n k Φ₁)
    (h₂ : IsLevelFunction emb n k Φ₂) :
    IsLevelFunction emb n k (fun L e ↦ Φ₁ L e - Φ₂ L e) :=
  ⟨fun L e e' hee ↦ by
    show Φ₁ L e - Φ₂ L e = Φ₁ L e' - Φ₂ L e'
    rw [h₁.congr L e e' hee, h₂.congr L e e' hee],
  fun α hα L e ↦ by
    show Φ₁ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) -
        Φ₂ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) =
      (∏ i, α i) ^ (-k) * (Φ₁ L e - Φ₂ L e)
    rw [h₁.homog α hα L e, h₂.homog α hα L e, mul_sub]⟩

omit [IsDedekindDomain O] [Fintype ι] [Nonempty ι] in
/-- The standard chart `(𝔠 z ⊕ O, 1)` is a cusp of every level. -/
theorem isPrimitiveCusp_standard (n : Ideal O) (𝔠 : FractionalIdeal O⁰ K) :
    IsPrimitiveCusp n 𝔠 1 0 1 := by
  rintro q hq - ⟨-, h1⟩
  rw [mul_one] at h1
  have h2 : (1 : FractionalIdeal O⁰ K) ≤ (q : FractionalIdeal O⁰ K) := by
    have e : spanSingleton O⁰ (1 : K) = 1 := map_one _
    rw [← e]
    exact (spanSingleton_le_iff_mem (S := O⁰)).2 h1
  have h3 : ((⊤ : Ideal O) : FractionalIdeal O⁰ K) ≤ (q : FractionalIdeal O⁰ K) := by
    rw [coeIdeal_top]
    exact h2
  exact hq.ne_top (top_le_iff.1 ((coeIdeal_le_coeIdeal K).1 h3))

omit [Fintype ι] in
/-- The value of `U_p Φ` at a cusp: the term of `𝔞 z ⊕ p⁻¹ 𝔟` (omitted when `a₀ ∈ p 𝔞`) and those
of the `p⁻¹ 𝔞 (z + s) ⊕ 𝔟` (omitted when `b₀ - s a₀ ∈ p 𝔟`). -/
theorem heckeU_apply_cusp (p : Ideal O) [p.IsMaximal] (hp : p ≠ ⊥) (ν : ℂ)
    (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) {𝔞 𝔟 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞) (hb₀ : b₀ ∈ 𝔟) {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((p : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S)
    {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
      ν * ((if a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞 then 0
          else Φ (chartLattice emb 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z)
            (chartVec emb z a₀ b₀)) +
        ∑ s ∈ S, if b₀ - s * a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔟 then 0
          else Φ (chartLattice emb ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
            (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀))) := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  have h𝔭 : 𝔭 ≠ 0 := coeIdeal_ne_zero.2 hp
  show ν * ∑ᶠ L'' ∈ supLattices emb p (chartLattice emb 𝔞 𝔟 z),
      (if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)) = _
  rw [finsum_supLattices_chartLattice emb p hp h𝔞 h𝔟 hz hS
    fun L'' ↦ if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)]
  have e1 : (if chartVec emb z a₀ b₀ ∈ p • chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z then 0
        else Φ (chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z) (chartVec emb z a₀ b₀)) =
      if a₀ ∈ 𝔭 * 𝔞 then 0 else Φ (chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z) (chartVec emb z a₀ b₀) := by
    have hiff : chartVec emb z a₀ b₀ ∈ p • chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z ↔ a₀ ∈ 𝔭 * 𝔞 := by
      rw [smul_chartLattice, mul_inv_cancel_left₀ h𝔭, chartVec_mem_chartLattice emb hz]
      exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, hb₀⟩⟩
    by_cases hc : a₀ ∈ 𝔭 * 𝔞
    · simp only [hiff.2 hc, hc, ↓reduceIte]
    · have hc' : chartVec emb z a₀ b₀ ∉ p • chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z :=
        fun h1 ↦ hc (hiff.1 h1)
      simp only [hc', hc, ↓reduceIte]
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
  rw [e1, Finset.sum_congr rfl e2]

omit [Fintype ι] in
/-- `U_p Φ` at the cusps of level `n` only reads `Φ` at the cusps of level `n`. -/
theorem heckeU_congr_cusps (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥) (ν : ℂ)
    {n : Ideal O} {Φ Φ' : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    (hΦ : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube ι,
        Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
          Φ' (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
      heckeU emb ν p Φ' (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  have h𝔭 : 𝔭 ≠ 0 := coeIdeal_ne_zero.2 hp
  have h𝔭i : 𝔭⁻¹ ≠ 0 := inv_ne_zero h𝔭
  have hle : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≤ 𝔭⁻¹ * 𝔠 := fun 𝔠 ↦ by
    have h1 := coeIdeal_mul_le_self p (𝔭⁻¹ * 𝔠)
    rwa [mul_inv_cancel_left₀ h𝔭] at h1
  obtain ⟨S, hS, -⟩ := exists_cosetReps p h𝔞 h𝔟
  rw [heckeU_apply_cusp p hp ν Φ h𝔞 h𝔟 ha₀ hb₀ hS hz,
    heckeU_apply_cusp p hp ν Φ' h𝔞 h𝔟 ha₀ hb₀ hS hz]
  have e1 : (if a₀ ∈ 𝔭 * 𝔞 then 0
        else Φ (chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z) (chartVec emb z a₀ b₀)) =
      if a₀ ∈ 𝔭 * 𝔞 then 0 else Φ' (chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z) (chartVec emb z a₀ b₀) := by
    by_cases hc : a₀ ∈ 𝔭 * 𝔞
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      exact hΦ 𝔞 (𝔭⁻¹ * 𝔟) h𝔞 (mul_ne_zero h𝔭i h𝔟) a₀ ha₀ b₀ (hle 𝔟 hb₀)
        (hprim.inv_right hp hb₀ hc) z hz
  have e2 : ∀ s ∈ S,
      (if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
        else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
          (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀))) =
      if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
        else Φ' (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
          (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀)) := by
    intro s hs
    by_cases hc : b₀ - s * a₀ ∈ 𝔭 * 𝔟
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      have hsb : s * a₀ ∈ 𝔟 := hS.1 s hs a₀ ha₀
      exact hΦ (𝔭⁻¹ * 𝔞) 𝔟 (mul_ne_zero h𝔭i h𝔞) h𝔟 a₀ (hle 𝔞 ha₀) (b₀ - s * a₀)
        (fractionalIdeal_sub_mem hb₀ hsb) (hprim.inv_left hp h𝔞 ha₀ (hS.1 s hs) hc) _
        (realPoint_add_mem_tube emb hz s)
  rw [e1, Finset.sum_congr rfl e2]

end General

section NumberField

variable (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]

omit [IsTotallyReal F] in
/-- A nonzero prime of the ring of integers. -/
theorem exists_isMaximal_ne_bot : ∃ q : Ideal (𝓞 F), q.IsMaximal ∧ q ≠ ⊥ := by
  obtain ⟨q, hq0, hq⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
  exact ⟨q, hq.isMaximal hq0, hq0⟩

variable {F}

/-- The constant term of a function on the tube, for a totally real field. -/
theorem HasConstant.unique_numberField {f : ({v : InfinitePlace F // v.IsReal} → ℂ) → ℂ}
    {C C' : ℂ} (h : HasConstant (O := 𝓞 F) (realEmb F) f C)
    (h' : HasConstant (O := 𝓞 F) (realEmb F) f C') : C = C' := by
  obtain ⟨q, hq, hq0⟩ := exists_isMaximal_ne_bot F
  have hfin : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq0
  exact HasConstant.unique q hq0 (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ) h h'

local notation "Fn" F =>
  Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ

variable {E : Type*} [NormedField E] (ι : E →+* ℂ) {M : Type*} [AddCommGroup M] [Module E M]

/-- A space `M` with commuting operators `u p`, `p ∈ P`, realized by functions of marked lattices
with the laws of level `n` and weight `k`, constant terms at all cusps of level `n`, and
`real (u p v) = U_p (real v)` on the standard charts. -/
structure IsHeckeModule (n : Ideal (𝓞 F)) (k : ℤ) (P : Finset (Ideal (𝓞 F)))
    (real : M → (Fn F)) (u : P → Module.End E M) : Prop where
  prime : ∀ p ∈ P, p.IsMaximal ∧ p ≠ ⊥ ∧ n ≤ p
  weight : 1 < k
  norm_lt : ∀ p ∈ P, ‖((Ideal.absNorm p : ℕ) : E)‖ < 1
  integral : ∀ (p : P) (μ : E), (u p).HasEigenvalue μ → ‖μ‖ ≤ 1
  level : ∀ v, IsLevelFunction (realEmb F) n k (real v)
  const : ∀ (v : M) (𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F), 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
    IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ → ∃ C : ℂ, HasConstant (O := 𝓞 F) (realEmb F)
      (fun z ↦ real v (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀)) C
  hecke : ∀ (p : P) (v : M) (𝔠 : FractionalIdeal (𝓞 F)⁰ F), 𝔠 ≠ 0 →
    ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
      real (u p v) (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F)) =
        heckeU (realEmb F) ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (p : Ideal (𝓞 F))
          (real v) (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F))
  comm : Pairwise fun p q ↦ Commute (u p) (u q)
  map_add : ∀ (v w : M) (𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F), 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
    IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
      real (v + w) (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) =
        real v (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) +
          real w (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀)
  map_smul : ∀ (c : E) (v : M) (𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F), 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞,
    ∀ b₀ ∈ 𝔟, IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ →
      ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        real (c • v) (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) =
          ι c * real v (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀)

variable {ι} {n : Ideal (𝓞 F)} {k : ℤ} {P : Finset (Ideal (𝓞 F))} {real : M → (Fn F)}
  {u : P → Module.End E M}

namespace IsHeckeModule

omit [IsTotallyReal F] in
/-- `real 0` vanishes at the cusps of level `n`. -/
theorem real_zero (h : IsHeckeModule ι n k P real u) {𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : F} (ha₀ : a₀ ∈ 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {z : {v : InfinitePlace F // v.IsReal} → ℂ}
    (hz : z ∈ hilbertTube {v : InfinitePlace F // v.IsReal}) :
    real 0 (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) = 0 := by
  have h1 := h.map_smul 0 0 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz
  rwa [zero_smul, map_zero, zero_mul] at h1

/-- The elements of `M` whose realization has constant term `0` at the cusps of level `n` above
`∞` at the primes of `T`. -/
def boundary (h : IsHeckeModule ι n k P real u) (T : Finset (Ideal (𝓞 F))) : Submodule E M where
  carrier := {v | ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
    IsLevelCusp n T 𝔞 𝔟 a₀ b₀ → HasConstant (O := 𝓞 F) (realEmb F)
      (fun z ↦ real v (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀)) 0}
  add_mem' := by
    intro v w hv hw 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
    have h1 := (hv 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc).add (hw 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc)
    rw [add_zero] at h1
    exact h1.congr_tube fun z hz ↦ h.map_add v w 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc.prim z hz
  zero_mem' := by
    intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
    exact HasConstant.zero.congr_tube fun z hz ↦ h.real_zero h𝔞 h𝔟 ha₀ hb₀ hc.prim hz
  smul_mem' := by
    intro c v hv 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
    have h1 := (hv 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc).const_mul (ι c)
    rw [mul_zero] at h1
    exact h1.congr_tube fun z hz ↦ h.map_smul c v 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc.prim z hz

omit [IsTotallyReal F] in
/-- The constant terms of `real v` as a function of the cusp. -/
theorem exists_cuspConstants (h : IsHeckeModule ι n k P real u) (v : M) :
    ∃ κ : FractionalIdeal (𝓞 F)⁰ F → FractionalIdeal (𝓞 F)⁰ F → F → F → ℂ,
      HasCuspConstants (realEmb F) n ∅ (real v) κ := by
  refine ⟨fun 𝔞 𝔟 a₀ b₀ ↦
    if hh : 𝔞 ≠ 0 ∧ 𝔟 ≠ 0 ∧ a₀ ∈ 𝔞 ∧ b₀ ∈ 𝔟 ∧ IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ then
      Classical.choose (h.const v 𝔞 𝔟 hh.1 hh.2.1 a₀ hh.2.2.1 b₀ hh.2.2.2.1 hh.2.2.2.2)
    else 0, ⟨fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc ↦ ?_⟩⟩
  have hh : 𝔞 ≠ 0 ∧ 𝔟 ≠ 0 ∧ a₀ ∈ 𝔞 ∧ b₀ ∈ 𝔟 ∧ IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ :=
    ⟨h𝔞, h𝔟, ha₀, hb₀, hc.prim⟩
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  exact Classical.choose_spec (h.const v 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc.prim)

variable (hn : n ≠ ⊥)
include hn

omit [IsTotallyReal F] in
/-- `real (u p v) = U_p (real v)` at every cusp of level `n`. -/
theorem real_hecke_cusp (h : IsHeckeModule ι n k P real u) (p : P) (v : M)
    {𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : F} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀)
    {z : {v : InfinitePlace F // v.IsReal} → ℂ}
    (hz : z ∈ hilbertTube {v : InfinitePlace F // v.IsReal}) :
    real (u p v) (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) =
      heckeU (realEmb F) ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (p : Ideal (𝓞 F))
        (real v) (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) := by
  obtain ⟨hpmax, -, hnp⟩ := h.prime p p.2
  have hΞ := (h.level (u p v)).sub
    ((h.level v).heckeU (p : Ideal (𝓞 F)) hnp ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹)
  exact sub_eq_zero.1 (eq_zero_of_standard_charts hn hΞ
    (fun 𝔠 h𝔠 z hz ↦ sub_eq_zero.2 (h.hecke p v 𝔠 h𝔠 z hz)) h𝔞 h𝔟 ha₀ hb₀ hprim hz)

/-- The realization intertwines the powers of `u p - lam` and of `U_p - lam` at every cusp of
level `n`. -/
theorem iterate_eq (h : IsHeckeModule ι n k P real u) (p : P) (lam : E) (v : M) (j : ℕ) :
    ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        ((heckeUSub (realEmb F) ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (ι lam)
            (p : Ideal (𝓞 F)))^[j] (real v))
          (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) =
        real (((u p - lam • (1 : Module.End E M)) ^ j) v)
          (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) := by
  obtain ⟨hpmax, hp0, hnp⟩ := h.prime p p.2
  have hfin : Finite (𝓞 F ⧸ (p : Ideal (𝓞 F))) := Ideal.finiteQuotientOfFreeOfNeBot _ hp0
  induction j with
  | zero =>
    intro 𝔞 𝔟 _ _ a₀ _ b₀ _ _ z _
    rw [pow_zero, Function.iterate_zero, one_apply_eq_self]
    rfl
  | succ j ih =>
    intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz
    rw [Function.iterate_succ_apply']
    show heckeU (realEmb F) ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (p : Ideal (𝓞 F)) _
        (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) +
      -(ι lam) * ((heckeUSub (realEmb F) ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (ι lam)
          (p : Ideal (𝓞 F)))^[j] (real v))
        (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) = _
    have e : ((u p - lam • (1 : Module.End E M)) ^ (j + 1)) v =
        u p (((u p - lam • (1 : Module.End E M)) ^ j) v) +
          (-lam) • ((u p - lam • (1 : Module.End E M)) ^ j) v := by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, neg_smul, sub_eq_add_neg]
    rw [heckeU_congr_cusps (p : Ideal (𝓞 F)) hp0 _ ih h𝔞 h𝔟 ha₀ hb₀ hprim hz,
      ih 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz,
      ← h.real_hecke_cusp hn p _ h𝔞 h𝔟 ha₀ hb₀ hprim hz, e,
      h.map_add _ _ 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz,
      h.map_smul _ _ 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz, map_neg]

/-- `u p` keeps the space of the elements whose constant terms vanish at the cusps above `∞` at
all primes of `P`. -/
theorem mapsTo_boundary (h : IsHeckeModule ι n k P real u) (p : P) :
    Set.MapsTo (u p) (h.boundary P) (h.boundary P) := by
  intro v hv 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
  obtain ⟨hpmax, hp0, hnp⟩ := h.prime p p.2
  have hfin : Finite (𝓞 F ⧸ (p : Ideal (𝓞 F))) := Ideal.finiteQuotientOfFreeOfNeBot _ hp0
  obtain ⟨κ, hκ⟩ := h.exists_cuspConstants v
  have hκP : HasCuspConstants (realEmb F) n P (real v) κ := hκ.of_empty
  have hvan : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ ((p : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) * 𝔞, ∀ b₀ ∈ 𝔟,
        IsLevelCusp n P 𝔞 𝔟 a₀ b₀ → κ 𝔞 𝔟 a₀ b₀ = 0 :=
    fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc ↦
      HasConstant.unique_numberField
        (hκP.const 𝔞 𝔟 h𝔞 h𝔟 a₀ (coeIdeal_mul_le_self _ 𝔞 ha₀) b₀ hb₀ hc)
        (hv 𝔞 𝔟 h𝔞 h𝔟 a₀ (coeIdeal_mul_le_self _ 𝔞 ha₀) b₀ hb₀ hc)
  have h1 := (hκP.heckeU (p : Ideal (𝓞 F)) hp0 hvan
    ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹).const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
  have e : heckeUConst ((Ideal.absNorm (p : Ideal (𝓞 F)) : ℕ) : ℂ)⁻¹ (p : Ideal (𝓞 F)) κ
      𝔞 𝔟 a₀ b₀ = 0 := ite_eq_left_of_eq_true _ _ (eq_true (hc.above p p.2))
  rw [e] at h1
  exact h1.congr_tube fun z hz ↦ h.real_hecke_cusp hn p v h𝔞 h𝔟 ha₀ hb₀ hc.prim hz

/-- A simultaneous generalized eigenvector of the `u p` with an ordinary system of eigenvalues,
whose constant terms vanish at the cusps above `∞` at all primes of `P`, has constant term `0`
at every cusp of level `n`. -/
theorem genEigen_le_boundary (h : IsHeckeModule ι n k P real u) (χ : P → E)
    (hχ : OrdinaryPart.IsUnitSystem χ) :
    h.boundary P ⊓ ⨅ p, (u p).maxGenEigenspace (χ p) ≤
      h.boundary ∅ := by
  rintro v ⟨hv, hgen⟩
  rw [SetLike.mem_coe, Module.End.mem_iInf_maxGenEigenspace_iff] at hgen
  obtain ⟨κ, hκ⟩ := h.exists_cuspConstants v
  have hzero := cuspConst_eq_zero_of_ordinary_numberField hn (h.level v) hκ P h.prime
    (fun p hp ↦ by
      obtain ⟨j, hj⟩ := hgen ⟨p, hp⟩
      refine ⟨ι (χ ⟨p, hp⟩), j, fun 𝔠 h𝔠 z hz ↦ ?_, fun r hr ↦
        pow_ne_of_norm_eq_one ι (hχ ⟨p, hp⟩) (h.norm_lt p hp) h.weight hr⟩
      have h1 := h.iterate_eq hn ⟨p, hp⟩ (χ ⟨p, hp⟩) v j 𝔠 1 h𝔠 one_ne_zero 0
        (Submodule.zero_mem (𝔠 : Submodule (𝓞 F) F)) 1 (one_mem_one (𝓞 F)⁰)
        (isPrimitiveCusp_standard n 𝔠) z hz
      rw [chartVec_zero_one, hj] at h1
      rw [h1, ← chartVec_zero_one (realEmb F) z]
      exact h.real_zero h𝔠 one_ne_zero (Submodule.zero_mem (𝔠 : Submodule (𝓞 F) F))
        (one_mem_one (𝓞 F)⁰) (isPrimitiveCusp_standard n 𝔠) hz)
    (fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc ↦
      HasConstant.unique_numberField
        ((hκ.of_empty (T := P)).const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc)
        (hv 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc))
  intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
  have h1 := hκ.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
  rwa [hzero 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc.prim] at h1

end IsHeckeModule

variable [IsUltrametricDist E] [IsAlgClosed E] [FiniteDimensional E M]

/-- The ordinary projector of a Hecke module: the projector onto the sum of the simultaneous
generalized eigenspaces of the `u p` with an ordinary system of eigenvalues, along the sum of the
others. -/
def ordinaryProjector (h : IsHeckeModule ι n k P real u) : Module.End E M :=
  OrdinaryPart.proj u OrdinaryPart.IsUnitSystem h.comm

omit [IsTotallyReal F] [IsUltrametricDist E] in
theorem isIdempotentElem_ordinaryProjector (h : IsHeckeModule ι n k P real u) :
    IsIdempotentElem (ordinaryProjector h) :=
  OrdinaryPart.isIdempotentElem_proj _ h.comm

omit [IsTotallyReal F] [IsUltrametricDist E] in
theorem range_ordinaryProjector (h : IsHeckeModule ι n k P real u) :
    LinearMap.range (ordinaryProjector h) = OrdinaryPart.ordPart u OrdinaryPart.IsUnitSystem :=
  OrdinaryPart.range_proj _ h.comm

omit [IsUltrametricDist E] in
/-- The ordinary projector kills the boundary: if the constant terms of `real v` vanish at the
cusps above `∞` at all primes of `P`, the constant terms of `real (e v)` vanish at all cusps of
level `n` (and `e v` still vanishes on the cusps above `∞` at `P`). -/
theorem ordinaryProjector_mem_boundary (hn : n ≠ ⊥) (h : IsHeckeModule ι n k P real u) {v : M}
    (hv : v ∈ h.boundary P) :
    ordinaryProjector h v ∈ h.boundary P ⊓ h.boundary ∅ :=
  OrdinaryPart.proj_mem OrdinaryPart.IsUnitSystem h.comm (h.boundary P)
    (h.boundary ∅) (fun p ↦ h.mapsTo_boundary hn p)
    (fun χ hχ ↦ h.genEigen_le_boundary hn χ hχ) hv

omit [IsTotallyReal F] in
/-- The ordinary projector preserves integral structures: every additive subgroup of `M` stable
under the scalars of absolute value `≤ 1` and under the `u p` (for instance the elements with
integral coefficient systems) is mapped into itself. -/
theorem ordinaryProjector_mem_lattice (h : IsHeckeModule ι n k P real u) (Λ : AddSubgroup M)
    (hsmul : ∀ c : E, ‖c‖ ≤ 1 → ∀ v ∈ Λ, c • v ∈ Λ) (hu : ∀ p, ∀ v ∈ Λ, u p v ∈ Λ) {v : M}
    (hv : v ∈ Λ) : ordinaryProjector h v ∈ Λ :=
  OrdinaryPart.proj_mem_of_stable h.integral h.comm Λ hsmul hu hv

omit [IsTotallyReal F] in
/-- The ordinary projector commutes with every endomorphism commuting with the `u p`. In
particular it is linear over any ring acting on `M` through such endomorphisms, so it preserves
congruences modulo an element of that ring. -/
theorem commute_ordinaryProjector (h : IsHeckeModule ι n k P real u) {S : Module.End E M}
    (hS : ∀ p, Commute S (u p)) : Commute S (ordinaryProjector h) :=
  OrdinaryPart.commute_proj h.integral h.comm hS

end NumberField

end New.BrumerStark
