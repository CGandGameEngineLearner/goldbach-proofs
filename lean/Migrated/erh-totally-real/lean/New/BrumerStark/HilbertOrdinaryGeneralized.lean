import New.BrumerStark.HilbertOrdinaryCusp
import New.BrumerStark.HilbertCuspUnimodular

/-!
# Generalized eigenvectors of `U_p` have no constant term at the cusps not above `∞` at `p`

Dasgupta–Kakde, *On constant terms of Eisenstein series*, Theorem 5.1, reduces to eigenforms by
the semisimplicity of `U_p` on the ordinary part. The reduction is not needed: the argument of
Proof 2 applies to every function killed by a power of `U_p - lam`.

* `IsLevelFunction emb n k Φ`: the laws (A0) and (A1) of `IsLevelForm`.
* `heckeU_congr`, `heckeU_homog`: `U_q` (`q ∣ n`) keeps the two laws.
* `heckeU_cuspConstant_infty`, `HasCuspConstants.heckeU`: if the constant terms of `Φ` vanish at
  the cusps above `∞` at `p`, then `U_p Φ` has the constant terms `heckeUConst ν p κ`: `0` at the
  cusps above `∞` at `p`, `ν κ(𝔞, p⁻¹ 𝔟; a₀, b₀)` at the others.
* `heckeUSub emb ν lam p Φ = U_p Φ - lam Φ`, with its laws and constant terms.
* `cuspConst_eq_zero_of_iterate`: if `(U_p - lam)^m Φ` vanishes on the cusp charts and the
  constant terms of `Φ` vanish at the cusps above `∞` at `p`, they vanish at the cusps not above
  `∞` at `p` (under the condition on `lam` of `cuspConst_eq_zero`).
* `eq_zero_of_standard_charts`, `cuspConst_eq_zero_of_iterate_charts`: the same with
  `(U_p - lam)^m Φ = 0` asked on the standard charts `(𝔠 z ⊕ O, 1)` only.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ) [Fintype ι] [Nonempty ι]
  {T : Finset (Ideal O)}

/-- The laws (A0) and (A1) of a form of level `n` and weight `k`: `Φ(L, e)` depends on `e`
modulo `n L` and is homogeneous of degree `-k`. -/
structure IsLevelFunction (n : Ideal O) (k : ℤ)
    (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) : Prop where
  congr : ∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
    Φ L e = Φ L e'
  homog : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
    Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e

omit [Nonempty ι] in
theorem IsLevelForm.isLevelFunction {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀) :
    IsLevelFunction emb n k Φ :=
  ⟨h.congr, h.homog⟩

variable {emb}

omit [IsDedekindDomain O] [IsFractionRing O K] [Nonempty ι] in
/-- `U_q`, `q ∣ n`, keeps the two laws. -/
theorem IsLevelFunction.heckeU {n : Ideal O} {k : ℤ}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} (h : IsLevelFunction emb n k Φ)
    (q : Ideal O) [q.IsMaximal] (hnq : n ≤ q) (ν : ℂ) :
    IsLevelFunction emb n k (New.BrumerStark.heckeU emb ν q Φ) := by
  refine ⟨?_, ?_⟩
  · intro L e e' hee
    show ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e ∈ q • L'' then 0 else Φ L'' e) =
      ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e' ∈ q • L'' then 0 else Φ L'' e')
    have key : ∀ L'' ∈ supLattices emb q L,
        (if e ∈ q • L'' then 0 else Φ L'' e) = (if e' ∈ q • L'' then 0 else Φ L'' e') := by
      intro L'' hL''
      have hmem : e - e' ∈ q • L'' := Submodule.smul_mono hnq hL''.1 hee
      have hΦ : Φ L'' e = Φ L'' e' :=
        h.congr L'' e e' (Submodule.smul_mono (le_refl n) hL''.1 hee)
      by_cases he : e ∈ q • L''
      · have he' : e' ∈ q • L'' := by
          have e0 : e' = e - (e - e') := by abel
          rw [e0]
          exact Submodule.sub_mem _ he hmem
        rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he')]
      · have he' : e' ∉ q • L'' := fun h1 ↦ by
          have e0 : e = e' + (e - e') := by abel
          exact he (by rw [e0]; exact Submodule.add_mem _ h1 hmem)
        rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false he'), hΦ]
    rw [finsum_mem_congr rfl key]
  · intro α hα L e
    have hinj := scaleMap_injective (O := O) emb hα
    show ν * ∑ᶠ L'' ∈ supLattices emb q (L.map (scaleMap emb α)),
        (if scaleMap (O := O) emb α e ∈ q • L'' then 0
          else Φ L'' (scaleMap (O := O) emb α e)) =
      (∏ i, α i) ^ (-k) * (ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e ∈ q • L'' then 0 else Φ L'' e))
    have key : ∀ L' ∈ supLattices emb q L,
        (if scaleMap (O := O) emb α e ∈ q • L'.map (scaleMap emb α) then 0
          else Φ (L'.map (scaleMap emb α)) (scaleMap (O := O) emb α e)) =
        (∏ i, α i) ^ (-k) * (if e ∈ q • L' then 0 else Φ L' e) := by
      intro L' _
      have hiff : scaleMap (O := O) emb α e ∈ q • L'.map (scaleMap emb α) ↔ e ∈ q • L' := by
        rw [← Submodule.map_smul'']
        exact ⟨fun ⟨w, hw, hwe⟩ ↦ hinj hwe ▸ hw, fun h1 ↦ ⟨e, h1, rfl⟩⟩
      by_cases he : e ∈ q • L'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 he)),
          ite_eq_left_of_eq_true _ _ (eq_true he), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h1 ↦ he (hiff.1 h1)),
          ite_eq_right_of_eq_false _ _ (eq_false he), h.homog α hα L' e]
    rw [supLattices_map emb q hinj (scaleMap_surjective emb hα),
      finsum_mem_image (Submodule.map_injective_of_injective hinj).injOn,
      finsum_mem_congr rfl key, ← mul_finsum_mem]
    ring

variable (emb)

/-- `U_p Φ - lam Φ`. -/
def heckeUSub (ν lam : ℂ) (p : Ideal O) (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) :
    Submodule O (EmbSpace emb) → EmbSpace emb → ℂ :=
  fun L e ↦ New.BrumerStark.heckeU emb ν p Φ L e + -lam * Φ L e

variable {emb}

omit [IsDedekindDomain O] [IsFractionRing O K] [Nonempty ι] in
theorem IsLevelFunction.heckeUSub {n : Ideal O} {k : ℤ}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} (h : IsLevelFunction emb n k Φ)
    (p : Ideal O) [p.IsMaximal] (hnp : n ≤ p) (ν lam : ℂ) :
    IsLevelFunction emb n k (New.BrumerStark.heckeUSub emb ν lam p Φ) := by
  have hU := h.heckeU p hnp ν
  refine ⟨fun L e e' hee ↦ ?_, fun α hα L e ↦ ?_⟩
  · show New.BrumerStark.heckeU emb ν p Φ L e + -lam * Φ L e =
      New.BrumerStark.heckeU emb ν p Φ L e' + -lam * Φ L e'
    rw [hU.congr L e e' hee, h.congr L e e' hee]
  · show New.BrumerStark.heckeU emb ν p Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) +
        -lam * Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) =
      (∏ i, α i) ^ (-k) * (New.BrumerStark.heckeU emb ν p Φ L e + -lam * Φ L e)
    rw [hU.homog α hα L e, h.homog α hα L e]
    ring

omit [IsDedekindDomain O] [IsFractionRing O K] [Nonempty ι] in
theorem IsLevelFunction.heckeUSub_iterate {n : Ideal O} {k : ℤ} (p : Ideal O) [p.IsMaximal]
    (hnp : n ≤ p) (ν lam : ℂ) (m : ℕ) :
    ∀ {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}, IsLevelFunction emb n k Φ →
      IsLevelFunction emb n k ((New.BrumerStark.heckeUSub emb ν lam p)^[m] Φ) := by
  induction m with
  | zero => exact fun h ↦ h
  | succ m ih =>
    intro Φ h
    rw [Function.iterate_succ_apply]
    exact ih (h.heckeUSub p hnp ν lam)

/-- The constant terms of `U_p Φ`, for `Φ` with constant terms `κ` vanishing at the cusps above
`∞` at `p`. -/
def heckeUConst (ν : ℂ) (p : Ideal O) (κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ) :
    FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ :=
  fun 𝔞 𝔟 a₀ b₀ ↦ if a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞 then 0
    else ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀

variable (emb)

/-- If the constant terms of `Φ` vanish at the cusps above `∞` at `p`, so do those of `U_p Φ`: of
the superlattices of `𝔞 z ⊕ 𝔟` at a cusp with `a₀ ∈ p 𝔞`, `𝔞 z ⊕ p⁻¹ 𝔟` contains the marked
vector in `p` times itself and is omitted, and the others are cusps above `∞` at `p`. -/
theorem heckeU_cuspConstant_infty (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥)
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    {n : Ideal O} (h : HasCuspConstants emb n T Φ κ)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (ν : ℂ) {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K}
    (ha₀p : a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    HasConstant (O := O) emb
      (fun z ↦ New.BrumerStark.heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
      0 := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  have h𝔭 : 𝔭 ≠ 0 := coeIdeal_ne_zero.2 hp
  have h𝔭i : 𝔭⁻¹ ≠ 0 := inv_ne_zero h𝔭
  have ha₀ : a₀ ∈ 𝔞 := coeIdeal_mul_le_self p 𝔞 ha₀p
  obtain ⟨S, hS, -⟩ := exists_cosetReps p h𝔞 h𝔟
  have hle : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≤ 𝔭⁻¹ * 𝔠 := fun 𝔠 ↦ by
    have h1 := coeIdeal_mul_le_self p (𝔭⁻¹ * 𝔠)
    rwa [mul_inv_cancel_left₀ h𝔭] at h1
  have hval : ∀ z ∈ hilbertTube ι,
      New.BrumerStark.heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
        ν * ∑ s ∈ S, if b₀ - s * a₀ ∈ 𝔭 * 𝔟 then 0
          else Φ (chartLattice emb (𝔭⁻¹ * 𝔞) 𝔟 (z + realPoint emb s))
            (chartVec emb (z + realPoint emb s) a₀ (b₀ - s * a₀)) := by
    intro z hz
    show ν * ∑ᶠ L'' ∈ supLattices emb p (chartLattice emb 𝔞 𝔟 z),
        (if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)) = _
    rw [finsum_supLattices_chartLattice emb p hp h𝔞 h𝔟 hz hS
      fun L'' ↦ if chartVec emb z a₀ b₀ ∈ p • L'' then 0 else Φ L'' (chartVec emb z a₀ b₀)]
    have e1 : chartVec emb z a₀ b₀ ∈ p • chartLattice emb 𝔞 (𝔭⁻¹ * 𝔟) z := by
      rw [smul_chartLattice, mul_inv_cancel_left₀ h𝔭]
      exact ⟨a₀, ha₀p, b₀, hb₀, rfl⟩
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
    rw [ite_eq_left_of_eq_true _ _ (eq_true e1), zero_add, Finset.sum_congr rfl e2]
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
  have htot := (HasConstant.sum_zero S hterm).const_mul ν
  rw [mul_zero] at htot
  exact htot.congr_tube hval

variable {emb}

/-- The constant terms of `U_p Φ`. -/
theorem HasCuspConstants.heckeU (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥)
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    {n : Ideal O} (h : HasCuspConstants emb n T Φ κ)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (ν : ℂ) : HasCuspConstants emb n T (New.BrumerStark.heckeU emb ν p Φ) (heckeUConst ν p κ) := by
  refine ⟨fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim ↦ ?_⟩
  by_cases hc : a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞
  · have e : heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ = 0 := ite_eq_left_of_eq_true _ _ (eq_true hc)
    rw [e]
    exact heckeU_cuspConstant_infty emb p hp h hvan ν h𝔞 h𝔟 hc hb₀ hprim
  · have e : heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ = ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀ :=
      ite_eq_right_of_eq_false _ _ (eq_false hc)
    rw [e]
    exact heckeU_cuspConstant emb p hp h hvan ν h𝔞 h𝔟 ha₀ hc hb₀ hprim

/-- The constant terms of `U_p Φ - lam Φ`. -/
theorem HasCuspConstants.heckeUSub (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥)
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    {n : Ideal O} (h : HasCuspConstants emb n T Φ κ)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (ν lam : ℂ) :
    HasCuspConstants emb n T (New.BrumerStark.heckeUSub emb ν lam p Φ)
      (fun 𝔞 𝔟 a₀ b₀ ↦ heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ + -lam * κ 𝔞 𝔟 a₀ b₀) :=
  ⟨fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim ↦
    ((h.heckeU p hp hvan ν).const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).add
      ((h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).const_mul (-lam))⟩

section Iterate

variable (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥) {D : FractionalIdeal O⁰ K}
  (hD : D ≠ 0)
  (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
    ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
  {n : Ideal O} (hnp : n ≤ p) {k : ℤ} {ν lam : ℂ}
  {r : ℕ} {π₀ : O} (hπpos : ∀ i, 0 < emb i (algebraMap O K π₀))
  (hπ : spanSingleton O⁰ (algebraMap O K π₀) = (p : FractionalIdeal O⁰ K) ^ r)
  {v : ℕ} (hπn : ∀ w ∈ p ^ v, (π₀ - 1) * w ∈ n)
  (hne : lam ^ r ≠ ν ^ r * (∏ i, (emb i (algebraMap O K π₀) : ℂ)) ^ k)

include hp hD hdual hnp hπpos hπ hπn hne

/-- A function killed on the cusp charts by a power of `U_p - lam`, whose constant terms vanish at
the cusps above `∞` at `p`, has constant term `0` at every cusp not above `∞` at `p`, as soon as
`lamʳ ≠ νʳ N(π)^k` for a totally positive generator `π` of `pʳ` with `(π - 1) pᵛ ⊆ n`. -/
theorem cuspConst_eq_zero_of_iterate (m : ℕ) :
    ∀ (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ)
      (κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ),
      IsLevelFunction emb n k Φ → HasCuspConstants emb n T Φ κ →
      (∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
        ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
          κ 𝔞 𝔟 a₀ b₀ = 0) →
      (∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
        IsLevelCusp n T 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube ι,
          ((New.BrumerStark.heckeUSub emb ν lam p)^[m] Φ) (chartLattice emb 𝔞 𝔟 z)
            (chartVec emb z a₀ b₀) = 0) →
      ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞,
        a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞 → ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
          κ 𝔞 𝔟 a₀ b₀ = 0 := by
  induction m with
  | zero =>
    intro Φ κ _ h _ hgen 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ _ b₀ hb₀ hprim
    have h1 := h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim
    have h2 : HasConstant (O := O) emb
        (fun z ↦ Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀)) 0 :=
      HasConstant.zero.congr_tube fun z hz ↦ hgen 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz
    exact HasConstant.unique p hp hD hdual h1 h2
  | succ m ih =>
    intro Φ κ hΦ h hvan hgen
    have hvanΨ : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
        ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
          heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ + -lam * κ 𝔞 𝔟 a₀ b₀ = 0 := by
      intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀p b₀ hb₀ hprim
      have e : heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ = 0 := ite_eq_left_of_eq_true _ _ (eq_true ha₀p)
      rw [e, hvan 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀p b₀ hb₀ hprim, mul_zero, add_zero]
    have hΨ := ih (New.BrumerStark.heckeUSub emb ν lam p Φ)
      (fun 𝔞 𝔟 a₀ b₀ ↦ heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ + -lam * κ 𝔞 𝔟 a₀ b₀)
      (hΦ.heckeUSub p hnp ν lam) (h.heckeUSub p hp hvan ν lam) hvanΨ
      (fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz ↦ by
        have h1 := hgen 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz
        rwa [Function.iterate_succ_apply] at h1)
    intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ ha₀p b₀ hb₀ hprim
    refine cuspConst_eq_zero_of_step p hp hD hdual h hΦ.congr hΦ.homog
      (fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ ha₀p b₀ hb₀ hprim ↦ ?_) h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim hπpos hπ hπn hne
    have h1 : heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ + -lam * κ 𝔞 𝔟 a₀ b₀ = 0 :=
      hΨ 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ ha₀p b₀ hb₀ hprim
    have e : heckeUConst ν p κ 𝔞 𝔟 a₀ b₀ = ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀ :=
      ite_eq_right_of_eq_false _ _ (eq_false ha₀p)
    rw [e] at h1
    linear_combination -h1

end Iterate

omit [Nonempty ι] in
/-- A function with the laws (A0), (A1) of level `n ≠ 0` that vanishes on the standard charts
`(𝔠 z ⊕ O, 1)` vanishes on every cusp chart of level `n`. -/
theorem eq_zero_of_standard_charts {n : Ideal O} (hn : n ≠ ⊥) {k : ℤ}
    {Ξ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} (hΞ : IsLevelFunction emb n k Ξ)
    (h0 : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≠ 0 → ∀ z ∈ hilbertTube ι,
      Ξ (chartLattice emb 𝔠 1 z) (oneVec emb) = 0)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    Ξ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) = 0 := by
  obtain ⟨a₁, b₁, x, y, hdet, H⟩ := apply_primitiveCusp_eq_slash emb hn h𝔞 h𝔟 ha₀ hb₀ hprim
  rw [H Ξ k hΞ.congr hΞ.homog z hz,
    h0 _ (mul_ne_zero h𝔞 h𝔟) _ (cuspMoebius_mem_tube emb hz hdet), mul_zero]

/-- `cuspConst_eq_zero_of_iterate` with `(U_p - lam)^m Φ = 0` asked on the standard charts
`(𝔠 z ⊕ O, 1)` only. -/
theorem cuspConst_eq_zero_of_iterate_charts (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)]
    (hp : p ≠ ⊥) {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {n : Ideal O} (hn : n ≠ ⊥) (hnp : n ≤ p) {k : ℤ} {ν lam : ℂ}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ}
    (hΦ : IsLevelFunction emb n k Φ) (h : HasCuspConstants emb n T Φ κ)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (m : ℕ)
    (hgen : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≠ 0 → ∀ z ∈ hilbertTube ι,
      ((New.BrumerStark.heckeUSub emb ν lam p)^[m] Φ) (chartLattice emb 𝔠 1 z) (oneVec emb) = 0)
    {r : ℕ} {π₀ : O} (hπpos : ∀ i, 0 < emb i (algebraMap O K π₀))
    (hπ : spanSingleton O⁰ (algebraMap O K π₀) = (p : FractionalIdeal O⁰ K) ^ r)
    {v : ℕ} (hπn : ∀ w ∈ p ^ v, (π₀ - 1) * w ∈ n)
    (hne : lam ^ r ≠ ν ^ r * (∏ i, (emb i (algebraMap O K π₀) : ℂ)) ^ k)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ 𝔞 𝔟 a₀ b₀ = 0 :=
  cuspConst_eq_zero_of_iterate p hp hD hdual hnp hπpos hπ hπn hne m Φ κ hΦ h hvan
    (fun _ _ h𝔞 h𝔟 _ ha₀ _ hb₀ hprim _ hz ↦
      eq_zero_of_standard_charts hn (hΦ.heckeUSub_iterate p hnp ν lam m) hgen h𝔞 h𝔟 ha₀ hb₀
        hprim.prim hz)
    𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ ha₀p b₀ hb₀ hprim

end New.BrumerStark
