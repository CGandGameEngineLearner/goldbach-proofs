import Mathlib
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization.Cartan
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization.Spectrum
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity

/-!
Local extraction, Γ-equivariant orthogonal coroot/center splitting,
and local coroot vanishing for `V4WeilTraceDegreeUntwisting`.

Exports (in `namespace V4WTDU`):
1. `upper_exp_unique` & `shift_eval_eq_psi` (and `shift_eval_eq_psi_diag`):
   Direct `φ₀` construction extracting `(ψ (mulSingle K v b)).val = ∏ i, ι (shift v i).val ^ e i`
   for any `upper b e`.
2. `BForm`, `VCoroot`, `VCenter`, `gammaAction`, `gammaActionQ`, `projCenter`,
   and `orth_split_coroot_center`:
   Positive-definite `W`- and `Γ`-invariant bilinear form on `X ⊗ ℚ`,
   `Γ`-equivariant orthogonal projection onto `Z_{X,ℚ}` with kernel `span_ℚ {d.2 | d ∈ D}`,
   and bounded-denominator integral decomposition `M • e = e_c + e_z`.
3. `lc_one_eq_locus` & `delta_coroot_eq_one`:
   At any quasi-split unramified place `v` and Frobenius `g`, any homomorphism
   `δ_v : H v →* Multiplicative (Fin m → ℤ)` trivial on `K v` vanishes on
   every `g`-fixed diagonal cocharacter element `b` whose cocharacter lies in `VCoroot D`.
-/

namespace V4WTDU
noncomputable section

open scoped Classical

/-! ### Part 1: Direct `φ₀` & Local Shift Extraction -/

section LocalShift

variable {n r : ℕ} {E : Type} [Field E]

/-- If `b : (Matrix (Fin n) (Fin n) E)ˣ` is block-lower-triangular with respect to `v : Fin n → ℤ`
with nonzero diagonal entries `p i`, then `b⁻¹` is also block-lower-triangular with respect to `v`
with diagonal entries `(p i)⁻¹`. -/
lemma tri_inv {v : Fin n → ℤ} {p : Fin n → E} {b : (Matrix (Fin n) (Fin n) E)ˣ}
    (hp : ∀ i, p i ≠ 0)
    (hb : ∀ i j, v i ≤ v j → b.val i j = if i = j then p i else 0) :
    ∀ i j, v i ≤ v j → b.inv i j = if i = j then (p i)⁻¹ else 0 := by
  let rank : Fin n → ℕ := fun i => (Finset.univ.filter (fun m => v m < v i)).card
  have main : ∀ N : ℕ, ∀ i : Fin n, rank i = N →
      ∀ j, v i ≤ v j → b.inv i j = if i = j then (p i)⁻¹ else 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro i hi j hij
      have hmul : (b.val * b.inv) i j = if i = j then (1 : E) else 0 := by
        rw [b.val_inv, Matrix.one_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
      · have hbi : b.val i i = p i := by simpa using hb i i le_rfl
        rw [hbi] at hmul
        split_ifs at hmul ⊢ with h
        · exact eq_inv_of_mul_eq_one_right hmul
        · exact (mul_eq_zero.mp hmul).resolve_left (hp i)
      · intro k _ hki
        by_cases hik : v i ≤ v k
        · rw [hb i k hik, ite_eq_right (Ne.symm hki), zero_mul]
        · have hlt : v k < v i := lt_of_not_ge hik
          have hsub : Finset.univ.filter (fun m => v m < v k) ⊂
              Finset.univ.filter (fun m => v m < v i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun m hm => ?_, fun hEq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
              exact lt_trans hm hlt
            · have hk_mem : k ∈ Finset.univ.filter (fun m => v m < v i) := by
                simp [hlt]
              rw [← hEq] at hk_mem
              simp at hk_mem
          have hcard : rank k < N := by
            rw [← hi]
            exact Finset.card_lt_card hsub
          have hkj_lt : v k < v j := lt_of_lt_of_le hlt hij
          have hkj_ne : k ≠ j := fun h => by subst h; exact lt_irrefl _ hkj_lt
          have hinv_zero : b.inv k j = 0 := by
            have := ih (rank k) hcard k rfl j hkj_lt.le
            rwa [ite_eq_right hkj_ne] at this
          rw [hinv_zero, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  intro i j hij
  exact main (rank i) i rfl j hij

lemma tri_mul {v : Fin n → ℤ} {p₁ p₂ : Fin n → E} {a b : Matrix (Fin n) (Fin n) E}
    (ha : ∀ i j, v i ≤ v j → a i j = if i = j then p₁ i else 0)
    (hb : ∀ i j, v i ≤ v j → b i j = if i = j then p₂ i else 0) :
    ∀ i j, v i ≤ v j → (a * b) i j = if i = j then p₁ i * p₂ i else 0 := by
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [ha i i le_rfl, hb i j hij, ite_eq_left rfl]
    split_ifs <;> simp
  · intro k _ hki
    by_cases hik : v i ≤ v k
    · rw [ha i k hik, ite_eq_right (Ne.symm hki), zero_mul]
    · have hkj : v k ≤ v j := le_trans (le_of_not_ge hik) hij
      have hne : k ≠ j := fun h => hik (h ▸ hij)
      rw [hb k j hkj, ite_eq_right hne, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

lemma unif_mem_and_inv_not_mem (O : ValuationSubring E) (base : Set E) (h1 : (1 : E) ∈ base)
    {t : E} (ht : t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y) :
    t ∈ O ∧ t⁻¹ ∉ O := by
  have h := (ht.2.2 t ht.1).mpr ⟨1, h1, O.one_mem, (mul_one t).symm⟩
  exact ⟨h.1, h.2.resolve_left ht.2.1⟩

lemma zpow_unit_eq_zero (O : ValuationSubring E) {t : E}
    (ht0 : t ≠ 0) (hto : t ∈ O) (hti : t⁻¹ ∉ O) {m : ℤ}
    (h1 : t ^ m ∈ O) (h2 : t ^ (-m) ∈ O) : m = 0 := by
  by_contra hm
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hpos : 0 < -m := neg_pos.mpr hlt
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
    have hk_pos : 0 < k := by omega
    have heq : t⁻¹ = t ^ (k - 1) * t ^ m := by
      have hm_eq : m = -((k : ℤ)) := by omega
      rw [hm_eq, zpow_neg, zpow_natCast]
      have hpow : t ^ k = t ^ (k - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
    exact hti (heq ▸ O.toSubring.mul_mem (O.toSubring.pow_mem hto _) h1)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hgt)
    have hk_pos : 0 < k := by omega
    have heq : t⁻¹ = t ^ (k - 1) * t ^ (-m) := by
      rw [hk, zpow_neg, zpow_natCast]
      have hpow : t ^ k = t ^ (k - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
    exact hti (heq ▸ O.toSubring.mul_mem (O.toSubring.pow_mem hto _) h2)

lemma eq_of_dg_eq {w : Fin n → (Fin r → ℤ)}
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    {e₁ e₂ : Fin r → ℤ}
    (he : ∀ i, (∑ k, w i k * e₁ k) = ∑ k, w i k * e₂ k) :
    e₁ = e₂ := by
  funext j
  obtain ⟨c, hc⟩ := hw_span (Pi.single j 1)
  have aux : ∀ e : Fin r → ℤ,
      e j = ∑ i, c i * (∑ k, w i k * e k) := by
    intro e
    have h1 : e j = ∑ k, (Pi.single j (1 : ℤ) : Fin r → ℤ) k * e k := by
      simp [Pi.single_apply]
    rw [h1]
    simp_rw [hc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [aux e₁, aux e₂]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (he i)

/-- Uniqueness of the cocharacter exponent `e` in an Iwasawa-type factorization `x = b * a`
with `upper b e` and `a ∈ K`. -/
theorem upper_exp_unique
    (O : ValuationSubring E)
    (w : Fin n → (Fin r → ℤ)) (h : Fin r → ℤ)
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) (K : Subgroup H)
    (hK : ∀ g : H, g ∈ K ↔ ∀ a b, g.val.val a b ∈ O ∧ g.val.inv a b ∈ O)
    (base : Set E) (h1 : (1 : E) ∈ base)
    (t : E)
    (ht : t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y)
    {b₁ b₂ : H} {e₁ e₂ : Fin r → ℤ} {a₁ a₂ : H}
    (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K)
    (hb₁ : ∀ i j, (∑ k, w i k * h k) ≤ (∑ k, w j k * h k) →
      b₁.val.val i j = if i = j then t ^ (∑ k, w i k * e₁ k) else 0)
    (hb₂ : ∀ i j, (∑ k, w i k * h k) ≤ (∑ k, w j k * h k) →
      b₂.val.val i j = if i = j then t ^ (∑ k, w i k * e₂ k) else 0)
    (heq : b₁ * a₁ = b₂ * a₂) :
    e₁ = e₂ := by
  have ht0 : t ≠ 0 := ht.2.1
  obtain ⟨hto, hti⟩ := unif_mem_and_inv_not_mem O base h1 ht
  have hcK : b₂⁻¹ * b₁ ∈ K := by
    have hmul : b₂⁻¹ * b₁ = a₂ * a₁⁻¹ := by
      calc b₂⁻¹ * b₁ = b₂⁻¹ * (b₁ * a₁) * a₁⁻¹ := by group
        _ = b₂⁻¹ * (b₂ * a₂) * a₁⁻¹ := by rw [heq]
        _ = a₂ * a₁⁻¹ := by group
    rw [hmul]
    exact K.mul_mem ha₂ (K.inv_mem ha₁)
  have hcO := (hK (b₂⁻¹ * b₁)).mp hcK
  have hb₁_inv := tri_inv (fun i => zpow_ne_zero _ ht0) hb₁
  have hb₂_inv := tri_inv (fun i => zpow_ne_zero _ ht0) hb₂
  have hprod₁ := tri_mul hb₂_inv hb₁
  have hprod₂ := tri_mul hb₁_inv hb₂
  apply eq_of_dg_eq hw_span
  intro i
  have hd₁ : (b₂⁻¹ * b₁).val.val i i = t ^ ((∑ k, w i k * e₁ k) - (∑ k, w i k * e₂ k)) := by
    change (b₂.val.inv * b₁.val.val) i i = _
    rw [hprod₁ i i le_rfl, ite_eq_left rfl, ← zpow_neg, ← zpow_add₀ ht0, neg_add_eq_sub]
  have hd₂ : (b₂⁻¹ * b₁).val.inv i i = t ^ (-((∑ k, w i k * e₁ k) - (∑ k, w i k * e₂ k))) := by
    change (b₁.val.inv * b₂.val.val) i i = _
    rw [hprod₂ i i le_rfl, ite_eq_left rfl, ← zpow_neg, ← zpow_add₀ ht0]
    congr 1; ring
  have hsub := zpow_unit_eq_zero O ht0 hto hti (hd₁ ▸ (hcO i i).1) (hd₂ ▸ (hcO i i).2)
  omega

/-- Direct `φ₀` extraction: from the normalized-section shift property at a place `v`,
extract `ψ_v b = ∏ i, ι (sh i).val ^ e i` for every `b : H` with `upper b e`. -/
theorem shift_eval_eq_psi
    {k : Type} [Field k] (ι : k ≃+* ℂ)
    (O : ValuationSubring E)
    (w : Fin n → (Fin r → ℤ)) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (h : Fin r → ℤ)
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) (K : Subgroup H)
    (hK : ∀ g : H, g ∈ K ↔ ∀ a b, g.val.val a b ∈ O ∧ g.val.inv a b ∈ O)
    (base : Set E) (h1 : (1 : E) ∈ base)
    (q : ℕ) (hq : 0 < q)
    (t : E)
    (ht : t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y)
    (ψ_v : H → ℂ) (sh : Fin r → kˣ)
    (hshift :
      let pr := fun a b : Fin r → ℤ => ∑ i, a i * b i
      let dg := fun (a : Fin r → ℤ) i => pr (w i) a
      let pos := D.filter fun d => 0 < pr d.1 h
      let upper := fun (b : H) (e : Fin r → ℤ) => ∀ i j, dg h i ≤ dg h j →
        b.val.val i j = if i = j then t ^ dg e i else 0
      let norm := fun (z : Fin r → kˣ) (φ : H → ℂ) =>
        ∀ b e, upper b e → ∀ a ∈ K, φ (b * a) = (∏ i, ι (z i).val ^ e i) *
          (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 e))
      ∀ z φ, norm z φ → norm (sh * z) (fun x => ψ_v x * φ x))
    {b : H} {e : Fin r → ℤ}
    (hb : ∀ i j, (∑ k, w i k * h k) ≤ (∑ k, w j k * h k) →
      b.val.val i j = if i = j then t ^ (∑ k, w i k * e k) else 0) :
    ψ_v b = ∏ i, ι (sh i).val ^ e i := by
  let pr := fun a b : Fin r → ℤ => ∑ i, a i * b i
  let dg := fun (a : Fin r → ℤ) i => pr (w i) a
  let pos := D.filter fun d => 0 < pr d.1 h
  let upper := fun (b : H) (e : Fin r → ℤ) => ∀ i j, dg h i ≤ dg h j →
    b.val.val i j = if i = j then t ^ dg e i else 0
  let φ₀ : H → ℂ := fun x =>
    if hx : ∃ b' e', upper b' e' ∧ ∃ a' ∈ K, x = b' * a' then
      (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 hx.choose_spec.choose))
    else 0
  have hφ₀_eval : ∀ (b' : H) (e' : Fin r → ℤ), upper b' e' → ∀ a' ∈ K,
      φ₀ (b' * a') = (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 e')) := by
    intro b' e' hb' a' ha'
    have hex : ∃ b'' e'', upper b'' e'' ∧ ∃ a'' ∈ K, b' * a' = b'' * a'' :=
      ⟨b', e', hb', a', ha', rfl⟩
    simp only [φ₀, dite_eq_left hex]
    obtain ⟨hb'', a'', ha'', heq⟩ := hex.choose_spec.choose_spec
    have he_eq : hex.choose_spec.choose = e' :=
      (upper_exp_unique O w h hw_span H K hK base h1 t ht ha' ha'' hb' hb'' heq).symm
    rw [he_eq]
  have hφ₀_norm :
      ∀ b' e', upper b' e' → ∀ a' ∈ K,
        φ₀ (b' * a') = (∏ i, ι ((1 : Fin r → kˣ) i).val ^ e' i) *
          (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 e')) := by
    intro b' e' hb' a' ha'
    rw [hφ₀_eval b' e' hb' a' ha']
    simp
  have hshifted := hshift 1 φ₀ hφ₀_norm b e hb 1 K.one_mem
  dsimp only at hshifted
  rw [mul_one, mul_one] at hshifted
  have hφb : φ₀ b = (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 e)) := by
    simpa only [mul_one] using hφ₀_eval b e hb 1 K.one_mem
  rw [hφb] at hshifted
  have hsq_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))
  exact mul_right_cancel₀ (zpow_ne_zero _ hsq_ne) hshifted

/-- Specialization of `shift_eval_eq_psi` to a diagonal element `b.val.val = diagonal (t ^ dg e i)`. -/
theorem shift_eval_eq_psi_diag
    {k : Type} [Field k] (ι : k ≃+* ℂ)
    (O : ValuationSubring E)
    (w : Fin n → (Fin r → ℤ)) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (h : Fin r → ℤ)
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) (K : Subgroup H)
    (hK : ∀ g : H, g ∈ K ↔ ∀ a b, g.val.val a b ∈ O ∧ g.val.inv a b ∈ O)
    (base : Set E) (h1 : (1 : E) ∈ base)
    (q : ℕ) (hq : 0 < q)
    (t : E)
    (ht : t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
      (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y)
    (ψ_v : H → ℂ) (sh : Fin r → kˣ)
    (hshift :
      let pr := fun a b : Fin r → ℤ => ∑ i, a i * b i
      let dg := fun (a : Fin r → ℤ) i => pr (w i) a
      let pos := D.filter fun d => 0 < pr d.1 h
      let upper := fun (b : H) (e : Fin r → ℤ) => ∀ i j, dg h i ≤ dg h j →
        b.val.val i j = if i = j then t ^ dg e i else 0
      let norm := fun (z : Fin r → kˣ) (φ : H → ℂ) =>
        ∀ b e, upper b e → ∀ a ∈ K, φ (b * a) = (∏ i, ι (z i).val ^ e i) *
          (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pr d.1 e))
      ∀ z φ, norm z φ → norm (sh * z) (fun x => ψ_v x * φ x))
    {b : H} {e : Fin r → ℤ}
    (hb : b.val.val = Matrix.diagonal fun i => t ^ (∑ k, w i k * e k)) :
    ψ_v b = ∏ i, ι (sh i).val ^ e i :=
  shift_eval_eq_psi ι O w D h hw_span H K hK base h1 q hq t ht ψ_v sh hshift
    (fun i j _ => by rw [hb, Matrix.diagonal_apply])

end LocalShift

/-! ### Part 2: `Γ`-Equivariant Orthogonal Split of `X ⊗ ℚ` -/

section OrthSplit

variable {n r : ℕ}

def prZ (a b : Fin r → ℤ) : ℤ := ∑ i, a i * b i

def prQ (a b : Fin r → ℚ) : ℚ := ∑ i, a i * b i

def toRat (e : Fin r → ℤ) : Fin r → ℚ := fun j => (e j : ℚ)

lemma toRat_injective : Function.Injective (toRat (r := r)) := by
  intro a b hab
  funext j
  exact Int.cast_injective (congrFun hab j)

lemma toRat_add (a b : Fin r → ℤ) : toRat (a + b) = toRat a + toRat b := by
  funext j; simp [toRat]

lemma toRat_sub (a b : Fin r → ℤ) : toRat (a - b) = toRat a - toRat b := by
  funext j; simp [toRat]

lemma toRat_neg (a : Fin r → ℤ) : toRat (-a) = -toRat a := by
  funext j; simp [toRat]

lemma toRat_zero : toRat (0 : Fin r → ℤ) = 0 := by
  funext j; simp [toRat]

lemma toRat_zsmul (c : ℤ) (a : Fin r → ℤ) : toRat (c • a) = (c : ℚ) • toRat a := by
  funext j; simp [toRat]

lemma toRat_nsmul (c : ℕ) (a : Fin r → ℤ) : toRat (c • a) = (c : ℚ) • toRat a := by
  funext j; simp [toRat]

lemma prQ_toRat (a b : Fin r → ℤ) : prQ (toRat a) (toRat b) = (prZ a b : ℚ) := by
  simp [prQ, prZ, toRat]

lemma prQ_add_right (a x y : Fin r → ℚ) : prQ a (x + y) = prQ a x + prQ a y := by
  simp [prQ, mul_add, Finset.sum_add_distrib]

lemma prQ_sub_right (a x y : Fin r → ℚ) : prQ a (x - y) = prQ a x - prQ a y := by
  simp [prQ, mul_sub, Finset.sum_sub_distrib]

lemma prQ_smul_right (a : Fin r → ℚ) (c : ℚ) (x : Fin r → ℚ) :
    prQ a (c • x) = c * prQ a x := by
  simp [prQ, Finset.mul_sum]; congr 1; ext i; ring

lemma prQ_add_left (a b x : Fin r → ℚ) : prQ (a + b) x = prQ a x + prQ b x := by
  simp [prQ, add_mul, Finset.sum_add_distrib]

lemma prQ_sub_left (a b x : Fin r → ℚ) : prQ (a - b) x = prQ a x - prQ b x := by
  simp [prQ, sub_mul, Finset.sum_sub_distrib]

lemma prQ_smul_left (c : ℚ) (a x : Fin r → ℚ) : prQ (c • a) x = c * prQ a x := by
  simp [prQ, Finset.mul_sum, mul_assoc]

/-- Positive-definite `ℚ`-bilinear form on `X ⊗ ℚ = Fin r → ℚ` defined from the weights `w`. -/
def BForm (w : Fin n → (Fin r → ℤ)) (x y : Fin r → ℚ) : ℚ :=
  ∑ i, prQ (toRat (w i)) x * prQ (toRat (w i)) y

lemma BForm_symm (w : Fin n → (Fin r → ℤ)) (x y : Fin r → ℚ) :
    BForm w x y = BForm w y x := by
  simp only [BForm]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma BForm_add_left (w : Fin n → (Fin r → ℤ)) (x₁ x₂ y : Fin r → ℚ) :
    BForm w (x₁ + x₂) y = BForm w x₁ y + BForm w x₂ y := by
  simp only [BForm, prQ_add_right, add_mul, Finset.sum_add_distrib]

lemma BForm_sub_left (w : Fin n → (Fin r → ℤ)) (x₁ x₂ y : Fin r → ℚ) :
    BForm w (x₁ - x₂) y = BForm w x₁ y - BForm w x₂ y := by
  simp only [BForm, prQ_sub_right, sub_mul, Finset.sum_sub_distrib]

lemma BForm_smul_left (w : Fin n → (Fin r → ℤ)) (c : ℚ) (x y : Fin r → ℚ) :
    BForm w (c • x) y = c * BForm w x y := by
  simp only [BForm, prQ_smul_right, mul_assoc, Finset.mul_sum]

lemma BForm_add_right (w : Fin n → (Fin r → ℤ)) (x y₁ y₂ : Fin r → ℚ) :
    BForm w x (y₁ + y₂) = BForm w x y₁ + BForm w x y₂ := by
  rw [BForm_symm, BForm_add_left, BForm_symm, BForm_symm w y₂]

lemma BForm_sub_right (w : Fin n → (Fin r → ℤ)) (x y₁ y₂ : Fin r → ℚ) :
    BForm w x (y₁ - y₂) = BForm w x y₁ - BForm w x y₂ := by
  rw [BForm_symm, BForm_sub_left, BForm_symm, BForm_symm w y₂]

lemma BForm_smul_right (w : Fin n → (Fin r → ℤ)) (c : ℚ) (x y : Fin r → ℚ) :
    BForm w x (c • y) = c * BForm w x y := by
  rw [BForm_symm, BForm_smul_left, BForm_symm]

lemma BForm_neg_right (w : Fin n → (Fin r → ℤ)) (x y : Fin r → ℚ) :
    BForm w x (-y) = -BForm w x y := by
  simpa using BForm_smul_right w (-1) x y

lemma BForm_self_nonneg (w : Fin n → (Fin r → ℤ)) (x : Fin r → ℚ) :
    0 ≤ BForm w x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma BForm_self_eq_zero_iff (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (x : Fin r → ℚ) :
    BForm w x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hzero : ∀ i : Fin n, prQ (toRat (w i)) x = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp hx
      intro i
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    funext j
    obtain ⟨c, hc⟩ := hw_span (Pi.single j 1)
    have hxj : x j = ∑ i, (c i : ℚ) * prQ (toRat (w i)) x := by
      have h1 : x j = ∑ k, ((Pi.single j (1 : ℤ) : Fin r → ℤ) k : ℚ) * x k := by
        simp [Pi.single_apply]
      rw [h1]
      simp_rw [hc, Int.cast_sum, Int.cast_mul, Finset.sum_mul, prQ, toRat,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hxj]
    exact Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
  · rintro rfl
    simp [BForm, prQ]

lemma BForm_self_pos (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    {x : Fin r → ℚ} (hx : x ≠ 0) :
    0 < BForm w x x :=
  lt_of_le_of_ne (BForm_self_nonneg w x)
    (Ne.symm (mt (BForm_self_eq_zero_iff w hw_span x).mp hx))

/-- The rational coroot subspace `span_ℚ {d.2 | d ∈ D} ⊆ Fin r → ℚ`. -/
def VCoroot (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ (toRat '' ((D.image Prod.snd : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)))

/-- The rational center subspace `{x | ∀ d ∈ D, ⟨d.1, x⟩ = 0} ⊆ Fin r → ℚ`. -/
def VCenter (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | ∀ d ∈ D, prQ (toRat d.1) x = 0}
        fun {x y} hx hy d hd => by rw [prQ_add_right, hx d hd, hy d hd, add_zero])
      fun d _ => by simp [prQ])
    fun c {x} hx d hd => by rw [prQ_smul_right, hx d hd, mul_zero]

/-- Extend any `ℤ`-linear equivalence on `Fin r → ℤ` to a `ℚ`-linear equivalence on `Fin r → ℚ`. -/
def extRat (A : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x k => ∑ j, x j * (A (Pi.single j 1) k : ℚ)
      map_add' := fun x y => by
        funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext k; simp [Finset.mul_sum, mul_assoc] }
    { toFun := fun x k => ∑ j, x j * (A.symm (Pi.single j 1) k : ℚ)
      map_add' := fun x y => by
        funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext k; simp [Finset.mul_sum, mul_assoc] }
    (by
      apply LinearMap.ext; intro x; funext k
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.id_apply]
      have hdecomp : ∀ e : Fin r → ℤ, e = ∑ j, e j • Pi.single j (1 : ℤ) := by
        intro e; funext m; simp [Finset.sum_apply, Pi.single_apply]
      have hpair : ∀ j k,
          ∑ m, (A.symm (Pi.single j 1) m : ℚ) * (A (Pi.single m 1) k : ℚ) =
            if k = j then (1 : ℚ) else 0 := by
        intro j k
        have h1 : A (A.symm (Pi.single j 1)) = Pi.single j 1 := A.apply_symm_apply _
        have h2 : A (A.symm (Pi.single j 1)) k =
            ∑ m, A.symm (Pi.single j 1) m * A (Pi.single m 1) k := by
          conv_lhs => rw [hdecomp (A.symm (Pi.single j 1)), map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        have h3 : (∑ m, A.symm (Pi.single j 1) m * A (Pi.single m 1) k : ℤ) =
            (Pi.single j (1 : ℤ) : Fin r → ℤ) k := by rw [← h2, h1]
        have h4 := congrArg (Int.cast : ℤ → ℚ) h3
        push_cast at h4
        simpa [Pi.single_apply] using h4
      calc ∑ m, (∑ j, x j * (A.symm (Pi.single j 1) m : ℚ)) * (A (Pi.single m 1) k : ℚ)
          = ∑ j, x j * ∑ m, (A.symm (Pi.single j 1) m : ℚ) * (A (Pi.single m 1) k : ℚ) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ j, x j * (if k = j then (1 : ℚ) else 0) := by
            exact Finset.sum_congr rfl fun j _ => congrArg (x j * ·) (hpair j k)
        _ = x k := by simp)
    (by
      apply LinearMap.ext; intro x; funext k
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.id_apply]
      have hdecomp : ∀ e : Fin r → ℤ, e = ∑ j, e j • Pi.single j (1 : ℤ) := by
        intro e; funext m; simp [Finset.sum_apply, Pi.single_apply]
      have hpair : ∀ j k,
          ∑ m, (A (Pi.single j 1) m : ℚ) * (A.symm (Pi.single m 1) k : ℚ) =
            if k = j then (1 : ℚ) else 0 := by
        intro j k
        have h1 : A.symm (A (Pi.single j 1)) = Pi.single j 1 := A.symm_apply_apply _
        have h2 : A.symm (A (Pi.single j 1)) k =
            ∑ m, A (Pi.single j 1) m * A.symm (Pi.single m 1) k := by
          conv_lhs => rw [hdecomp (A (Pi.single j 1)), map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        have h3 : (∑ m, A (Pi.single j 1) m * A.symm (Pi.single m 1) k : ℤ) =
            (Pi.single j (1 : ℤ) : Fin r → ℤ) k := by rw [← h2, h1]
        have h4 := congrArg (Int.cast : ℤ → ℚ) h3
        push_cast at h4
        simpa [Pi.single_apply] using h4
      calc ∑ m, (∑ j, x j * (A (Pi.single j 1) m : ℚ)) * (A.symm (Pi.single m 1) k : ℚ)
          = ∑ j, x j * ∑ m, (A (Pi.single j 1) m : ℚ) * (A.symm (Pi.single m 1) k : ℚ) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ j, x j * (if k = j then (1 : ℚ) else 0) := by
            exact Finset.sum_congr rfl fun j _ => congrArg (x j * ·) (hpair j k)
        _ = x k := by simp)

lemma extRat_toRat (A : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (e : Fin r → ℤ) :
    extRat A (toRat e) = toRat (A e) := by
  have hdecomp : e = ∑ j, e j • Pi.single j (1 : ℤ) := by
    funext m; simp [Finset.sum_apply, Pi.single_apply]
  funext k
  change ∑ j, (e j : ℚ) * (A (Pi.single j 1) k : ℚ) = (A e k : ℚ)
  have hAe : A e k = ∑ j, e j * A (Pi.single j 1) k := by
    conv_lhs => rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hAe]
  push_cast
  rfl

lemma extRat_prQ {A : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} {a b : Fin r → ℤ}
    (h : ∀ e, prZ a (A e) = prZ b e) (x : Fin r → ℚ) :
    prQ (toRat a) (extRat A x) = prQ (toRat b) x := by
  have hdecomp : x = ∑ j, x j • toRat (Pi.single j 1) := by
    funext m; simp [toRat, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  conv_rhs => rw [hdecomp]
  have aux : ∀ (c : Fin r → ℤ) (f : Fin r → (Fin r → ℚ)),
      prQ (toRat c) (∑ j, f j) = ∑ j, prQ (toRat c) (f j) := by
    intro c f
    simp [prQ, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [aux, aux]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, prQ_smul_right, prQ_smul_right, extRat_toRat, prQ_toRat, prQ_toRat, h]

private def gammaActionRaw {Γ : Type} [Group Γ]
    (u : Fin n → (Fin r → ℤ))
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (e : Fin r → ℤ) : Fin r → ℤ :=
  fun k => ∑ j, (hu_span e).choose j * u (τ g j) k

private lemma gammaActionRaw_spec {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (g : Γ) (e : Fin r → ℤ) (i : Fin n) :
    prZ (w (σ g i)) (gammaActionRaw u hu_span τ g e) = prZ (w i) e := by
  let c := (hu_span e).choose
  have hc : ∀ k, e k = ∑ j, c j * u j k := (hu_span e).choose_spec
  change ∑ k, w (σ g i) k * (∑ j, c j * u (τ g j) k) = ∑ k, w i k * e k
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ k, w (σ g i) k * (c j * u (τ g j) k) = c j * prZ (w (σ g i)) (u (τ g j)) := by
    simp [prZ, Finset.mul_sum]; congr 1; ext k; ring
  have h2 : ∑ k, w i k * (c j * u j k) = c j * prZ (w i) (u j) := by
    simp [prZ, Finset.mul_sum]; congr 1; ext k; ring
  rw [h1, h2, hp g i j]

/-- Construct the `Γ`-action `R : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))` characterized by
`∀ i, prZ (w (σ g i)) (R g e) = prZ (w i) e`. -/
def gammaAction {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j)) :
    Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) := by
  let raw := gammaActionRaw u hu_span τ
  have hraw : ∀ g e i, prZ (w (σ g i)) (raw g e) = prZ (w i) e :=
    gammaActionRaw_spec w u hu_span σ τ hp
  have huniq : ∀ {e₁ e₂ : Fin r → ℤ}, (∀ i, prZ (w i) e₁ = prZ (w i) e₂) → e₁ = e₂ :=
    fun h => eq_of_dg_eq hw_span h
  have huniq_g : ∀ g {e₁ e₂ : Fin r → ℤ},
      (∀ i, prZ (w (σ g i)) e₁ = prZ (w (σ g i)) e₂) → e₁ = e₂ := by
    intro g e₁ e₂ h
    apply huniq
    intro i
    have := h ((σ g).symm i)
    rwa [Equiv.apply_symm_apply] at this
  have hadd : ∀ g e₁ e₂, raw g (e₁ + e₂) = raw g e₁ + raw g e₂ := by
    intro g e₁ e₂
    apply huniq_g g
    intro i
    have hsum : ∀ a x y : Fin r → ℤ, prZ a (x + y) = prZ a x + prZ a y := by
      intro a x y; simp [prZ, mul_add, Finset.sum_add_distrib]
    rw [hraw, hsum, hsum, hraw, hraw]
  have hsmul : ∀ g (c : ℤ) e, raw g (c • e) = c • raw g e := by
    intro g c e
    apply huniq_g g
    intro i
    have hsc : ∀ (a : Fin r → ℤ) (c : ℤ) (x : Fin r → ℤ), prZ a (c • x) = c * prZ a x := by
      intro a c x; simp [prZ, Finset.mul_sum]; congr 1; ext k; ring
    rw [hraw, hsc, hsc, hraw]
  have hcomp : ∀ g h e, raw (g * h) e = raw g (raw h e) := by
    intro g h e
    apply huniq_g (g * h)
    intro i
    rw [hraw, map_mul, Equiv.Perm.mul_apply, hraw, hraw]
  have hone : ∀ e, raw 1 e = e := by
    intro e
    apply huniq
    intro i
    have := hraw 1 e i
    simpa only [map_one, Equiv.Perm.one_apply] using this
  let toEq : Γ → ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) := fun g =>
    { toFun := raw g
      invFun := raw g⁻¹
      map_add' := hadd g
      map_smul' := hsmul g
      left_inv := fun e => by rw [← hcomp, inv_mul_cancel, hone]
      right_inv := fun e => by rw [← hcomp, mul_inv_cancel, hone] }
  exact
    { toFun := toEq
      map_one' := by apply LinearEquiv.ext; intro e; exact hone e
      map_mul' := fun g h => by apply LinearEquiv.ext; intro e; exact hcomp g h e }

lemma gammaAction_spec {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (g : Γ) (e : Fin r → ℤ) (i : Fin n) :
    prZ (w (σ g i)) (gammaAction w u hw_span hu_span σ τ hp g e) = prZ (w i) e :=
  gammaActionRaw_spec w u hu_span σ τ hp g e i

lemma gammaAction_fix_iff {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (g : Γ) (e : Fin r → ℤ) :
    gammaAction w u hw_span hu_span σ τ hp g e = e ↔
      ∀ i, prZ (w (σ g i)) e = prZ (w i) e := by
  constructor
  · intro he i
    conv_lhs => rw [← he]
    exact gammaAction_spec w u hw_span hu_span σ τ hp g e i
  · intro h
    apply eq_of_dg_eq hw_span
    intro i
    obtain ⟨j, rfl⟩ := (σ g).surjective i
    exact (gammaAction_spec w u hw_span hu_span σ τ hp g e j).trans (h j).symm

/-- Rational extension of `gammaAction`. -/
def gammaActionQ {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j)) :
    Γ →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) where
  toFun g := extRat (gammaAction w u hw_span hu_span σ τ hp g)
  map_one' := by
    ext x k
    change (∑ j, x j * ((gammaAction w u hw_span hu_span σ τ hp 1 (Pi.single j 1)) k : ℚ)) = x k
    simp [Pi.single_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    have hdecomp : x = ∑ j, x j • toRat (Pi.single j 1) := by
      funext m; simp [toRat, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    simp only [map_sum, map_smul, mul_apply_eq_comp, extRat_toRat, map_mul]

lemma gammaActionQ_toRat {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (g : Γ) (e : Fin r → ℤ) :
    gammaActionQ w u hw_span hu_span σ τ hp g (toRat e) =
      toRat (gammaAction w u hw_span hu_span σ τ hp g e) :=
  extRat_toRat _ e

lemma BForm_gamma_inv {Γ : Type} [Group Γ]
    (w u : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (g : Γ) (x y : Fin r → ℚ) :
    BForm w (gammaActionQ w u hw_span hu_span σ τ hp g x)
      (gammaActionQ w u hw_span hu_span σ τ hp g y) = BForm w x y := by
  unfold BForm
  rw [← Equiv.sum_comp (σ g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := extRat_prQ (gammaAction_spec w u hw_span hu_span σ τ hp g · i) x
  have hy := extRat_prQ (gammaAction_spec w u hw_span hu_span σ τ hp g · i) y
  exact congrArg₂ (· * ·) hx hy

/-- Weyl reflections preserve `BForm`: for any `d = (a, b) ∈ D`,
`BForm w (s_d x) (s_d y) = BForm w x y`. -/
lemma BForm_refl_inv {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) {d : (Fin r → ℤ) × (Fin r → ℤ)} (hd : d ∈ D)
    (x y : Fin r → ℚ) :
    BForm w (x - prQ (toRat d.1) x • toRat d.2) (y - prQ (toRat d.1) y • toRat d.2) =
      BForm w x y := by
  obtain ⟨_, _, g, _, hg⟩ := (hG.2.2.2.2.2.2 d.1 d.2).mp hd
  have hdet : g.val.det ≠ 0 := by
    have h1 : g.val.det * g.inv.det = 1 := by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hnz : ∀ i : Fin n, g.val (π i) i ≠ 0 := by
    intro i hi
    apply hπ
    have : ∏ j : Fin n, g.val (π j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this, smul_zero]
  have hev_inj : ∀ c : Fin r → ℤ, (∀ t : Fin r → Bˣ, (∏ j, t j ^ c j) = 1) → c = 0 := by
    intro c hc
    funext j
    by_contra hcj
    have hinf : Infinite Bˣ := by
      have : Function.Injective (fun u : {b : B // b ≠ 0} => Units.mk0 u.val u.property) :=
        fun a b h => Subtype.ext (congrArg Units.val h)
      have hne0 : Infinite {b : B // b ≠ 0} := by
        have hcompl : ({(0 : B)}ᶜ : Set B).Infinite := by
          rw [Set.compl_eq_univ_sdiff]
          exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
        exact hcompl.to_subtype
      exact Infinite.of_injective _ this
    let m : ℕ := (c j).natAbs
    have hm : 0 < m := Int.natAbs_pos.mpr hcj
    have hroot : ∀ u : Bˣ, (u.val : B) ^ m = 1 := by
      intro u
      have hu := hc (Function.update 1 j u)
      have hprod : (∏ i : Fin r, (Function.update (1 : Fin r → Bˣ) j u i) ^ c i) = u ^ c j := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      rw [hprod] at hu
      rcases Int.natAbs_eq (c j) with hpos | hneg
      · rw [hpos, zpow_natCast] at hu
        have hval : (u ^ m).val = 1 := congrArg Units.val hu
        rwa [Units.val_pow_eq_pow_val] at hval
      · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hu
        have hval : (u ^ m).val = 1 := congrArg Units.val hu
        rwa [Units.val_pow_eq_pow_val] at hval
    let poly : Polynomial B := Polynomial.X ^ m - 1
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : Polynomial B => p.coeff m) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_left rfl, ite_eq_right hm.ne', sub_zero, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hfin : (poly.roots.toFinset : Set B).Finite := Finset.finite_toSet _
    have hsub : Set.range (fun u : Bˣ => (u : B)) ⊆ (poly.roots.toFinset : Set B) := by
      rintro _ ⟨u, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, hroot u, sub_self]
    have hrange_inf : (Set.range (fun u : Bˣ => (u : B))).Infinite :=
      Set.infinite_range_of_injective Units.val_injective
    exact hrange_inf (hfin.subset hsub)
  have hwt : ∀ i : Fin n, w i = w (π i) - prZ (w (π i)) d.2 • d.1 := by
    intro i
    apply sub_eq_zero.mp
    apply hev_inj
    intro t
    have hgt : g.val * Matrix.diagonal (fun k => (∏ j, t j ^ w k j).val) * g.inv =
        Matrix.diagonal (fun k => (∏ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w k j).val) :=
      hg t
    have hmul : g.val * Matrix.diagonal (fun k => (∏ j, t j ^ w k j).val) =
        Matrix.diagonal (fun k => (∏ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w k j).val) * g.val := by
      calc g.val * Matrix.diagonal (fun k => (∏ j, t j ^ w k j).val)
          = (g.val * Matrix.diagonal (fun k => (∏ j, t j ^ w k j).val) * g.inv) * g.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
        _ = _ := by rw [hgt]
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (π i) i) hmul
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have heq_val : (∏ j, t j ^ w i j).val =
        (∏ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w (π i) j).val := by
      have := mul_left_cancel₀ (hnz i) (hentry.trans (mul_comm _ _))
      exact this
    have heq_u : (∏ j, t j ^ w i j) = ∏ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w (π i) j :=
      Units.ext heq_val
    have hprod_zpow_sum : ∀ (u : Bˣ) (f : Fin r → ℤ),
        (∏ j : Fin r, u ^ f j) = u ^ (∑ j : Fin r, f j) := by
      intro u f
      have : ∀ s : Finset (Fin r), (∏ j ∈ s, u ^ f j) = u ^ (∑ j ∈ s, f j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
      exact this Finset.univ
    have hrhs : (∏ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w (π i) j) =
        ∏ j, t j ^ (w (π i) - prZ (w (π i)) d.2 • d.1) j := by
      have h1 : ∀ j, (t j / (∏ l, t l ^ d.1 l) ^ d.2 j) ^ w (π i) j =
          t j ^ w (π i) j * ((∏ l, t l ^ d.1 l) ^ (-(w (π i) j * d.2 j))) := by
        intro j
        rw [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul]
        congr 2; ring
      simp_rw [h1, Finset.prod_mul_distrib]
      rw [hprod_zpow_sum]
      have hsum : (∑ j, -(w (π i) j * d.2 j)) = -(prZ (w (π i)) d.2) := by
        simp [prZ, Finset.sum_neg_distrib]
      rw [hsum, ← Finset.prod_zpow]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_mul, ← zpow_add]
      congr 1
      change w (π i) j + d.1 j * -prZ (w (π i)) d.2 = w (π i) j - prZ (w (π i)) d.2 * d.1 j
      ring
    rw [hrhs] at heq_u
    have hdiv : (∏ j, t j ^ (w i - (w (π i) - prZ (w (π i)) d.2 • d.1)) j) = 1 := by
      calc (∏ j, t j ^ (w i - (w (π i) - prZ (w (π i)) d.2 • d.1)) j)
          = (∏ j, t j ^ w i j) * (∏ j, t j ^ (w (π i) - prZ (w (π i)) d.2 • d.1) j)⁻¹ := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
            rfl
        _ = 1 := by rw [heq_u, mul_inv_cancel]
    exact hdiv
  have hpair : ∀ (i : Fin n) (z : Fin r → ℚ),
      prQ (toRat (w (π i))) (z - prQ (toRat d.1) z • toRat d.2) = prQ (toRat (w i)) z := by
    intro i z
    rw [prQ_sub_right, prQ_smul_right, prQ_toRat, hwt i, toRat_sub, toRat_zsmul,
      prQ_sub_left, prQ_smul_left]
    ring
  unfold BForm
  rw [← Equiv.sum_comp π (fun i =>
    prQ (toRat (w i)) (x - prQ (toRat d.1) x • toRat d.2) *
    prQ (toRat (w i)) (y - prQ (toRat d.1) y • toRat d.2))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpair i x, hpair i y]

/-- Exact proportionality `2 * BForm w x d.2 = prQ d.1 x * BForm w d.2 d.2` for all `d ∈ D`. -/
lemma BForm_coroot_prop {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) {d : (Fin r → ℤ) × (Fin r → ℤ)} (hd : d ∈ D)
    (x : Fin r → ℚ) :
    2 * BForm w x (toRat d.2) = prQ (toRat d.1) x * BForm w (toRat d.2) (toRat d.2) := by
  have h2 : prQ (toRat d.1) (toRat d.2) = 2 := by
    rw [prQ_toRat]
    exact_mod_cast ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.1
  have hinv := BForm_refl_inv hG hd x (toRat d.2)
  have hsd2 : toRat d.2 - prQ (toRat d.1) (toRat d.2) • toRat d.2 = -toRat d.2 := by
    rw [h2]
    funext j; simp; ring
  rw [hsd2, BForm_neg_right, BForm_sub_left, BForm_smul_left] at hinv
  linarith

/-- Center equals the `BForm`-orthogonal complement of the coroot subspace! -/
lemma mem_VCenter_iff_BForm_orth {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) (x : Fin r → ℚ) :
    x ∈ VCenter D ↔ ∀ y ∈ VCoroot D, BForm w x y = 0 := by
  have hgen : ∀ d ∈ D, prQ (toRat d.1) x = 0 ↔ BForm w x (toRat d.2) = 0 := by
    intro d hd
    have hprop := BForm_coroot_prop hG hd x
    have hd2_ne : toRat d.2 ≠ 0 := by
      intro h0
      have h2 : prQ (toRat d.1) (toRat d.2) = 2 := by
        rw [prQ_toRat]
        exact_mod_cast ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.1
      rw [h0] at h2
      simp [prQ] at h2
    have hBpos : 0 < BForm w (toRat d.2) (toRat d.2) := BForm_self_pos w hG.2.2.2.1 hd2_ne
    constructor
    · intro h0; rw [h0, zero_mul] at hprop; linarith
    · intro h0
      rw [h0, mul_zero] at hprop
      exact (mul_eq_zero.mp hprop.symm).resolve_right (ne_of_gt hBpos)
  constructor
  · intro hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb
      obtain ⟨d, hd, rfl⟩ := hb
      exact (hgen d hd).mp (hx d hd)
    · simp [BForm, prQ]
    · intro u v _ _ hu hv; rw [BForm_add_right, hu, hv, add_zero]
    · intro c u _ hu; rw [BForm_smul_right, hu, mul_zero]
  · intro hx d hd
    refine (hgen d hd).mpr (hx (toRat d.2) ?_)
    exact Submodule.subset_span ⟨d.2, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd), rfl⟩

private def bformDualMap (w : Fin n → (Fin r → ℤ)) (V : Submodule ℚ (Fin r → ℚ)) :
    (Fin r → ℚ) →ₗ[ℚ] Module.Dual ℚ V where
  toFun x :=
    { toFun := fun y => BForm w x y.val
      map_add' := fun y₁ y₂ => BForm_add_right w x y₁.val y₂.val
      map_smul' := fun c y => by simp [BForm_smul_right] }
  map_add' x₁ x₂ := by ext y; exact BForm_add_left w x₁ x₂ y.val
  map_smul' c x := by ext y; simp [BForm_smul_left]

private lemma bformDualRes_bijective (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (V : Submodule ℚ (Fin r → ℚ)) :
    Function.Bijective ((bformDualMap w V).comp V.subtype) := by
  have hB_inj : Function.Injective ((bformDualMap w V).comp V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : BForm w u.val u.val = 0 := congrArg (fun f : Module.Dual ℚ V => f u) hu
    exact Subtype.ext ((BForm_self_eq_zero_iff w hw_span u.val).mp h0)
  refine ⟨hB_inj, ?_⟩
  have hfin : Module.finrank ℚ V = Module.finrank ℚ (Module.Dual ℚ V) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hB_inj

/-- The orthogonal projection `projCoroot : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ)` onto `VCoroot D`
with respect to `BForm w`. -/
def projCoroot (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  (VCoroot D).subtype.comp
    ((LinearEquiv.ofBijective _ (bformDualRes_bijective w hw_span (VCoroot D))).symm.toLinearMap.comp
      (bformDualMap w (VCoroot D)))

lemma projCoroot_mem (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x : Fin r → ℚ) :
    projCoroot w hw_span D x ∈ VCoroot D :=
  Submodule.coe_mem _

lemma projCoroot_BForm (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x : Fin r → ℚ)
    {y : Fin r → ℚ} (hy : y ∈ VCoroot D) :
    BForm w (projCoroot w hw_span D x) y = BForm w x y := by
  let B_eq := LinearEquiv.ofBijective _ (bformDualRes_bijective w hw_span (VCoroot D))
  exact congrArg (fun f : Module.Dual ℚ (VCoroot D) => f ⟨y, hy⟩)
    (B_eq.apply_symm_apply (bformDualMap w (VCoroot D) x))

/-- The orthogonal projection `P_Z : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ)` onto `VCenter D`
with kernel `VCoroot D`. -/
def projCenter (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  LinearMap.id - projCoroot w hw_span D

lemma projCenter_sub_mem_coroot (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x : Fin r → ℚ) :
    x - projCenter w hw_span D x ∈ VCoroot D := by
  have h : x - projCenter w hw_span D x = projCoroot w hw_span D x := by
    simp [projCenter]
  rw [h]
  exact projCoroot_mem w hw_span D x

lemma projCenter_mem_center {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) (x : Fin r → ℚ) :
    projCenter w hG.2.2.2.1 D x ∈ VCenter D := by
  rw [mem_VCenter_iff_BForm_orth hG]
  intro y hy
  change BForm w (x - projCoroot w hG.2.2.2.1 D x) y = 0
  rw [BForm_sub_left, projCoroot_BForm w hG.2.2.2.1 D x hy, sub_self]

lemma projCenter_eq_zero_of_mem_coroot (w : Fin n → (Fin r → ℤ))
    (hw_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) {x : Fin r → ℚ} (hx : x ∈ VCoroot D) :
    projCenter w hw_span D x = 0 := by
  have horth : ∀ y ∈ VCoroot D, BForm w (projCenter w hw_span D x) y = 0 := by
    intro y hy
    change BForm w (x - projCoroot w hw_span D x) y = 0
    rw [BForm_sub_left, projCoroot_BForm w hw_span D x hy, sub_self]
  have hmem : projCenter w hw_span D x ∈ VCoroot D := by
    change x - projCoroot w hw_span D x ∈ VCoroot D
    exact Submodule.sub_mem _ hx (projCoroot_mem w hw_span D x)
  exact (BForm_self_eq_zero_iff w hw_span _).mp (horth _ hmem)

lemma projCenter_eq_self_of_mem_center {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) {x : Fin r → ℚ} (hx : x ∈ VCenter D) :
    projCenter w hG.2.2.2.1 D x = x := by
  have h0 : projCoroot w hG.2.2.2.1 D x = 0 := by
    apply (BForm_self_eq_zero_iff w hG.2.2.2.1 _).mp
    rw [projCoroot_BForm w hG.2.2.2.1 D x (projCoroot_mem w hG.2.2.2.1 D x)]
    exact (mem_VCenter_iff_BForm_orth hG x).mp hx _ (projCoroot_mem w hG.2.2.2.1 D x)
  simp [projCenter, h0]

lemma projCenter_idem {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) (x : Fin r → ℚ) :
    projCenter w hG.2.2.2.1 D (projCenter w hG.2.2.2.1 D x) =
      projCenter w hG.2.2.2.1 D x :=
  projCenter_eq_self_of_mem_center hG (projCenter_mem_center hG x)

lemma VCoroot_inf_VCenter_eq_bot {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D) {x : Fin r → ℚ}
    (hc : x ∈ VCoroot D) (hz : x ∈ VCenter D) : x = 0 := by
  exact (BForm_self_eq_zero_iff w hG.2.2.2.1 x).mp
    ((mem_VCenter_iff_BForm_orth hG x).mp hz x hc)

/-- Any `BForm`-isometry `T : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)` whose inverse preserves `VCenter D`
preserves `VCoroot D`. -/
lemma maps_VCoroot_of_isometry_center {B : Type} [Field B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D)
    (T : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))
    (hiso : ∀ x y, BForm w (T x) (T y) = BForm w x y)
    (hcenter_inv : ∀ z ∈ VCenter D, T.symm z ∈ VCenter D)
    {c : Fin r → ℚ} (hc : c ∈ VCoroot D) :
    T c ∈ VCoroot D := by
  let z' := projCenter w hG.2.2.2.1 D (T c)
  let c' := T c - z'
  have hz' : z' ∈ VCenter D := projCenter_mem_center hG (T c)
  have hc' : c' ∈ VCoroot D := projCenter_sub_mem_coroot w hG.2.2.2.1 D (T c)
  have hB : BForm w z' z' = 0 := by
    have h1 : BForm w (T c) z' = BForm w c' z' + BForm w z' z' := by
      have : T c = c' + z' := by simp [c']
      rw [this, BForm_add_left]
    have h2 : BForm w c' z' = 0 := by
      rw [BForm_symm]
      exact (mem_VCenter_iff_BForm_orth hG z').mp hz' c' hc'
    have h3 : BForm w (T c) z' = 0 := by
      have : BForm w (T c) z' = BForm w (T c) (T (T.symm z')) := by rw [T.apply_symm_apply]
      rw [this, hiso, BForm_symm]
      exact (mem_VCenter_iff_BForm_orth hG (T.symm z')).mp (hcenter_inv z' hz') c hc
    linarith
  have hz0 : z' = 0 := (BForm_self_eq_zero_iff w hG.2.2.2.1 z').mp hB
  have hTc : T c = c' := by simp [c', hz0]
  rw [hTc]
  exact hc'

/-- For any `g : Γ`, `gammaActionQ g` preserves `VCenter D` (using `SatakeData.pin_rot_lie`
and `hG.root_of_entry`). -/
lemma gammaActionQ_maps_VCenter {Γ B : Type} [Group Γ] [Field B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w u : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (hs : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (g : Γ) {z : Fin r → ℚ} (hz : z ∈ VCenter D) :
    gammaActionQ w u hG.2.2.2.1 hu_span σ τ hp g z ∈ VCenter D := by
  have hrot : ∀ x ∈ G, ∃ y ∈ G, y.val = SatakeLeading.rot (σ g) x.val := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hs g⁻¹ x hx
    refine ⟨y, hy, ?_⟩
    ext i j
    have := he (σ g i) (σ g j)
    simpa [SatakeLeading.rot, map_inv] using this
  intro d hd
  obtain ⟨⟨h0, t, ht⟩, _, _⟩ := (hG.2.2.2.2.2.2 d.1 d.2).mp hd
  have hl := SatakeData.pin_rot_lie (σ g) hrot ht
  obtain ⟨i, j, hij⟩ : ∃ i j, t i j ≠ 0 := by
    by_contra! hzero
    exact ht.1 (Matrix.ext hzero)
  have hne : i ≠ j := by
    intro he
    have := ht.2.1 i j hij
    rw [he, sub_self] at this
    exact h0 this.symm
  have hnz : SatakeLeading.rot (σ g) t ((σ g).symm i) ((σ g).symm j) ≠ 0 := by
    simpa [SatakeLeading.rot] using hij
  obtain ⟨b, hb⟩ := hG.root_of_entry hl ((σ g).symm.injective.ne hne) hnz
  have hpr : ∀ e : Fin r → ℤ,
      prZ d.1 (gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e) =
        prZ (w ((σ g).symm i) - w ((σ g).symm j)) e := by
    intro e
    have hd1 : d.1 = w i - w j := (ht.2.1 i j hij).symm
    rw [hd1]
    have hsub : ∀ a₁ a₂ x : Fin r → ℤ, prZ (a₁ - a₂) x = prZ a₁ x - prZ a₂ x := by
      intro a₁ a₂ x; simp [prZ, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hsub]
    have hi' := gammaAction_spec w u hG.2.2.2.1 hu_span σ τ hp g e ((σ g).symm i)
    have hj' := gammaAction_spec w u hG.2.2.2.1 hu_span σ τ hp g e ((σ g).symm j)
    rw [Equiv.apply_symm_apply] at hi' hj'
    rw [hi', hj']
  change prQ (toRat d.1) (extRat (gammaAction w u hG.2.2.2.1 hu_span σ τ hp g) z) = 0
  rw [extRat_prQ hpr z]
  exact hz (w ((σ g).symm i) - w ((σ g).symm j), b) hb

/-- `projCenter` commutes with the `Γ`-action `gammaActionQ`. -/
theorem projCenter_comm_gamma {Γ B : Type} [Group Γ] [Field B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w u : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (hs : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (g : Γ) (x : Fin r → ℚ) :
    projCenter w hG.2.2.2.1 D (gammaActionQ w u hG.2.2.2.1 hu_span σ τ hp g x) =
      gammaActionQ w u hG.2.2.2.1 hu_span σ τ hp g (projCenter w hG.2.2.2.1 D x) := by
  let Rq := gammaActionQ w u hG.2.2.2.1 hu_span σ τ hp
  let z := projCenter w hG.2.2.2.1 D x
  let c := x - z
  have hz : z ∈ VCenter D := projCenter_mem_center hG x
  have hc : c ∈ VCoroot D := projCenter_sub_mem_coroot w hG.2.2.2.1 D x
  have hRz : Rq g z ∈ VCenter D := gammaActionQ_maps_VCenter hG hu_span σ τ hp hs g hz
  have hRc : Rq g c ∈ VCoroot D := by
    refine maps_VCoroot_of_isometry_center hG (Rq g)
      (BForm_gamma_inv w u hG.2.2.2.1 hu_span σ τ hp g) ?_ hc
    intro y hy
    have hsymm : (Rq g).symm y = Rq g⁻¹ y := by
      apply (Rq g).injective
      rw [LinearEquiv.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hsymm]
    exact gammaActionQ_maps_VCenter hG hu_span σ τ hp hs g⁻¹ hy
  have hx : x = c + z := by simp [c]
  conv_lhs => rw [hx, map_add, map_add]
  rw [projCenter_eq_zero_of_mem_coroot w hG.2.2.2.1 D hRc,
    projCenter_eq_self_of_mem_center hG hRz, zero_add]

/-- Bounded-denominator `Γ`-equivariant integral decomposition of `X` into coroot and central parts. -/
theorem orth_split_coroot_center {Γ B : Type} [Group Γ] [Field B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {w u : Fin n → (Fin r → ℤ)} {D : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    (hG : SatakeData.model G w D)
    (hu_span : ∀ a : Fin r → ℤ, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * u i j)
    (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g : Γ, ∀ i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (hs : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) :
    ∃ M : ℕ, 0 < M ∧ ∀ e : Fin r → ℤ, ∃ (e_c e_z : Fin r → ℤ),
      M • e = e_c + e_z ∧
      (∀ d ∈ D, prZ d.1 e_z = 0) ∧
      toRat e_c ∈ VCoroot D ∧
      (∀ g : Γ, gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e = e →
        gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e_c = e_c ∧
        gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e_z = e_z) := by
  let P := projCenter w hG.2.2.2.1 D
  let M : ℕ := ∏ j : Fin r, ∏ k : Fin r, (P (Pi.single j 1) k).den
  have hM_pos : 0 < M := Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => Rat.den_pos _
  refine ⟨M, hM_pos, fun e => ?_⟩
  have hdvd : ∀ j k : Fin r, (P (Pi.single j 1) k).den ∣ M := by
    intro j k
    have h1 : (P (Pi.single j 1) k).den ∣ ∏ k' : Fin r, (P (Pi.single j 1) k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have h2 : (∏ k' : Fin r, (P (Pi.single j 1) k').den) ∣ M :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact dvd_trans h1 h2
  let e_z : Fin r → ℤ := fun k =>
    ∑ j : Fin r, e j * (((M / (P (Pi.single j 1) k).den : ℕ) : ℤ) * (P (Pi.single j 1) k).num)
  have hez_rat : toRat e_z = (M : ℚ) • P (toRat e) := by
    have hdecomp : toRat e = ∑ j : Fin r, (e j : ℚ) • Pi.single j (1 : ℚ) := by
      funext m; simp [toRat, Finset.sum_apply, Pi.single_apply]
    funext k
    change (e_z k : ℚ) = (M : ℚ) * (P (toRat e) k)
    rw [hdecomp, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, e_z,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul_den : ((M / (P (Pi.single j 1) k).den : ℕ) : ℚ) *
        ((P (Pi.single j 1) k).num : ℚ) = (M : ℚ) * P (Pi.single j 1) k := by
      set q := P (Pi.single j 1) k
      have hdiv : (M / q.den) * q.den = M := Nat.div_mul_cancel (hdvd j k)
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
      have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
        symm
        calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
          _ = (q.num : ℚ) := div_mul_cancel₀ _ hden_ne
      rw [hq]
      calc ((M / q.den : ℕ) : ℚ) * (q * (q.den : ℚ))
          = q * (((M / q.den) * q.den : ℕ) : ℚ) := by rw [Nat.cast_mul]; ring
        _ = (M : ℚ) * q := by rw [hdiv]; ring
    rw [hmul_den]; ring
  let e_c : Fin r → ℤ := M • e - e_z
  refine ⟨e_c, e_z, (sub_add_cancel _ _).symm, ?_, ?_, ?_⟩
  · intro d hd
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, ← prQ_toRat, hez_rat, prQ_smul_right,
      projCenter_mem_center hG (toRat e) d hd, mul_zero]
  · have hec_rat : toRat e_c = (M : ℚ) • (toRat e - P (toRat e)) := by
      rw [show e_c = M • e - e_z from rfl, toRat_sub, toRat_nsmul, hez_rat, smul_sub]
    rw [hec_rat]
    exact Submodule.smul_mem _ _ (projCenter_sub_mem_coroot w hG.2.2.2.1 D (toRat e))
  · intro g hge
    have hRz : gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e_z = e_z := by
      apply toRat_injective
      rw [← gammaActionQ_toRat, hez_rat, map_smul,
        ← projCenter_comm_gamma hG hu_span σ τ hp hs g (toRat e),
        gammaActionQ_toRat, hge]
    have hRc : gammaAction w u hG.2.2.2.1 hu_span σ τ hp g e_c = e_c := by
      show gammaAction w u hG.2.2.2.1 hu_span σ τ hp g (M • e - e_z) = M • e - e_z
      rw [map_sub, map_nsmul, hge, hRz]
    exact ⟨hRc, hRz⟩

end OrthSplit

/-! ### Part 3: Local Coroot Vanishing (`delta_coroot_eq_one`) -/

section CorootVanishing

open SatakeData SatakeData.Frozen SatakeData.Reverse LiuWeyl LiuWeyl.WY

/-- The descent locus with trivial 1-cocycle `fun _ => 1` coincides with `SatakeData.locus`. -/
lemma lc_one_eq_locus {F : Type} [Field F] {n : ℕ}
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (V : ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n)) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let E := V.valuation.Completion
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let tw := fun (a : G) (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      a.val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep := fun x : Matrix (Fin n) (Fin n) B => ∀ i j, IsSeparable F (x i j)
    let ds := fun (e : Γ → G) x => sep x ∧ ∀ g, tw (e g) g x = x
    closure {a : Matrix (Fin n) (Fin n) E | ∃ b, ds (fun _ => 1) b ∧ ∀ i j, a i j = inc (b i j)} =
      SatakeData.Frozen.locus V σ := by
  dsimp only
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, ⟨hsep, htw⟩, hab⟩
    refine ⟨b, ⟨hsep, ?_⟩, ?_⟩
    · intro g i j
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (AlgebraicClosure F) => M (σ g i) (σ g j))
        (htw g)
      simp only [OneMemClass.coe_one, Units.val_one, Units.inv_eq_val_inv, inv_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.of_apply, map_inv, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply] at h1
      exact h1.symm
    · intro i j
      exact hab i j
  · rintro ⟨b, ⟨hsep, htw⟩, hab⟩
    refine ⟨b, ⟨hsep, ?_⟩, ?_⟩
    · intro g
      simp only [OneMemClass.coe_one, Units.val_one, Units.inv_eq_val_inv, inv_one,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.of_apply, map_inv, Equiv.Perm.inv_def]
      have h1 := (htw g ((σ g).symm i) ((σ g).symm j)).symm
      simpa only [Equiv.apply_symm_apply] using h1
    · intro i j
      exact hab i j

set_option maxHeartbeats 3000000 in
/-- Dominant Cartan decomposition: identical to `InnerFlag.geom_cartan`, but also exposes
`Dom D h i.val` for the chosen double-coset representative `i : Index w P.σ`. -/
private lemma geom_cartan_dom {K B E k : Type} [Field K] [Field B] [Field E] [Field k]
    [IsAlgClosed K] [IsAlgClosed B] [IsAlgClosed k]
    {n r : ℕ} {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {τ : Equiv.Perm (Fin n)} {h : Lattice r}
    (P : PlaceData K E n)
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m) (hfq : ∀ x, P.f x = x ^ (p ^ m))
    (α : K →+* B) (j : B →+* E)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hW : ∀ z, W (PowerSeries.C z) = P.ρ z)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hAO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (hp : ∀ i j, pairing (w (P.σ i)) (u (τ j)) = pairing (w i) (u j))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (t : P.Fˣ) (ht : W PowerSeries.X = t.val.val) (ht' : t.inv.val ∉ P.O)
    (x : P.H) :
    ∃ i : Index w P.σ, Dom D h i.val ∧ x ∈ DoubleCoset.doubleCoset
      (P.torEl (P.diagonals hG hS j) t i) P.C P.C := by
  obtain ⟨hx, hxa, hxf⟩ := (P.local_mem _).mp x.property
  have hg := InnerFlag.geom_gauss P α j W hi hW hA O ho hAO hG hS hr hx hxa
  obtain ⟨a, g, l, ha, hg, hl, he⟩ :=
    InnerFlag.geom_dom P α j hW hA hG hS hL h (upUnit P.F t) ht hg
  have htinv : (upUnit P.F t).val⁻¹ ∉ P.O := by
    change ((t⁻¹).val.val) ∉ P.O at ht'
    rw [Units.val_inv_eq_inv_val, Subfield.coe_inv] at ht'
    exact ht'
  obtain ⟨ha', hd⟩ := cartan_stable P α W hi hwg hA hAO O ho hG hL hS hs hp hr hf
    (upUnit P.F t) ht htinv hxf ha hg hl he
  let d := element P.F w a t
  let G₀ := G.comap (ICv.mp α)
  have hk (z) : z ∈ G₀ ↔ ICv.good P.S z :=
    (hS _).trans (reflect_good α α.injective z)
  have hirr := InnerFlag.irred_ks α hS hk hG.irreducible
  have hw := InnerFlag.co_ks α hS hk hG a
  have hst := InnerFlag.cFrob P hk
  have hh := levi_lang hirr (InnerFlag.closed_of_good hk) hk hw ha' P.f p m hq hfq hst
  have hdval : d.val = Matrix.diagonal (fun i => t.val.val ^ grade w a i) := by
    change Matrix.diagonal (fun i => (upUnit P.F t ^ grade w a i).val) = _
    simp only [element_exp, element_pow]
  have hdg : ICv.good P.S d := hG.diagUnit_good _ hS j a _
  obtain ⟨d', hd', hx'⟩ := InnerFlag.geom_fix P W hAO hwg x hg hl he hd
    (fun z hz hz' => cartan_lang G₀ hk (InnerFlag.closed_of_good hk) (grade w a) hw P.σ ha'
      P.f hq hfq hst W hi P.g hwg
      (fun b hb => (P.good _).mp (P.stable _ ((P.good _).mpr hb)))
      t.val.val ht d hdval hdg hz hz' hh)
  let i : Index w P.σ := ⟨a, ha'⟩
  have he' : d' = P.torEl (P.diagonals hG hS j) t i := Subtype.ext hd'
  exact ⟨i, ha, he' ▸ hx'⟩

/-- Every element of the relative Weyl group `weyl hG σ f` preserves `VCoroot D`. -/
private lemma weyl_maps_VCoroot {B : Type} [Field B] [IsAlgClosed B]
    {n r : ℕ} {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {σ : Equiv.Perm (Fin n)} {f : B →+* B}
    (hG : model G w D) (p : weyl hG σ f) (i : Index w σ)
    (hi : toRat i.val ∈ VCoroot D) :
    toRat (p.val i).val ∈ VCoroot D := by
  obtain ⟨y, hy, hyn, _, A, hA, he⟩ := (show Represents _ _ _ _ p.val from p.property)
  rw [he i, ← extRat_toRat A i.val]
  obtain ⟨π, hπ⟩ := WY.nz_perm y.val ((SatakeData.group G).det (SatakeData.mats_mem hy))
  have hiso : ∀ x₁ x₂ : Fin r → ℚ, BForm w (extRat A x₁) (extRat A x₂) = BForm w x₁ x₂ := by
    intro x₁ x₂
    unfold BForm
    have hpair : ∀ k x, prQ (toRat (w k)) (extRat A x) = prQ (toRat (w (π k))) x := by
      intro k x
      exact extRat_prQ (fun e => hA e k (π k) (hπ k)) x
    simp_rw [hpair]
    exact Equiv.sum_comp π (fun k => prQ (toRat (w k)) x₁ * prQ (toRat (w k)) x₂)
  obtain ⟨s, hs⟩ := hG.root_permutation hy hyn hA
  have hcenter_inv : ∀ z ∈ VCenter D, (extRat A).symm z ∈ VCenter D := by
    intro z hz d hd
    have hsymm : (extRat A).symm = extRat A.symm := by
      apply LinearEquiv.ext; intro x; rfl
    rw [hsymm]
    have hpr : ∀ e : Fin r → ℤ, prZ d.1 (A.symm e) = prZ (s ⟨d, hd⟩).val.1 e := by
      intro e
      have := hs ⟨d, hd⟩ (A.symm e)
      rw [A.apply_symm_apply] at this
      exact this.symm
    rw [extRat_prQ hpr z]
    exact hz (s ⟨d, hd⟩).val (s ⟨d, hd⟩).property
  exact maps_VCoroot_of_isometry_center hG (extRat A) hiso hcenter_inv hi

set_option maxHeartbeats 6000000 in
/-- Local coroot vanishing: at any quasi-split unramified place `v` with Frobenius `g`,
any homomorphism `δ_v : H →* Multiplicative (Fin m → ℤ)` trivial on `K` vanishes on any
`g`-fixed diagonal element `b : H` whose cocharacter `e` lies in `VCoroot D`. -/
theorem delta_coroot_eq_one
    (p n r : ℕ) [Fact p.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k] [IsAlgClosed k]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w u : Fin n → (Fin r → ℤ)) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (h : Fin r → ℤ)
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    (σ τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hG : ∀ g, g ∈ G ↔ ICv.good S g)
    (hMG : SatakeData.model G w D)
    (hML : SatakeData.model L u (D.image Prod.swap))
    (hreg : ∀ d ∈ D, prZ d.1 h ≠ 0)
    (hopen : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hfix : ∀ g i, prZ (w (σ g i)) h = prZ (w i) h)
    (hs : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hp : ∀ g i j, prZ (w (σ g i)) (u (τ g j)) = prZ (w i) (u j))
    (hvv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hi : ∀ a ∈ V.inertiaSubgroup F, σ a.val = 1)
    (H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (K : Subgroup H)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ SatakeData.Frozen.locus V σ)
    (hK : ∀ x : H, x ∈ K ↔ ∀ i j,
      x.val.val i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring ∧
      x.val.inv i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring)
    (g : V.decompositionSubgroup F)
    (hfr : ∀ x : V,
      V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1)
    (t : V.valuation.Completion)
    (ht :
      let base := closure (Set.range fun x : F =>
        (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion))
      let O := (Valued.v (R := V.valuation.Completion)).valuationSubring
      t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) ↔ ∃ y ∈ base, y ∈ O ∧ x = t * y)
    {m : ℕ} (δ_v : H →* Multiplicative (Fin m → ℤ))
    (hδK : ∀ x ∈ K, δ_v x = 1)
    {e : Fin r → ℤ}
    (he_fix : ∀ i, prZ (w (σ g.val i)) e = prZ (w i) e)
    (he_cor : toRat e ∈ VCoroot D)
    {b : H}
    (hb : b.val.val = Matrix.diagonal fun i => t ^ prZ (w i) e) :
    δ_v b = 1 := by
  let : IsDiscreteValuationRing v.val := v.property
  let : Finite (IsLocalRing.ResidueField v.val) :=
    ResearchSupport.Defs.Ramanujan.C3.FrobWork.residue_finite F (ZMod p) v
  let : CharP F p :=
    CharP.of_ringHom_of_ne_zero
      ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))))
      p (Fact.out : p.Prime).ne_zero
  -- Step 1: Build local PlaceData using `g⁻¹` (the arithmetic Frobenius) via `descentProof`.
  let δFrob : V.decompositionSubgroup F := g⁻¹
  obtain ⟨d_deg, α, W, θ, hcard, hq_pm, hcst, hact, hinj, hfld, hint, hlocal⟩ :=
    SatakeData.Frozen.descentProof p F v.val V n S G σ δFrob H
      hvv hopen hG hs hi hfr hH
  let q := Nat.card (IsLocalRing.ResidueField v.val)
  have hq : 1 < q := lt_of_lt_of_eq hq_pm hcard.symm
  let j := incl V
  let f := iterateFrobenius (AC (ZMod p)) p d_deg
  let fB := iterateFrobenius (AC F) p d_deg
  have hfrob (z : AC F) : fB z = z ^ q := by
    rw [show fB = iterateFrobenius (AC F) p d_deg from rfl, iterateFrobenius_def, ← hcard]
  have kfrob (z : AC (ZMod p)) : f z = z ^ q := by
    rw [show f = iterateFrobenius (AC (ZMod p)) p d_deg from rfl, iterateFrobenius_def, ← hcard]
  have hα_frob (z : AC (ZMod p)) : fB (α z) = α (f z) := by
    rw [hfrob, kfrob, map_pow]
  let := j.toAlgebra
  obtain ⟨Q, hQ⟩ := ICv.groupE j S G hG
  obtain ⟨hmin, hmax⟩ := lang_ring W (j.comp α) θ f q hq kfrob hcst hact hinj
  have cst : ∀ c, θ (j.comp α c) = (j.comp α) (f c) := by
    intro c
    rw [RingHom.comp_apply, ← hcst, hact, PowerSeries.map_C, hcst]; rfl
  let P : PlaceData (AC (ZMod p)) (Space V) n :=
    { ρ := j.comp α, f := f, g := θ, σ := σ δFrob.val, const := cst
      A := (Subfield.closure (Set.range W)).toSubring
      O := (integers V).toSubring
      F := fieldBase V
      fixed := hfld, fieldLang := hmax, ringLang := hint.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he => (hQ _).mpr (twist_good S hG j (σ δFrob.val) (hs δFrob.val) θ x ((hQ _).mp he))
      H := H, C := K, local_mem := hlocal, compact_mem := hK }
  have hcbase : (fieldBase V : Set (Space V)) = closure (Set.range (embed V)) := rfl
  let T₀ := W PowerSeries.X
  have hT : T₀ ∈ fieldBase V := by
    apply (hfld _).mpr
    refine ⟨Subfield.subset_closure (Set.mem_range_self _), ?_⟩
    exact (hact _).trans (congrArg W (PowerSeries.map_X _))
  obtain ⟨hTn, hTi⟩ := InnerFlag.is_unif (integers V) W hinj hint
    (F := fieldBase V) (fun x hx => ((hfld _).mp hx).1) hT
  let t₀ := asUnit (fieldBase V) hT hTn
  obtain ⟨htd, hpu₀, _⟩ := ground_facts v.val (embed V) (embed_mem v.val V hvv)
    (fieldBase V) hcbase T₀ hT hTn hTi
  have hti₀ : t₀.inv.val ∉ P.O := parameter_inv hpu₀
  have hd : P.Diagonals w := P.diagonals hMG hG j
  -- Step 2: Reduce from the arbitrary uniformizer `t` to `t₀` using `K`-invariance of `δ_v`.
  have he_stab : StableDegree w P.σ e := by
    intro i
    change prZ (w (σ g⁻¹.val i)) e = prZ (w i) e
    have h1 := (he_fix (σ g⁻¹.val i)).symm
    have h2 : σ g.val (σ g⁻¹.val i) = i := by
      rw [← Equiv.Perm.mul_apply, ← map_mul]
      change σ (g * g⁻¹).val i = i
      rw [mul_inv_cancel]; simp
    rwa [h2] at h1
  let eIdx : Index w P.σ := ⟨e, he_stab⟩
  have ht_mem : t ∈ fieldBase V := ht.1
  have ht_ne : t ≠ 0 := ht.2.1
  let t_u := asUnit (fieldBase V) ht_mem ht_ne
  obtain ⟨_, hpu_t, _⟩ := ground_facts v.val (embed V) (embed_mem v.val V hvv)
    (fieldBase V) hcbase t ht_mem ht_ne ht.2.2
  have hu_int : IntUnit P.O (t₀⁻¹ * t_u) := InnerFlag.param_int P hpu₀ hpu_t
  have hk_mem : P.torEl hd (t₀⁻¹ * t_u) eIdx ∈ K := P.compact_tor hd hu_int eIdx
  have hb_eq : b = P.torEl hd t₀ eIdx * P.torEl hd (t₀⁻¹ * t_u) eIdx := by
    apply Subtype.ext
    apply Units.ext
    rw [hb]
    change Matrix.diagonal (fun i => t ^ prZ (w i) e) =
      (P.torEl hd t₀ eIdx).val.val * (P.torEl hd (t₀⁻¹ * t_u) eIdx).val.val
    change Matrix.diagonal (fun i => t ^ prZ (w i) e) =
      Matrix.diagonal (fun i => (upUnit P.F t₀ ^ grade w e i).val) *
      Matrix.diagonal (fun i => (upUnit P.F (t₀⁻¹ * t_u) ^ grade w e i).val)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [element_exp, element_exp, ← Subfield.coe_mul, ← Units.val_mul, ← mul_zpow,
      mul_inv_cancel_left, element_pow]
    rfl
  suffices hmain : δ_v (P.torEl hd t₀ eIdx) = 1 by
    rw [hb_eq, map_mul, hmain, hδK _ hk_mem, mul_one]
  -- Step 3: Average `eIdx` over the finite relative Weyl group `W_rel := weyl hMG P.σ fB`.
  let : Finite (weyl hMG P.σ fB) := weyl_finite hMG P.σ fB
  let : Fintype (weyl hMG P.σ fB) := Fintype.ofFinite (weyl hMG P.σ fB)
  have htor_mul : ∀ (i₁ i₂ : Index w P.σ) (hsum : StableDegree w P.σ (i₁.val + i₂.val)),
      P.torEl hd t₀ ⟨i₁.val + i₂.val, hsum⟩ = P.torEl hd t₀ i₁ * P.torEl hd t₀ i₂ := by
    intro i₁ i₂ hsum
    apply Subtype.ext
    apply Units.ext
    change Matrix.diagonal (fun k => (upUnit P.F t₀ ^ SatakeData.grade w (i₁.val + i₂.val) k).val) =
      Matrix.diagonal (fun k => (upUnit P.F t₀ ^ SatakeData.grade w i₁.val k).val) *
      Matrix.diagonal (fun k => (upUnit P.F t₀ ^ SatakeData.grade w i₂.val k).val)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    have hgr : SatakeData.grade w (i₁.val + i₂.val) k =
        SatakeData.grade w i₁.val k + SatakeData.grade w i₂.val k := by
      simp [SatakeData.grade, SatakeData.pairing, mul_add, Finset.sum_add_distrib]
    rw [hgr, zpow_add, Units.val_mul]
  have htor_zero : ∀ (h0 : StableDegree w P.σ 0), P.torEl hd t₀ ⟨0, h0⟩ = 1 := by
    intro h0
    apply Subtype.ext
    apply Units.ext
    change Matrix.diagonal (fun k => (upUnit P.F t₀ ^ SatakeData.grade w 0 k).val) = 1
    have hgr : ∀ k, SatakeData.grade w (0 : Lattice r) k = 0 := fun k => by
      simp [SatakeData.grade, SatakeData.pairing]
    simp [hgr]
  -- `δ_v ∘ torEl` is invariant under `weyl hMG P.σ fB` by `Spherical.wact_same`.
  have hδ_weyl : ∀ (p_w : weyl hMG P.σ fB) (i : Index w P.σ),
      δ_v (P.torEl hd t₀ (p_w.val i)) = δ_v (P.torEl hd t₀ i) := by
    intro p_w i
    let xi : Spherical.Xi w P.σ := Multiplicative.ofAdd i
    have hsame := Spherical.wact_same P hMG hG α j rfl fB hq hfrob kfrob hd t₀ p_w xi
    obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := DoubleCoset.eq.mp hsame
    have heq' : P.torEl hd t₀ i = c₁ * P.torEl hd t₀ (p_w.val i) * c₂ := heq
    rw [heq', map_mul, map_mul, hδK c₁ hc₁, hδK c₂ hc₂, one_mul, mul_one]
  -- Define the `W_rel`-average `e_avg := ∑ p_w, (p_w.val eIdx).val`.
  let e_avg : Lattice r := ∑ p_w : weyl hMG P.σ fB, (p_w.val eIdx).val
  have he_avg_stab : StableDegree w P.σ e_avg := by
    intro k
    simp only [SatakeData.grade, SatakeData.pairing, e_avg, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p_w _ => (p_w.val eIdx).property k
  let eAvgIdx : Index w P.σ := ⟨e_avg, he_avg_stab⟩
  -- Show `δ_v (torEl eAvgIdx) = (δ_v (torEl eIdx)) ^ |W_rel|`.
  have hδ_sum : ∀ s : Finset (weyl hMG P.σ fB),
      ∀ hs_stab : StableDegree w P.σ (∑ p_w ∈ s, (p_w.val eIdx).val),
        δ_v (P.torEl hd t₀ ⟨∑ p_w ∈ s, (p_w.val eIdx).val, hs_stab⟩) =
          ∏ p_w ∈ s, δ_v (P.torEl hd t₀ (p_w.val eIdx)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hs_stab
      simp only [Finset.sum_empty, Finset.prod_empty]
      rw [htor_zero, map_one]
    | insert a s ha ih =>
      intro hs_stab
      have hs_sub : StableDegree w P.σ (∑ p_w ∈ s, (p_w.val eIdx).val) := by
        intro k
        simp only [SatakeData.grade, SatakeData.pairing, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p_w _ => (p_w.val eIdx).property k
      have hsum_eq : (∑ p_w ∈ insert a s, (p_w.val eIdx).val) =
          (a.val eIdx).val + ∑ p_w ∈ s, (p_w.val eIdx).val :=
        Finset.sum_insert ha
      have hsub_eq : (⟨∑ p_w ∈ insert a s, (p_w.val eIdx).val, hs_stab⟩ : Index w P.σ) =
          ⟨(a.val eIdx).val + ∑ p_w ∈ s, (p_w.val eIdx).val, hsum_eq ▸ hs_stab⟩ :=
        Subtype.ext hsum_eq
      rw [hsub_eq, htor_mul (a.val eIdx) ⟨∑ p_w ∈ s, (p_w.val eIdx).val, hs_sub⟩,
        map_mul, ih hs_sub, Finset.prod_insert ha]
  have hδ_pow : δ_v (P.torEl hd t₀ eAvgIdx) =
      (δ_v (P.torEl hd t₀ eIdx)) ^ Fintype.card (weyl hMG P.σ fB) := by
    rw [hδ_sum Finset.univ he_avg_stab]
    simp_rw [hδ_weyl]
    simp
  -- Step 4: Prove `e_avg = 0` by showing `toRat e_avg ∈ VCoroot D` AND `toRat e_avg ∈ VCenter D`!
  -- (4a) `toRat e_avg ∈ VCoroot D`:
  have havg_cor : toRat e_avg ∈ VCoroot D := by
    have hsum_rat : toRat e_avg = ∑ p_w : weyl hMG P.σ fB, toRat (p_w.val eIdx).val := by
      funext k; simp [e_avg, toRat, Finset.sum_apply]
    rw [hsum_rat]
    exact Submodule.sum_mem _ fun p_w _ => weyl_maps_VCoroot hMG p_w eIdx he_cor
  -- (4b) `eAvgIdx` is fixed by every `q_w : weyl hMG P.σ fB`:
  have havg_weyl_fix : ∀ q_w : weyl hMG P.σ fB, q_w.val eAvgIdx = eAvgIdx := by
    intro q_w
    obtain ⟨_, _, _, _, A, _, hAq⟩ := (show Represents _ _ _ _ q_w.val from q_w.property)
    apply Subtype.ext
    rw [hAq eAvgIdx]
    change A (∑ p_w : weyl hMG P.σ fB, (p_w.val eIdx).val) =
      ∑ p_w : weyl hMG P.σ fB, (p_w.val eIdx).val
    rw [map_sum]
    have hstep : ∀ p_w : weyl hMG P.σ fB, A (p_w.val eIdx).val = ((q_w * p_w).val eIdx).val := by
      intro p_w
      exact (hAq (p_w.val eIdx)).symm
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.mulLeft q_w) (fun p_w : weyl hMG P.σ fB => (p_w.val eIdx).val)
  -- (4c) Any `W_rel`-fixed `x : Index w P.σ` satisfies `Dom D h x.val`, via `geom_cartan_dom` + `compact_bound` + `can_move`!
  have hweyl_fix_dom : ∀ x : Index w P.σ,
      (∀ q_w : weyl hMG P.σ fB, q_w.val x = x) → Dom D h x.val := by
    intro x hx_fix
    -- Helper: double coset inclusion implies `energy` decrease or `weyl`-conjugacy
    have hbound : ∀ (i₁ i₂ : Index w P.σ),
        P.torEl hd t₀ i₁ ∈ DoubleCoset.doubleCoset (P.torEl hd t₀ i₂) P.C P.C →
        energy w i₁.val < energy w i₂.val ∨ ∃ q_w : weyl hMG P.σ fB, i₁ = q_w.val i₂ := by
      intro i₁ i₂ hmem
      obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
      have hdiag : ∀ i : Index w P.σ, (P.torEl hd t₀ i).val.val =
          Matrix.diagonal (fun k => t₀.val.val ^ grade w i.val k) := by
        intro i
        change Matrix.diagonal (fun k => (upUnit P.F t₀ ^ grade w i.val k).val) = _
        congr 1; funext k; rw [element_exp, element_pow]
      have hmat : (P.torEl hd t₀ i₁).val.val =
          c₁.val.val * Matrix.diagonal (fun k => t₀.val.val ^ grade w i₂.val k) * c₂.val.val := by
        rw [← hdiag i₂]
        exact congrArg (fun u : P.H => u.val.val) heq
      have htri : ∀ a b, grade w h a ≤ grade w h b →
          (P.torEl hd t₀ i₁).val.val a b = if a = b then t₀.val.val ^ grade w i₁.val a else 0 := by
        intro a b _; rw [hdiag i₁, Matrix.diagonal_apply]
      have ht0_ne : t₀.val.val ≠ 0 := (map_ne_zero P.F.subtype).mpr t₀.ne_zero
      have ht0_inv : t₀.val.val⁻¹ ∉ P.O := by
        have : (t₀⁻¹).val.val = t₀.val.val⁻¹ := by rw [Units.val_inv_eq_inv_val]; rfl
        rwa [← this]
      rcases compact_bound P α fB hα_frob W hact hinj rfl hint (integers V) rfl
          hMG hG hreg (hfix δFrob.val) i₂.property i₁.property
          t₀.val.val ht0_ne ht0_inv htd.ht (P.torEl hd t₀ i₁) hc₁ hc₂ hmat htri with
        hlt | ⟨z, hz, hzn, hzfix, hzgr⟩
      · exact Or.inl hlt
      · exact Or.inr (can_move hMG hML hG (hs δFrob.val) fB hq hfrob hz hzn hzfix hzgr)
    obtain ⟨aIdx, ha_dom, hx_mem⟩ :=
      geom_cartan_dom P p d_deg hq_pm
        (fun z => by rw [show P.f = iterateFrobenius (AC (ZMod p)) p d_deg from rfl, iterateFrobenius_def])
        α j W hinj hcst hact rfl hint (integers V) rfl hMG hML hG (hs δFrob.val)
        (τ := τ δFrob.val) (hp δFrob.val) hreg (hfix δFrob.val) t₀ rfl hti₀ (P.torEl hd t₀ x)
    have ha_mem : P.torEl hd t₀ aIdx ∈ DoubleCoset.doubleCoset (P.torEl hd t₀ x) P.C P.C := by
      obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hx_mem
      refine DoubleCoset.mem_doubleCoset.mpr ⟨c₁⁻¹, P.C.inv_mem hc₁, c₂⁻¹, P.C.inv_mem hc₂, ?_⟩
      rw [heq]; group
    have h1 := hbound x aIdx hx_mem
    have h2 := hbound aIdx x ha_mem
    have henergy_weyl : ∀ (q_w : weyl hMG P.σ fB) (i : Index w P.σ),
        energy w (q_w.val i).val = energy w i.val := fun q_w i =>
      Spherical.wact_grade hMG P.σ fB q_w (Multiplicative.ofAdd i)
    rcases h2 with hlt2 | ⟨q_w, hqw⟩
    · rcases h1 with hlt1 | ⟨q_w', hqw'⟩
      · omega
      · have heqE : energy w x.val = energy w aIdx.val := by
          rw [hqw', henergy_weyl]
        omega
    · have ha_eq : aIdx = x := hqw.trans (hx_fix q_w)
      exact ha_eq ▸ ha_dom
  -- Apply `hweyl_fix_dom` to BOTH `eAvgIdx` and `-eAvgIdx`!
  have hdom_pos : Dom D h e_avg := hweyl_fix_dom eAvgIdx havg_weyl_fix
  have hneg_stab : StableDegree w P.σ (-e_avg) := by
    intro k
    change prZ (w (P.σ k)) (-e_avg) = prZ (w k) (-e_avg)
    have hneg : ∀ a x : Fin r → ℤ, prZ a (-x) = -prZ a x := by
      intro a x; simp [prZ, Finset.sum_neg_distrib]
    have hk : prZ (w (P.σ k)) e_avg = prZ (w k) e_avg := he_avg_stab k
    rw [hneg, hneg, hk]
  let negAvgIdx : Index w P.σ := ⟨-e_avg, hneg_stab⟩
  have hneg_weyl_fix : ∀ q_w : weyl hMG P.σ fB, q_w.val negAvgIdx = negAvgIdx := by
    intro q_w
    obtain ⟨_, _, _, _, A, _, hAq⟩ := (show Represents _ _ _ _ q_w.val from q_w.property)
    apply Subtype.ext
    have hpos : A e_avg = e_avg := by
      have := congrArg Subtype.val (havg_weyl_fix q_w)
      rwa [hAq eAvgIdx] at this
    rw [hAq negAvgIdx]
    change A (-e_avg) = -e_avg
    rw [map_neg, hpos]
  have hdom_neg : Dom D h (-e_avg) := hweyl_fix_dom negAvgIdx hneg_weyl_fix
  have havg_center : toRat e_avg ∈ VCenter D := by
    intro d hd
    rw [prQ_toRat]
    suffices h0 : prZ d.1 e_avg = 0 by exact_mod_cast h0
    rcases lt_or_gt_of_ne (hreg d hd) with hlt | hgt
    · have hnd : (-d.1, -d.2) ∈ D := hMG.neg_root hd
      have hpos_neg : (-d.1, -d.2) ∈ D.filter (fun c => 0 < pairing c.1 h) := by
        refine Finset.mem_filter.mpr ⟨hnd, ?_⟩
        change 0 < pairing (-d.1) h
        rw [SatakeData.pairing_left_neg]
        exact neg_pos.mpr hlt
      have h1 : 0 ≤ pairing (-d.1) e_avg := hdom_pos _ hpos_neg
      have h2 : 0 ≤ pairing (-d.1) (-e_avg) := hdom_neg _ hpos_neg
      rw [SatakeData.pairing_left_neg] at h1 h2
      have h3 : pairing d.1 (-e_avg) = -pairing d.1 e_avg := by
        simp [pairing, Finset.sum_neg_distrib]
      rw [h3] at h2
      change pairing d.1 e_avg = 0
      omega
    · have hpos_d : d ∈ D.filter (fun c => 0 < pairing c.1 h) :=
        Finset.mem_filter.mpr ⟨hd, hgt⟩
      have h1 : 0 ≤ pairing d.1 e_avg := hdom_pos d hpos_d
      have h2 : 0 ≤ pairing d.1 (-e_avg) := hdom_neg d hpos_d
      have h3 : pairing d.1 (-e_avg) = -pairing d.1 e_avg := by
        simp [pairing, Finset.sum_neg_distrib]
      rw [h3] at h2
      change pairing d.1 e_avg = 0
      omega
  have he_avg_zero : e_avg = 0 :=
    toRat_injective ((VCoroot_inf_VCenter_eq_bot hMG havg_cor havg_center).trans toRat_zero.symm)
  -- Step 5: Conclude `(δ_v (torEl eIdx)) ^ |W_rel| = 1`, hence `δ_v (torEl eIdx) = 1`!
  have heAvg_eq_zero : eAvgIdx = ⟨0, by simpa [he_avg_zero] using he_avg_stab⟩ :=
    Subtype.ext he_avg_zero
  rw [heAvg_eq_zero, htor_zero, map_one] at hδ_pow
  have hcard_pos : 0 < Fintype.card (weyl hMG P.σ fB) := Fintype.card_pos
  apply Multiplicative.toAdd.injective
  funext idx
  have h0 : (Fintype.card (weyl hMG P.σ fB) : ℤ) *
      Multiplicative.toAdd (δ_v (P.torEl hd t₀ eIdx)) idx = 0 := by
    have hpow_add := congrArg (fun x : Multiplicative (Fin m → ℤ) => Multiplicative.toAdd x idx)
      hδ_pow.symm
    simpa [toAdd_pow, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul] using hpow_add
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')

end CorootVanishing

end
end V4WTDU
