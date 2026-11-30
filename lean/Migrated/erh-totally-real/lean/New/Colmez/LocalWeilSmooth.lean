import New.Colmez.LocalIntertwining
import New.Colmez.CosetSpan

/-!
# Smoothness of the local Weil representation at a finite place

For a Weil datum `D` on `K_w^n` at a finite place `w` and a Schwartz–Bruhat function `φ`:

* `WeilDatum.exists_rN_fixed`: `r(n(c)) φ = φ` for all `c` in a small lattice `c₀ O_w`
  (`r(n(c))` multiplies by `ψ_w(c q(x))`, which is `1` on the support of `φ` for small `c`);
* `WeilDatum.exists_sl2L_fixed`: `r((1 0; c 1)) φ = φ` for all `c` in a small lattice — the lower
  unipotent matrix is `m(-1) w n(-c) w`, and `r(w) φ` is fixed by `r(n(-c))`;
* `WeilDatum.exists_sec_of_large`: `r(w n(b)) φ (0) = χ(-b⁻¹) |b|^{-m} φ(0)` for all large `b`,
  from `w n(b) = n(-b⁻¹) m(-b⁻¹) (1 0; b⁻¹ 1)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

section SL2

variable {F : Type*} [Field F]

/-- `(1 0; c 1) = m(-1) w n(-c) w`. -/
theorem sl2L_eq_mul (c : F) : sl2L c = sl2M (-1) * sl2W * sl2N (-c) * sl2W := by
  refine sl2_ext ?_ ?_ ?_ ?_
  all_goals
    simp only [sl2_mul_apply, sl2W_val, sl2N_val, sl2M_val, sl2L_val]
    simp

end SL2

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The function `f` is fixed by multiplication by `ψ_w(c q(x))` for all `c` in a small
lattice. -/
def IsQuadFixed (f : (n → LocField w) → ℂ) : Prop :=
  ∃ c₀ : (LocField w)ˣ, (c₀ : LocField w) ∈ LocInt w ∧
    ∀ c : LocField w, ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * c ∈ LocInt w →
      ∀ x, localAddCharC K w (∑ i, c * (D.s i : LocField w) * x i * x i) * f x = f x

lemma isQuadFixed_zero : D.IsQuadFixed 0 := by
  refine ⟨1, ?_, fun c _ x ↦ by simp⟩
  rw [Units.val_one]
  exact one_mem _

variable {D} in
lemma IsQuadFixed.add {f g : (n → LocField w) → ℂ} (hf : D.IsQuadFixed f)
    (hg : D.IsQuadFixed g) : D.IsQuadFixed (f + g) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hf
  obtain ⟨c₂, hc₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, ?_, fun c hc x ↦ ?_⟩
  · rw [Units.val_mul]
    exact mul_mem hc₁ hc₂
  · have e1 : ((c₁⁻¹ : (LocField w)ˣ) : LocField w) * c =
        (c₂ : LocField w) * ((((c₁ * c₂)⁻¹ : (LocField w)ˣ) : LocField w) * c) := by
      rw [← mul_assoc, ← Units.val_mul]
      congr 2
      group
    have e2 : ((c₂⁻¹ : (LocField w)ˣ) : LocField w) * c =
        (c₁ : LocField w) * ((((c₁ * c₂)⁻¹ : (LocField w)ˣ) : LocField w) * c) := by
      rw [← mul_assoc, ← Units.val_mul]
      congr 2
      rw [mul_comm c₁ c₂]
      group
    have k1 := h₁ c (by rw [e1]; exact mul_mem hc₂ hc) x
    have k2 := h₂ c (by rw [e2]; exact mul_mem hc₁ hc) x
    rw [Pi.add_apply, mul_add, k1, k2]

variable {D} in
lemma IsQuadFixed.smul {f : (n → LocField w) → ℂ} (hf : D.IsQuadFixed f) (a : ℂ) :
    D.IsQuadFixed (a • f) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hf
  refine ⟨c₁, hc₁, fun c hc x ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, h₁ c hc x]

lemma isQuadFixed_cosetFn (b b' : n → LocField w) (c₁ : (LocField w)ˣ) :
    D.IsQuadFixed (cosetFn K w b b' c₁) := by
  classical
  obtain ⟨u, hu, huF⟩ := exists_unit_mul_mem_LocInt K w
    ((Finset.univ.image fun i ↦ (D.s i : LocField w) * b i * b i) ∪
      (Finset.univ.image fun i ↦ (D.s i : LocField w) * b i * (c₁ : LocField w)) ∪
      (Finset.univ.image fun i ↦ (D.s i : LocField w) * (c₁ : LocField w) * (c₁ : LocField w)))
  have hA (i : n) : (D.s i : LocField w) * b i * b i * (u : LocField w) ∈ LocInt w :=
    huF _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hB (i : n) : (D.s i : LocField w) * b i * (c₁ : LocField w) * (u : LocField w) ∈
      LocInt w :=
    huF _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hC (i : n) : (D.s i : LocField w) * (c₁ : LocField w) * (c₁ : LocField w) *
      (u : LocField w) ∈ LocInt w :=
    huF _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h2 : (2 : LocField w) ∈ LocInt w := by
    rw [← one_add_one_eq_two]
    exact add_mem (one_mem _) (one_mem _)
  refine ⟨u, hu, fun c hc x ↦ ?_⟩
  by_cases hx : x ∈ piCoset K w b c₁
  · have hsum : ∑ i, c * (D.s i : LocField w) * x i * x i ∈ LocInt w := by
      refine sum_mem fun i _ ↦ ?_
      have hy := (mem_piCoset K w).1 hx i
      rw [mem_latticeCoset] at hy
      set y : LocField w := ((c₁⁻¹ : (LocField w)ˣ) : LocField w) * (x i - b i) with hydef
      set e : LocField w := ((u⁻¹ : (LocField w)ˣ) : LocField w) * c with hedef
      have hxi : x i = b i + (c₁ : LocField w) * y := by
        rw [hydef, Units.mul_inv_cancel_left]
        ring
      have hce : c = (u : LocField w) * e := by
        rw [hedef, Units.mul_inv_cancel_left]
      have key : c * (D.s i : LocField w) * x i * x i =
          (D.s i : LocField w) * b i * b i * (u : LocField w) * e +
            2 * ((D.s i : LocField w) * b i * (c₁ : LocField w) * (u : LocField w)) * e * y +
            (D.s i : LocField w) * (c₁ : LocField w) * (c₁ : LocField w) * (u : LocField w) *
              e * y * y := by
        rw [hxi, hce]
        ring
      rw [key]
      exact add_mem (add_mem (mul_mem (hA i) hc)
        (mul_mem (mul_mem (mul_mem h2 (hB i)) hc) hy))
        (mul_mem (mul_mem (mul_mem (hC i) hc) hy) hy)
    rw [localAddCharC_eq_one_of_mem K w hsum, one_mul]
  · have h0 : cosetFn K w b b' c₁ x = 0 := by simp only [cosetFn, hx, ↓reduceIte]
    rw [h0, mul_zero]

lemma isQuadFixed_of_mem {f : (n → LocField w) → ℂ} (hf : f ∈ schwartzSpace K w n) :
    D.IsQuadFixed f := by
  refine Submodule.span_induction (p := fun f _ ↦ D.IsQuadFixed f) ?_ D.isQuadFixed_zero
    (fun _ _ _ _ h h' ↦ h.add h') (fun a _ _ h ↦ h.smul a) hf
  rintro _ ⟨p, rfl⟩
  exact D.isQuadFixed_cosetFn _ _ _

/-- A Schwartz–Bruhat function is fixed by `r(n(c))` for all `c` in a small lattice
`c₀ O_w`. -/
theorem exists_rN_fixed (φ : schwartzSpace K w n) :
    ∃ c₀ : (LocField w)ˣ, (c₀ : LocField w) ∈ LocInt w ∧
      ∀ c : LocField w, ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * c ∈ LocInt w → D.rN c φ = φ := by
  obtain ⟨c₀, hc₀, h⟩ := D.isQuadFixed_of_mem φ.2
  exact ⟨c₀, hc₀, fun c hc ↦ Subtype.ext (funext fun x ↦ h c hc x)⟩

/-- A Schwartz–Bruhat function is fixed by the lower unipotent matrices `(1 0; c 1)` for all `c`
in a small lattice `c₀ O_w`. -/
theorem exists_sl2L_fixed (φ : schwartzSpace K w n) :
    ∃ c₀ : (LocField w)ˣ, (c₀ : LocField w) ∈ LocInt w ∧
      ∀ c : LocField w, ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * c ∈ LocInt w →
        D.weilRep (sl2L c) φ = φ := by
  obtain ⟨c₀, hc₀, h⟩ := D.exists_rN_fixed (D.rW φ)
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  have hfix : D.rN (-c) (D.rW φ) = D.rW φ := h (-c) (by
    rw [mul_neg]
    exact neg_mem hc)
  have hWW : D.rW (D.rW φ) = D.rM (-1) φ := by
    rw [← D.rW_rW]
    rfl
  have hMM : D.rM (-1) (D.rM (-1) φ) = φ := by
    have h8 : D.rM (-1) * D.rM (-1) = 1 := by
      rw [← D.rM_mul, neg_one_mul, neg_neg, D.rM_one]
    change (D.rM (-1) * D.rM (-1)) φ = _
    rw [h8]
    rfl
  rw [sl2L_eq_mul, map_mul, map_mul, map_mul, weilRep_sl2M, weilRep_sl2W, weilRep_sl2N]
  change D.rM (-1) (D.rW (D.rN (-c) (D.rW φ))) = φ
  rw [hfix, hWW, hMM]

/-- The value at `0` of `r(w n(b)) φ` for all large `b`: it is `χ(-b⁻¹) |b|^{-m} φ(0)` as soon
as `b⁻¹` lies in a small lattice `c₀ O_w`. -/
theorem exists_sec_of_large (φ : schwartzSpace K w n) :
    ∃ c₀ : (LocField w)ˣ, (c₀ : LocField w) ∈ LocInt w ∧
      ∀ b : (LocField w)ˣ, ((c₀⁻¹ * b⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w →
        (D.weilRep (sl2W * sl2N (b : LocField w)) φ : (n → LocField w) → ℂ) 0 =
          D.chiC (-b⁻¹) * modC (-b⁻¹) ^ D.m * (φ : (n → LocField w) → ℂ) 0 := by
  obtain ⟨c₀, hc₀, h⟩ := D.exists_sl2L_fixed φ
  refine ⟨c₀, hc₀, fun b hb ↦ ?_⟩
  have hfix : D.weilRep (sl2L ((b⁻¹ : (LocField w)ˣ) : LocField w)) φ = φ :=
    h _ (by rwa [Units.val_mul] at hb)
  rw [sl2W_mul_sl2N, map_mul, map_mul, weilRep_sl2N, weilRep_sl2M]
  change localAddCharC K w (∑ i, -((b⁻¹ : (LocField w)ˣ) : LocField w) * (D.s i : LocField w) *
      (0 : n → LocField w) i * (0 : n → LocField w) i) *
    (D.chiC (-b⁻¹) * modC (-b⁻¹) ^ D.m *
      (D.weilRep (sl2L ((b⁻¹ : (LocField w)ˣ) : LocField w)) φ : (n → LocField w) → ℂ)
        fun i ↦ ((-b⁻¹ : (LocField w)ˣ) : LocField w) * (0 : n → LocField w) i) = _
  rw [hfix]
  have h0 : (fun i ↦ ((-b⁻¹ : (LocField w)ˣ) : LocField w) * (0 : n → LocField w) i) = 0 := by
    funext i
    simp
  rw [h0]
  simp

end WeilDatum

end ERH.Colmez
