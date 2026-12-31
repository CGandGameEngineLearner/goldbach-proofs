import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.PathCompare

namespace Conjectures.EdgePublic.FerroThermalTraceUniformBound

open scoped Classical

section SpinOperators

variable {α : Type*} [DecidableEq α]

/-- Raising operator `S_B^+` on `(B → Bool) → ℝ`. -/
noncomputable def sPlus (B : Finset α) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => ∑ x : B, if η x = true then f (Function.update η x false) else 0

/-- Lowering operator `S_B^-` on `(B → Bool) → ℝ`. -/
noncomputable def sMinus (B : Finset α) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => ∑ x : B, if η x = false then f (Function.update η x true) else 0

/-- Spin-z operator `S_B^z` on `(B → Bool) → ℝ`: eigenvalue `(|B|/2 - #{x ∈ B | η x = false})`. -/
noncomputable def sZ (B : Finset α) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => (((B.card : ℝ) / 2) - ((Finset.univ.filter fun x : B => η x = false).card : ℝ)) * f η

/-- Complete-graph swap Casimir on `B`: `C_B = (1/4) ∑_{x,y ∈ B} (I - P_{xy})`. -/
noncomputable def casimirB (B : Finset α) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => (1 / 4 : ℝ) * ∑ x : B, ∑ y : B, (f η - f (η ∘ Equiv.swap x y))

lemma sPlus_zero (B : Finset α) : sPlus B 0 = 0 := by
  ext η; simp [sPlus]

lemma sPlus_add (B : Finset α) (f g : (B → Bool) → ℝ) :
    sPlus B (f + g) = sPlus B f + sPlus B g := by
  ext η; simp only [sPlus, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma sPlus_smul (B : Finset α) (c : ℝ) (f : (B → Bool) → ℝ) :
    sPlus B (c • f) = c • sPlus B f := by
  ext η; simp only [sPlus, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma sPlus_sum {ι : Type*} (B : Finset α) (s : Finset ι) (f : ι → (B → Bool) → ℝ) :
    sPlus B (∑ i ∈ s, f i) = ∑ i ∈ s, sPlus B (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sPlus_zero]
  | cons a s ha ih => rw [Finset.sum_cons, sPlus_add, ih, Finset.sum_cons]

lemma sMinus_zero (B : Finset α) : sMinus B 0 = 0 := by
  ext η; simp [sMinus]

lemma sMinus_add (B : Finset α) (f g : (B → Bool) → ℝ) :
    sMinus B (f + g) = sMinus B f + sMinus B g := by
  ext η; simp only [sMinus, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma sMinus_smul (B : Finset α) (c : ℝ) (f : (B → Bool) → ℝ) :
    sMinus B (c • f) = c • sMinus B f := by
  ext η; simp only [sMinus, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma sMinus_sum {ι : Type*} (B : Finset α) (s : Finset ι) (f : ι → (B → Bool) → ℝ) :
    sMinus B (∑ i ∈ s, f i) = ∑ i ∈ s, sMinus B (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sMinus_zero]
  | cons a s ha ih => rw [Finset.sum_cons, sMinus_add, ih, Finset.sum_cons]

omit [DecidableEq α] in
lemma sZ_zero (B : Finset α) : sZ B 0 = 0 := by
  ext η; simp [sZ]

omit [DecidableEq α] in
lemma sZ_add (B : Finset α) (f g : (B → Bool) → ℝ) :
    sZ B (f + g) = sZ B f + sZ B g := by
  ext η; simp only [sZ, Pi.add_apply]; ring

omit [DecidableEq α] in
lemma sZ_smul (B : Finset α) (c : ℝ) (f : (B → Bool) → ℝ) :
    sZ B (c • f) = c • sZ B f := by
  ext η; simp only [sZ, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq α] in
lemma sZ_sum {ι : Type*} (B : Finset α) (s : Finset ι) (f : ι → (B → Bool) → ℝ) :
    sZ B (∑ i ∈ s, f i) = ∑ i ∈ s, sZ B (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sZ_zero]
  | cons a s ha ih => rw [Finset.sum_cons, sZ_add, ih, Finset.sum_cons]

lemma casimirB_add (B : Finset α) (f g : (B → Bool) → ℝ) :
    casimirB B (f + g) = casimirB B f + casimirB B g := by
  ext η
  simp only [casimirB, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma casimirB_smul (B : Finset α) (c : ℝ) (f : (B → Bool) → ℝ) :
    casimirB B (c • f) = c • casimirB B f := by
  ext η
  simp only [casimirB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma sZ_symm (B : Finset α) (f g : (B → Bool) → ℝ) :
    dotProduct f (sZ B g) = dotProduct (sZ B f) g := by
  simp only [dotProduct, sZ]; refine Finset.sum_congr rfl fun η _ => by ring

lemma casimirB_symm (B : Finset α) (f g : (B → Bool) → ℝ) :
    dotProduct f (casimirB B g) = dotProduct (casimirB B f) g := by
  have hswap : ∀ x y : B, ∑ η : B → Bool, f η * g (η ∘ Equiv.swap x y) =
      ∑ η : B → Bool, f (η ∘ Equiv.swap x y) * g η := by
    intro x y
    let φ : (B → Bool) ≃ (B → Bool) :=
      { toFun := fun η => η ∘ Equiv.swap x y
        invFun := fun η => η ∘ Equiv.swap x y
        left_inv := fun η => by ext z; simp
        right_inv := fun η => by ext z; simp }
    refine Fintype.sum_equiv φ _ _ fun η => ?_
    have hinv : (η ∘ Equiv.swap x y) ∘ Equiv.swap x y = η := by ext z; simp
    simp only [φ, Equiv.coe_fn_mk, hinv]
  unfold dotProduct casimirB
  calc ∑ η, f η * ((1 / 4 : ℝ) * ∑ x : B, ∑ y : B, (g η - g (η ∘ Equiv.swap x y)))
      = (1 / 4 : ℝ) * ∑ x : B, ∑ y : B, ∑ η, (f η * g η - f η * g (η ∘ Equiv.swap x y)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun η _ => by ring
    _ = (1 / 4 : ℝ) * ∑ x : B, ∑ y : B, ∑ η, (f η * g η - f (η ∘ Equiv.swap x y) * g η) := by
          congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap x y]
    _ = ∑ η, ((1 / 4 : ℝ) * ∑ x : B, ∑ y : B, (f η - f (η ∘ Equiv.swap x y))) * g η := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          calc ∑ x : B, ∑ y : B, ∑ η : B → Bool, (1 / 4 : ℝ) * (f η * g η - f (η ∘ Equiv.swap x y) * g η)
              = ∑ x : B, ∑ η : B → Bool, ∑ y : B, (1 / 4 : ℝ) * (f η * g η - f (η ∘ Equiv.swap x y) * g η) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ η : B → Bool, ∑ x : B, ∑ y : B, (1 / 4 : ℝ) * (f η * g η - f (η ∘ Equiv.swap x y) * g η) :=
                  Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma dotProduct_sPlus_eq_sMinus (B : Finset α) (f g : (B → Bool) → ℝ) :
    dotProduct f (sPlus B g) = dotProduct (sMinus B f) g := by
  simp only [dotProduct, sPlus, sMinus, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let φ : (B → Bool) ≃ (B → Bool) :=
    { toFun := fun η => Function.update η x (!η x)
      invFun := fun η => Function.update η x (!η x)
      left_inv := fun η => by ext y; by_cases h : y = x <;> simp [h]
      right_inv := fun η => by ext y; by_cases h : y = x <;> simp [h] }
  refine Fintype.sum_equiv φ _ _ fun η => ?_
  simp only [φ, Equiv.coe_fn_mk]
  cases hx : η x
  · simp
  · simp only [Bool.not_true, ↓reduceIte, Function.update_self]
    have hupd : Function.update (Function.update η x false) x true = η := by
      ext y; by_cases h : y = x
      · subst h; simp [hx]
      · simp [h]
    rw [hupd]

private lemma card_false_update_true (B : Finset α) (η : B → Bool) (x : B) (hx : η x = false) :
    (Finset.univ.filter fun y : B => Function.update η x true y = false).card + 1 =
      (Finset.univ.filter fun y : B => η y = false).card := by
  have hmem : x ∈ Finset.univ.filter fun y : B => η y = false := by simp [hx]
  have heq : (Finset.univ.filter fun y : B => Function.update η x true y = false) =
      (Finset.univ.filter fun y : B => η y = false).erase x := by
    ext y; by_cases h : y = x
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_erase_add_one hmem]

lemma sZ_sMinus (B : Finset α) (f : (B → Bool) → ℝ) :
    sZ B (sMinus B f) = sMinus B (sZ B f) - sMinus B f := by
  ext η
  simp only [sZ, sMinus, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : η x = false
  · simp only [hx, ↓reduceIte]
    have hc := card_false_update_true B η x hx
    have hcr : ((Finset.univ.filter fun y : B => Function.update η x true y = false).card : ℝ) + 1 =
        ((Finset.univ.filter fun y : B => η y = false).card : ℝ) := by exact_mod_cast hc
    rw [← hcr]; ring
  · simp [hx]

private lemma update_true_false_eq_swap (B : Finset α) (η : B → Bool) (x y : B)
    (hx : η x = true) (hy : η y = false) :
    Function.update (Function.update η x false) y true = η ∘ Equiv.swap x y := by
  have hne : x ≠ y := by intro h; rw [h, hy] at hx; exact Bool.false_ne_true hx
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [hne, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx]
    · simp [Function.comp, hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

lemma sPlus_sMinus_comm (B : Finset α) (f : (B → Bool) → ℝ) :
    sPlus B (sMinus B f) - sMinus B (sPlus B f) = (2 : ℝ) • sZ B f := by
  ext η
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sPlus, sMinus, sZ]
  have h1 : (∑ x : B, if η x = true then
      ∑ y : B, if Function.update η x false y = false then f (Function.update (Function.update η x false) y true) else 0
      else 0) =
      ((Finset.univ.filter fun x : B => η x = true).card : ℝ) * f η +
      ∑ x : B, ∑ y : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0 := by
    have hterm : ∀ x : B, (if η x = true then
        ∑ y : B, if Function.update η x false y = false then f (Function.update (Function.update η x false) y true) else 0
        else 0) =
        (if η x = true then f η else 0) +
        ∑ y : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0 := by
      intro x
      by_cases hx : η x = true
      · simp only [hx, ↓reduceIte, true_and]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        · simp only [Function.update_self, ↓reduceIte]
          have hupd : Function.update (Function.update η x false) x true = η := by
            ext z; by_cases h : z = x
            · subst h; simp [hx]
            · simp [h]
          rw [hupd]
        · symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hx0 : (if η x = false then f (η ∘ Equiv.swap x x) else 0) = 0 := by rw [hx]; simp
          rw [hx0, zero_add]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp only [Function.update_of_ne hyx]
          by_cases hyf : η y = false
          · simp only [hyf, ↓reduceIte, update_true_false_eq_swap B η x y hx hyf]
          · have hyt : η y = true := Bool.eq_true_of_not_eq_false hyf; simp [hyt]
      · simp [hx]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have h2 : (∑ y : B, if η y = false then
      ∑ x : B, if Function.update η y true x = true then f (Function.update (Function.update η y true) x false) else 0
      else 0) =
      ((Finset.univ.filter fun y : B => η y = false).card : ℝ) * f η +
      ∑ x : B, ∑ y : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0 := by
    have hterm : ∀ y : B, (if η y = false then
        ∑ x : B, if Function.update η y true x = true then f (Function.update (Function.update η y true) x false) else 0
        else 0) =
        (if η y = false then f η else 0) +
        ∑ x : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0 := by
      intro y
      by_cases hy : η y = false
      · simp only [hy, ↓reduceIte, and_true]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
        congr 1
        · simp only [Function.update_self, ↓reduceIte]
          have hupd : Function.update (Function.update η y true) y false = η := by
            ext z; by_cases h : z = y
            · subst h; simp [hy]
            · simp [h]
          rw [hupd]
        · symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
          have hy0 : (if η y = true then f (η ∘ Equiv.swap y y) else 0) = 0 := by rw [hy]; simp
          rw [hy0, zero_add]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
          simp only [Function.update_of_ne hxy]
          by_cases hxt : η x = true
          · simp only [hxt, ↓reduceIte]
            have hcomm : Function.update (Function.update η y true) x false =
                Function.update (Function.update η x false) y true := by
              ext z; by_cases h1' : z = x
              · subst h1'; simp [hxy]
              · by_cases h2' : z = y
                · subst h2'; simp [hxy.symm]
                · simp [h1', h2']
            rw [hcomm, update_true_false_eq_swap B η x y hxt hy]
          · have hxf : η x = false := Bool.eq_false_of_not_eq_true hxt; simp [hxf]
      · simp [hy]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    rw [Finset.sum_comm]
  have hpart : ((Finset.univ.filter fun x : B => η x = true).card : ℝ) +
      ((Finset.univ.filter fun x : B => η x = false).card : ℝ) = (B.card : ℝ) := by
    have hnat : (Finset.univ.filter fun x : B => η x = true).card +
        (Finset.univ.filter fun x : B => η x = false).card = B.card := by
      have h1' : (Finset.univ.filter fun x : B => η x = false) = (Finset.univ.filter fun x : B => ¬ η x = true) := by
        ext x; cases η x <;> simp
      rw [h1', Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
    exact_mod_cast hnat
  rw [h1, h2, ← hpart]; ring

/-- Exact Casimir operator formula:
`casimirB B f = (n(n+2)/8) • f - (1/4) • (sPlus (sMinus f) + sMinus (sPlus f)) - (1/2) • sZ (sZ f)`. -/
lemma casimirB_eq_spin_ops (B : Finset α) (f : (B → Bool) → ℝ) :
    casimirB B f =
      (((B.card : ℝ) * ((B.card : ℝ) + 2)) / 8) • f -
      (1 / 4 : ℝ) • (sPlus B (sMinus B f) + sMinus B (sPlus B f)) -
      (1 / 2 : ℝ) • sZ B (sZ B f) := by
  ext η
  set a : ℝ := ((Finset.univ.filter fun x : B => η x = true).card : ℝ)
  set b : ℝ := ((Finset.univ.filter fun x : B => η x = false).card : ℝ)
  have hab : a + b = (B.card : ℝ) := by
    have hnat : (Finset.univ.filter fun x : B => η x = true).card +
        (Finset.univ.filter fun x : B => η x = false).card = B.card := by
      have h1' : (Finset.univ.filter fun x : B => η x = false) = (Finset.univ.filter fun x : B => ¬ η x = true) := by
        ext x; cases η x <;> simp
      rw [h1', Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
    dsimp only [a, b]; exact_mod_cast hnat
  set S_off : ℝ := ∑ x : B, ∑ y : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0
  have hPM : sPlus B (sMinus B f) η = a * f η + S_off := by
    simp only [sPlus, sMinus, a, S_off]
    have hterm : ∀ x : B, (if η x = true then
        ∑ y : B, if Function.update η x false y = false then f (Function.update (Function.update η x false) y true) else 0
        else 0) =
        (if η x = true then f η else 0) +
        ∑ y : B, if η x = true ∧ η y = false then f (η ∘ Equiv.swap x y) else 0 := by
      intro x
      by_cases hx : η x = true
      · simp only [hx, ↓reduceIte, true_and]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        · simp only [Function.update_self, ↓reduceIte]
          have hupd : Function.update (Function.update η x false) x true = η := by
            ext z; by_cases h : z = x
            · subst h; simp [hx]
            · simp [h]
          rw [hupd]
        · symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hx0 : (if η x = false then f (η ∘ Equiv.swap x x) else 0) = 0 := by rw [hx]; simp
          rw [hx0, zero_add]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp only [Function.update_of_ne hyx]
          by_cases hyf : η y = false
          · simp only [hyf, ↓reduceIte, update_true_false_eq_swap B η x y hx hyf]
          · have hyt : η y = true := Bool.eq_true_of_not_eq_false hyf; simp [hyt]
      · simp [hx]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hMP : sMinus B (sPlus B f) η = b * f η + S_off := by
    have hcomm := congr_fun (sPlus_sMinus_comm B f) η
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sZ] at hcomm
    have hcomm' : sPlus B (sMinus B f) η - sMinus B (sPlus B f) η = (a - b) * f η := by
      rw [hcomm, ← hab]; ring
    linarith [hPM, hcomm']
  have hcas : casimirB B f η = (1 / 4 : ℝ) * (2 * a * b * f η - 2 * S_off) := by
    unfold casimirB; congr 1
    have hsplit : ∀ x y : B, f η - f (η ∘ Equiv.swap x y) =
        (if η x = true ∧ η y = false then f η - f (η ∘ Equiv.swap x y) else 0) +
        (if η x = false ∧ η y = true then f η - f (η ∘ Equiv.swap x y) else 0) := by
      intro x y
      cases hx : η x <;> cases hy : η y <;> simp
      · have heq : η ∘ Equiv.swap x y = η := by
          ext z; by_cases h1 : z = x
          · subst h1; simp [hx, hy]
          · by_cases h2 : z = y
            · subst h2; simp [hx, hy]
            · simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [heq, sub_self]
      · have heq : η ∘ Equiv.swap x y = η := by
          ext z; by_cases h1 : z = x
          · subst h1; simp [hx, hy]
          · by_cases h2 : z = y
            · subst h2; simp [hx, hy]
            · simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [heq, sub_self]
    rw [show ∑ x : B, ∑ y : B, (f η - f (η ∘ Equiv.swap x y)) =
        (∑ x : B, ∑ y : B, if η x = true ∧ η y = false then f η - f (η ∘ Equiv.swap x y) else 0) +
        (∑ x : B, ∑ y : B, if η x = false ∧ η y = true then f η - f (η ∘ Equiv.swap x y) else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => hsplit x y]
    have hTF : ∑ x : B, ∑ y : B, (if η x = true ∧ η y = false then f η - f (η ∘ Equiv.swap x y) else 0) =
        a * b * f η - S_off := by
      have hsub_sum : ∑ x : B, ∑ y : B, (if η x = true ∧ η y = false then f η - f (η ∘ Equiv.swap x y) else 0) =
          (∑ x : B, ∑ y : B, if η x = true ∧ η y = false then f η else 0) - S_off := by
        simp only [S_off, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hsub_sum]
      congr 1
      have h1' : ∀ x : B, ∑ y : B, (if η x = true ∧ η y = false then f η else 0) =
          if η x = true then b * f η else 0 := by
        intro x; by_cases hx : η x = true
        · simp only [hx, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        · simp [hx]
      simp_rw [h1']
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, ← mul_assoc]
    have hFT : ∑ x : B, ∑ y : B, (if η x = false ∧ η y = true then f η - f (η ∘ Equiv.swap x y) else 0) =
        a * b * f η - S_off := by
      rw [Finset.sum_comm]
      have hcongr : ∑ y : B, ∑ x : B, (if η x = false ∧ η y = true then f η - f (η ∘ Equiv.swap x y) else 0) =
          ∑ y : B, ∑ x : B, (if η y = true ∧ η x = false then f η - f (η ∘ Equiv.swap y x) else 0) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : η x = false <;> by_cases hy : η y = true <;> simp [hx, hy, Equiv.swap_comm]
      rw [hcongr]; exact hTF
    rw [hTF, hFT]; ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcas, hPM, hMP, sZ]
  rw [← hab]; ring

/-- A normalized irreducible spin-`(m/2)` chain on `B`. -/
structure SpinChain (B : Finset α) (m : ℕ) where
  vec : Fin (m + 1) → (B → Bool) → ℝ
  orth : ∀ j k : Fin (m + 1), dotProduct (vec j) (vec k) = if j = k then 1 else 0
  sPlus_zero : sPlus B (vec 0) = 0
  sPlus_succ : ∀ (k : ℕ) (hk : k + 1 ≤ m),
    sPlus B (vec ⟨k + 1, by omega⟩) = Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) • vec ⟨k, by omega⟩
  sMinus_last : sMinus B (vec ⟨m, by omega⟩) = 0
  sMinus_lt : ∀ (k : ℕ) (hk : k < m),
    sMinus B (vec ⟨k, by omega⟩) = Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) • vec ⟨k + 1, by omega⟩
  sZ_apply : ∀ k : Fin (m + 1), sZ B (vec k) = ((m : ℝ) / 2 - (k.val : ℝ)) • vec k

/-- Every vector in a `SpinChain B m` is an eigenvector of `casimirB B` with eigenvalue
`((|B|(|B|+2) - m(m+2)) / 8) = (1/2) D (|B| + 1 - D)` where `2 D + m = |B|`. -/
lemma casimirB_on_spinChain {B : Finset α} {m D : ℕ} (hDm : 2 * D + m = B.card)
    (C : SpinChain B m) (k : Fin (m + 1)) :
    casimirB B (C.vec k) = ((1 / 2 : ℝ) * (D : ℝ) * ((B.card : ℝ) + 1 - (D : ℝ))) • C.vec k := by
  rw [casimirB_eq_spin_ops]
  have hPM : sPlus B (sMinus B (C.vec k)) = ((((k.val + 1) * (m - k.val) : ℕ) : ℝ)) • C.vec k := by
    by_cases hkm : k.val < m
    · have hk1 : k.val + 1 ≤ m := by omega
      have h1 := C.sMinus_lt k.val hkm
      have h2 := C.sPlus_succ k.val hk1
      have hk_eq : (⟨k.val, by omega⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [hk_eq] at h1 h2
      rw [h1, sPlus_smul, h2, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · have hkeq : k = ⟨m, by omega⟩ := Fin.ext (show k.val = m by have := k.isLt; omega)
      rw [hkeq, C.sMinus_last, sPlus_zero]
      simp
  have hMP : sMinus B (sPlus B (C.vec k)) = (((k.val * (m - k.val + 1) : ℕ) : ℝ)) • C.vec k := by
    cases hk : k.val with
    | zero =>
      have hk0 : k = 0 := Fin.ext hk
      rw [hk0, C.sPlus_zero, sMinus_zero]; simp
    | succ r =>
      have hr1 : r + 1 ≤ m := by have := k.isLt; omega
      have hrlt : r < m := by omega
      have h1 := C.sPlus_succ r hr1
      have h2 := C.sMinus_lt r hrlt
      have hk_eq : (⟨r + 1, by omega⟩ : Fin (m + 1)) = k := Fin.ext hk.symm
      rw [hk_eq] at h1 h2
      rw [h1, sMinus_smul, h2, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      congr 1
      exact_mod_cast (show (r + 1) * (m - r) = (r + 1) * (m - (r + 1) + 1) by congr 1; omega)
  have hZZ : sZ B (sZ B (C.vec k)) = (((m : ℝ) / 2 - (k.val : ℝ)) ^ 2) • C.vec k := by
    rw [C.sZ_apply k, sZ_smul, C.sZ_apply k, smul_smul, sq]
  rw [hPM, hMP, hZZ]
  ext η
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hB : (B.card : ℝ) = 2 * (D : ℝ) + (m : ℝ) := by exact_mod_cast hDm.symm
  have hkm : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  push_cast [Nat.cast_sub hkm]
  rw [hB]; ring

/-- Construct a full `SpinChain B m` from a normalized highest-weight vector `ψ0`
with `sPlus B ψ0 = 0` and `sZ B ψ0 = (m/2) • ψ0`. -/
noncomputable def buildSpinChain {B : Finset α} {m : ℕ} (ψ0 : (B → Bool) → ℝ)
    (hnorm : dotProduct ψ0 ψ0 = 1) (hplus : sPlus B ψ0 = 0)
    (hz : sZ B ψ0 = ((m : ℝ) / 2) • ψ0) : SpinChain B m := by
  let rawVec : ℕ → (B → Bool) → ℝ := Nat.rec ψ0
    (fun k prev => (1 / Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ)) • sMinus B prev)
  have hraw_step : ∀ k, rawVec (k + 1) = (1 / Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ)) • sMinus B (rawVec k) :=
    fun _ => rfl
  have hraw_z : ∀ k ≤ m, sZ B (rawVec k) = ((m : ℝ) / 2 - (k : ℝ)) • rawVec k := by
    intro k hk; induction k with
    | zero => simpa [rawVec] using hz
    | succ k ih =>
      rw [hraw_step k, sZ_smul, sZ_sMinus, ih (by omega), sMinus_smul]
      ext η; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; push_cast; ring
  have hraw_plus : ∀ k, k + 1 ≤ m →
      sPlus B (rawVec (k + 1)) = Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) • rawVec k := by
    intro k; induction k with
    | zero =>
      intro h1
      have hpos : (0 : ℝ) < (((1) * (m - 0) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hraw_step 0, sPlus_smul]
      have hcomm := sPlus_sMinus_comm B (rawVec 0)
      have hPM : sPlus B (sMinus B (rawVec 0)) = (m : ℝ) • rawVec 0 := by
        have h0 : rawVec 0 = ψ0 := rfl
        rw [h0] at hcomm ⊢
        rw [hplus, sMinus_zero, sub_zero, hz, smul_smul] at hcomm
        simpa [show (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by ring] using hcomm
      rw [hPM, smul_smul]
      congr 1
      have hm_eq : (((0 + 1) * (m - 0) : ℕ) : ℝ) = (m : ℝ) := by simp
      rw [hm_eq, one_div_mul_eq_div, Real.div_sqrt]
    | succ k ih =>
      intro hk2
      have hpos : (0 : ℝ) < (((k + 2) * (m - (k + 1)) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hpos_prev : (0 : ℝ) < (((k + 1) * (m - k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      rw [hraw_step (k + 1), sPlus_smul]
      have hcomm := sPlus_sMinus_comm B (rawVec (k + 1))
      have hMP : sMinus B (sPlus B (rawVec (k + 1))) = (((k + 1) * (m - k) : ℕ) : ℝ) • rawVec (k + 1) := by
        rw [ih (by omega), sMinus_smul]
        have hstep := hraw_step k
        have hsm : sMinus B (rawVec k) = Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) • rawVec (k + 1) := by
          rw [hstep, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hpos_prev).ne', one_smul]
        rw [hsm, smul_smul, Real.mul_self_sqrt hpos_prev.le]
      have hPM : sPlus B (sMinus B (rawVec (k + 1))) = (((k + 2) * (m - (k + 1)) : ℕ) : ℝ) • rawVec (k + 1) := by
        have h1 : sPlus B (sMinus B (rawVec (k + 1))) =
            sMinus B (sPlus B (rawVec (k + 1))) + (2 : ℝ) • sZ B (rawVec (k + 1)) := by
          ext η; have := congr_fun hcomm η; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
        rw [h1, hMP, hraw_z (k + 1) (by omega)]
        rw [smul_smul (2 : ℝ), ← add_smul]
        congr 1
        push_cast [Nat.cast_sub (by omega : k ≤ m), Nat.cast_sub (by omega : k + 1 ≤ m)]; ring
      rw [hPM, smul_smul]
      congr 1
      rw [one_div_mul_eq_div, Real.div_sqrt]
  have hraw_norm : ∀ k ≤ m, dotProduct (rawVec k) (rawVec k) = 1 := by
    intro k hk; induction k with
    | zero => exact hnorm
    | succ k ih =>
      have hpos : (0 : ℝ) < (((k + 1) * (m - k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      rw [hraw_step k, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← dotProduct_sPlus_eq_sMinus]
      have hPM : sPlus B (sMinus B (rawVec k)) = (((k + 1) * (m - k) : ℕ) : ℝ) • rawVec k := by
        have h1 := hraw_plus k (by omega)
        rw [hraw_step k, sPlus_smul] at h1
        have h2 := congr_arg (fun v => Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) • v) h1
        rw [smul_smul, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hpos).ne', one_smul,
          Real.mul_self_sqrt hpos.le] at h2
        exact h2
      rw [hPM, dotProduct_smul, smul_eq_mul, ih (by omega), mul_one]
      have hsq : Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) * Real.sqrt (((k + 1) * (m - k) : ℕ) : ℝ) =
          (((k + 1) * (m - k) : ℕ) : ℝ) := Real.mul_self_sqrt hpos.le
      field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith [hsq]
  have hraw_last : sMinus B (rawVec m) = 0 := by
    have hdot0 : dotProduct (sMinus B (rawVec m)) (sMinus B (rawVec m)) = 0 := by
      rw [← dotProduct_sPlus_eq_sMinus]
      have hcomm := sPlus_sMinus_comm B (rawVec m)
      have h1 : sPlus B (sMinus B (rawVec m)) =
          sMinus B (sPlus B (rawVec m)) + (2 : ℝ) • sZ B (rawVec m) := by
        ext η; have := congr_fun hcomm η; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
      rw [h1]
      cases hm : m with
      | zero =>
        have h0 : rawVec 0 = ψ0 := rfl
        rw [h0, hplus, sMinus_zero, zero_add, hz]; simp [hm]
      | succ r =>
        have hpos_r : (0 : ℝ) < (((r + 1) * (m - r) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
        have hMP : sMinus B (sPlus B (rawVec (r + 1))) = (((r + 1) * (m - r) : ℕ) : ℝ) • rawVec (r + 1) := by
          have hp := hraw_plus r (by omega)
          rw [hp, sMinus_smul]
          have hsm : sMinus B (rawVec r) = Real.sqrt (((r + 1) * (m - r) : ℕ) : ℝ) • rawVec (r + 1) := by
            rw [hraw_step r, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hpos_r).ne', one_smul]
          rw [hsm, smul_smul, Real.mul_self_sqrt hpos_r.le]
        have hPM0 : sMinus B (sPlus B (rawVec (r + 1))) + (2 : ℝ) • sZ B (rawVec (r + 1)) = 0 := by
          rw [hMP, hraw_z (r + 1) (by omega), smul_smul (2 : ℝ), ← add_smul]
          have hcoeff : (((r + 1) * (m - r) : ℕ) : ℝ) + 2 * ((m : ℝ) / 2 - ((r + 1 : ℕ) : ℝ)) = 0 := by
            have : m - r = 1 := by omega
            rw [this]; push_cast; rw [hm]; push_cast; ring
          rw [hcoeff, zero_smul]
        rw [hPM0, dotProduct_zero]
    ext η
    have hsum0 : ∑ θ : B → Bool, (sMinus B (rawVec m) θ) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot0
    have hsq0 : (sMinus B (rawVec m) η) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 η (Finset.mem_univ η)
    exact sq_eq_zero_iff.mp hsq0
  refine
    { vec := fun k => rawVec k.val
      orth := fun j k => ?_
      sPlus_zero := hplus
      sPlus_succ := fun k hk => hraw_plus k hk
      sMinus_last := hraw_last
      sMinus_lt := fun k hk => ?_
      sZ_apply := fun k => hraw_z k.val (by omega) }
  · by_cases hjk : j = k
    · subst hjk; simp [hraw_norm j.val (by omega)]
    · simp only [hjk, ↓reduceIte]
      have h1 := sZ_symm B (rawVec j.val) (rawVec k.val)
      rw [hraw_z j.val (by omega), hraw_z k.val (by omega), dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul] at h1
      have hne : ((m : ℝ) / 2 - (k.val : ℝ)) ≠ ((m : ℝ) / 2 - (j.val : ℝ)) := by
        intro h; apply hjk; apply Fin.ext
        have : (k.val : ℝ) = (j.val : ℝ) := by linarith
        exact_mod_cast this.symm
      have h2 : (((m : ℝ) / 2 - (k.val : ℝ)) - ((m : ℝ) / 2 - (j.val : ℝ))) * dotProduct (rawVec j.val) (rawVec k.val) = 0 := by
        linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  · have hpos : (0 : ℝ) < (((k + 1) * (m - k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    dsimp only
    rw [hraw_step k, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hpos).ne', one_smul]

/-- Tensor product of functions on disjoint blocks `B₁, B₂ ⊆ α` into `B₁ ∪ B₂`. -/
def tensVec {B₁ B₂ : Finset α} (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    ((B₁ ∪ B₂ : Finset α) → Bool) → ℝ :=
  fun η =>
    u (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) *
    w (fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)

lemma dotProduct_tensVec {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    (u₁ u₂ : (B₁ → Bool) → ℝ) (w₁ w₂ : (B₂ → Bool) → ℝ) :
    dotProduct (tensVec u₁ w₁) (tensVec u₂ w₂) = dotProduct u₁ u₂ * dotProduct w₁ w₂ := by
  let φ : ((B₁ ∪ B₂ : Finset α) → Bool) ≃ ((B₁ → Bool) × (B₂ → Bool)) :=
    { toFun := fun η => (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩,
        fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)
      invFun := fun p z => if hz : z.1 ∈ B₁ then p.1 ⟨z.1, hz⟩ else
        p.2 ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
      left_inv := fun η => by
        ext ⟨z, hz⟩; by_cases h1 : z ∈ B₁
        · simp [h1]
        · simp [h1]
      right_inv := fun ⟨a, b⟩ => by
        ext x
        · simp [x.2]
        · have hnot : x.1 ∉ B₁ := Finset.disjoint_right.mp hdisj x.2
          simp [hnot] }
  unfold dotProduct tensVec
  rw [Fintype.sum_equiv φ
    (fun η => (u₁ (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) * w₁ (fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)) *
      (u₂ (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) * w₂ (fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)))
    (fun p => (u₁ p.1 * w₁ p.2) * (u₂ p.1 * w₂ p.2)) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma sPlus_tensVec {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    sPlus (B₁ ∪ B₂) (tensVec u w) = tensVec (sPlus B₁ u) w + tensVec u (sPlus B₂ w) := by
  ext η
  simp only [sPlus, tensVec, Pi.add_apply, Finset.sum_mul, Finset.mul_sum]
  let φ : (B₁ ∪ B₂ : Finset α) ≃ B₁ ⊕ B₂ :=
    { toFun := fun z => if hz : z.1 ∈ B₁ then Sum.inl ⟨z.1, hz⟩ else
        Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left B₂ x.2⟩
        | Sum.inr y => ⟨y.1, Finset.mem_union_right B₁ y.2⟩
      left_inv := fun ⟨z, hz⟩ => by by_cases h1 : z ∈ B₁ <;> simp [h1]
      right_inv := fun s => match s with
        | Sum.inl x => by simp [x.2]
        | Sum.inr y => by have hnot : y.1 ∉ B₁ := Finset.disjoint_right.mp hdisj y.2; simp [hnot] }
  rw [Fintype.sum_equiv φ _ (fun s => match s with
    | Sum.inl x => (if η ⟨x.1, Finset.mem_union_left B₂ x.2⟩ = true then
        u (Function.update (fun x' : B₁ => η ⟨x'.1, Finset.mem_union_left B₂ x'.2⟩) x false) else 0) *
        w (fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)
    | Sum.inr y => u (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) *
        (if η ⟨y.1, Finset.mem_union_right B₁ y.2⟩ = true then
        w (Function.update (fun y' : B₂ => η ⟨y'.1, Finset.mem_union_right B₁ y'.2⟩) y false) else 0)) ?_]
  · rw [Fintype.sum_sum_type]
  · intro ⟨z, hz⟩
    dsimp only [φ, Equiv.coe_fn_mk]
    by_cases h1 : z ∈ B₁
    · simp only [h1, ↓reduceDIte]
      have hz1 : (⟨z, Finset.mem_union_left B₂ h1⟩ : (B₁ ∪ B₂ : Finset α)) = ⟨z, hz⟩ := rfl
      rw [hz1]
      split_ifs with ht
      · congr 1
        · congr 1; ext ⟨x, hx⟩; by_cases hxz : x = z
          · subst hxz
            have heq1 : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) = ⟨x, hz⟩ := rfl
            have heq2 : (⟨x, hx⟩ : B₁) = ⟨x, h1⟩ := rfl
            rw [heq1, heq2, Function.update_self, Function.update_self]
          · have hne : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
              intro h; exact hxz (congr_arg Subtype.val h)
            have hne1 : (⟨x, hx⟩ : B₁) ≠ ⟨z, h1⟩ := by intro h; exact hxz (congr_arg Subtype.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne1]
        · congr 1; ext ⟨y, hy⟩
          have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj h1 (h ▸ hy)
          have hne : (⟨y, Finset.mem_union_right B₁ hy⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
            intro h; exact hyz (congr_arg Subtype.val h)
          rw [Function.update_of_ne hne]
      · simp
    · simp only [h1, ↓reduceDIte]
      have hz2 : η ⟨z, Finset.mem_union_right B₁ ((Finset.mem_union.mp hz).resolve_left h1)⟩ = η ⟨z, hz⟩ := rfl
      rw [hz2]
      split_ifs with ht
      · congr 1
        · congr 1; ext ⟨x, hx⟩
          have hxz : x ≠ z := fun h => h1 (h ▸ hx)
          have hne : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
            intro h; exact hxz (congr_arg Subtype.val h)
          rw [Function.update_of_ne hne]
        · congr 1; ext ⟨y, hy⟩; by_cases hyz : y = z
          · subst hyz
            simp only [Function.update_apply, ↓reduceIte]
          · have hne : (⟨y, Finset.mem_union_right B₁ hy⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
              intro h; exact hyz (congr_arg Subtype.val h)
            have hne2 : (⟨y, hy⟩ : B₂) ≠ ⟨z, (Finset.mem_union.mp hz).resolve_left h1⟩ := by
              intro h; exact hyz (congr_arg Subtype.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne2]
      · simp

lemma sMinus_tensVec {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    sMinus (B₁ ∪ B₂) (tensVec u w) = tensVec (sMinus B₁ u) w + tensVec u (sMinus B₂ w) := by
  ext η
  simp only [sMinus, tensVec, Pi.add_apply, Finset.sum_mul, Finset.mul_sum]
  let φ : (B₁ ∪ B₂ : Finset α) ≃ B₁ ⊕ B₂ :=
    { toFun := fun z => if hz : z.1 ∈ B₁ then Sum.inl ⟨z.1, hz⟩ else
        Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left B₂ x.2⟩
        | Sum.inr y => ⟨y.1, Finset.mem_union_right B₁ y.2⟩
      left_inv := fun ⟨z, hz⟩ => by by_cases h1 : z ∈ B₁ <;> simp [h1]
      right_inv := fun s => match s with
        | Sum.inl x => by simp [x.2]
        | Sum.inr y => by have hnot : y.1 ∉ B₁ := Finset.disjoint_right.mp hdisj y.2; simp [hnot] }
  rw [Fintype.sum_equiv φ _ (fun s => match s with
    | Sum.inl x => (if η ⟨x.1, Finset.mem_union_left B₂ x.2⟩ = false then
        u (Function.update (fun x' : B₁ => η ⟨x'.1, Finset.mem_union_left B₂ x'.2⟩) x true) else 0) *
        w (fun y => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩)
    | Sum.inr y => u (fun x => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) *
        (if η ⟨y.1, Finset.mem_union_right B₁ y.2⟩ = false then
        w (Function.update (fun y' : B₂ => η ⟨y'.1, Finset.mem_union_right B₁ y'.2⟩) y true) else 0)) ?_]
  · rw [Fintype.sum_sum_type]
  · intro ⟨z, hz⟩
    dsimp only [φ, Equiv.coe_fn_mk]
    by_cases h1 : z ∈ B₁
    · simp only [h1, ↓reduceDIte]
      have hz1 : (⟨z, Finset.mem_union_left B₂ h1⟩ : (B₁ ∪ B₂ : Finset α)) = ⟨z, hz⟩ := rfl
      rw [hz1]
      split_ifs with ht
      · congr 1
        · congr 1; ext ⟨x, hx⟩; by_cases hxz : x = z
          · subst hxz
            have heq1 : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) = ⟨x, hz⟩ := rfl
            have heq2 : (⟨x, hx⟩ : B₁) = ⟨x, h1⟩ := rfl
            rw [heq1, heq2, Function.update_self, Function.update_self]
          · have hne : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
              intro h; exact hxz (congr_arg Subtype.val h)
            have hne1 : (⟨x, hx⟩ : B₁) ≠ ⟨z, h1⟩ := by intro h; exact hxz (congr_arg Subtype.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne1]
        · congr 1; ext ⟨y, hy⟩
          have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj h1 (h ▸ hy)
          have hne : (⟨y, Finset.mem_union_right B₁ hy⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
            intro h; exact hyz (congr_arg Subtype.val h)
          rw [Function.update_of_ne hne]
      · simp
    · simp only [h1, ↓reduceDIte]
      have hz2 : η ⟨z, Finset.mem_union_right B₁ ((Finset.mem_union.mp hz).resolve_left h1)⟩ = η ⟨z, hz⟩ := rfl
      rw [hz2]
      split_ifs with ht
      · congr 1
        · congr 1; ext ⟨x, hx⟩
          have hxz : x ≠ z := fun h => h1 (h ▸ hx)
          have hne : (⟨x, Finset.mem_union_left B₂ hx⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
            intro h; exact hxz (congr_arg Subtype.val h)
          rw [Function.update_of_ne hne]
        · congr 1; ext ⟨y, hy⟩; by_cases hyz : y = z
          · subst hyz
            simp only [Function.update_apply, ↓reduceIte]
          · have hne : (⟨y, Finset.mem_union_right B₁ hy⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨z, hz⟩ := by
              intro h; exact hyz (congr_arg Subtype.val h)
            have hne2 : (⟨y, hy⟩ : B₂) ≠ ⟨z, (Finset.mem_union.mp hz).resolve_left h1⟩ := by
              intro h; exact hyz (congr_arg Subtype.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne2]
      · simp

lemma sZ_tensVec {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    sZ (B₁ ∪ B₂) (tensVec u w) = tensVec (sZ B₁ u) w + tensVec u (sZ B₂ w) := by
  ext η
  simp only [sZ, tensVec, Pi.add_apply]
  have hcard : ((B₁ ∪ B₂).card : ℝ) = (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have hfilt : ((Finset.univ.filter fun z : (B₁ ∪ B₂ : Finset α) => η z = false).card : ℝ) =
      ((Finset.univ.filter fun x : B₁ => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩ = false).card : ℝ) +
      ((Finset.univ.filter fun y : B₂ => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩ = false).card : ℝ) := by
    have hnat : (Finset.univ.filter fun z : (B₁ ∪ B₂ : Finset α) => η z = false).card =
        (Finset.univ.filter fun x : B₁ => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩ = false).card +
        (Finset.univ.filter fun y : B₂ => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩ = false).card := by
      have h1 : (Finset.univ.filter fun z : (B₁ ∪ B₂ : Finset α) => η z = false).card =
          ((Finset.univ.filter fun x : B₁ => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩ = false).disjSum
            (Finset.univ.filter fun y : B₂ => η ⟨y.1, Finset.mem_union_right B₁ y.2⟩ = false)).card := by
        refine Finset.card_bij (fun z _ => if hz : z.1 ∈ B₁ then Sum.inl ⟨z.1, hz⟩ else
            Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩) ?_ ?_ ?_
        · intro ⟨z, hz⟩ hzm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzm
          by_cases h1' : z ∈ B₁
          · simp [h1', hzm]
          · simp [h1', hzm]
        · intro ⟨z₁, hz₁⟩ _ ⟨z₂, hz₂⟩ _ heq
          by_cases h1' : z₁ ∈ B₁ <;> by_cases h2' : z₂ ∈ B₁ <;> simp [h1', h2'] at heq
          · exact Subtype.ext heq
          · exact Subtype.ext heq
        · rintro (⟨x, hx⟩ | ⟨y, hy⟩) hmem
          · simp only [Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            refine ⟨⟨x, Finset.mem_union_left B₂ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hmem⟩, ?_⟩
            simp [hx]
          · simp only [Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hnot : y ∉ B₁ := Finset.disjoint_right.mp hdisj hy
            refine ⟨⟨y, Finset.mem_union_right B₁ hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hmem⟩, ?_⟩
            simp [hnot]
      rw [h1, Finset.card_disjSum]
    exact_mod_cast hnat
  rw [hcard, hfilt]; ring

/-- Explicit Clebsch-Gordan coupling of two spin chains `C₁ : SpinChain B₁ m₁` and `C₂ : SpinChain B₂ m₂`
at defect `d ≤ min m₁ m₂`, yielding a `SpinChain (B₁ ∪ B₂) (m₁ + m₂ - 2 * d)` inside `span {u_a ⊗ w_b}`. -/
noncomputable def clebschGordanChain {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    {m₁ m₂ : ℕ} (C₁ : SpinChain B₁ m₁) (C₂ : SpinChain B₂ m₂)
    (d : ℕ) (hd : d ≤ min m₁ m₂) : SpinChain (B₁ ∪ B₂) (m₁ + m₂ - 2 * d) := by
  have hd1 : d ≤ m₁ := le_trans hd (min_le_left _ _)
  have hd2 : d ≤ m₂ := le_trans hd (min_le_right _ _)
  let coeff : ℕ → ℝ := Nat.rec 1 (fun a prev =>
    -prev * Real.sqrt ((((d - a) * (m₂ - d + a + 1) : ℕ) : ℝ) / (((a + 1) * (m₁ - a) : ℕ) : ℝ)))
  have hcoeff_step : ∀ a, coeff (a + 1) =
      -coeff a * Real.sqrt ((((d - a) * (m₂ - d + a + 1) : ℕ) : ℝ) / (((a + 1) * (m₁ - a) : ℕ) : ℝ)) :=
    fun _ => rfl
  let raw : ((B₁ ∪ B₂ : Finset α) → Bool) → ℝ :=
    ∑ a : Fin (d + 1), coeff a.val • tensVec (C₁.vec ⟨a.val, by omega⟩) (C₂.vec ⟨d - a.val, by omega⟩)
  have hraw_plus : sPlus (B₁ ∪ B₂) raw = 0 := by
    simp only [raw, sPlus_sum, sPlus_smul, sPlus_tensVec hdisj, smul_add, Finset.sum_add_distrib]
    have hsum1 : ∑ a : Fin (d + 1), coeff a.val • tensVec (sPlus B₁ (C₁.vec ⟨a.val, by omega⟩)) (C₂.vec ⟨d - a.val, by omega⟩) =
        ∑ b : Fin d, (coeff (b.val + 1) * Real.sqrt (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ)) •
          tensVec (C₁.vec ⟨b.val, by omega⟩) (C₂.vec ⟨d - (b.val + 1), by omega⟩) := by
      rw [Fin.sum_univ_succ]
      have h0 : sPlus B₁ (C₁.vec ⟨0, by omega⟩) = 0 := C₁.sPlus_zero
      have hzero : coeff (0 : Fin (d + 1)).val • tensVec (sPlus B₁ (C₁.vec ⟨(0 : Fin (d + 1)).val, by omega⟩))
          (C₂.vec ⟨d - (0 : Fin (d + 1)).val, by omega⟩) = 0 := by
        simp only [Fin.val_zero, h0]; ext η; simp [tensVec]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs := C₁.sPlus_succ b.val (by omega)
      simp only [Fin.val_succ, hs]
      ext η; simp only [Pi.smul_apply, tensVec, smul_eq_mul]; ring
    have hsum2 : ∑ a : Fin (d + 1), coeff a.val • tensVec (C₁.vec ⟨a.val, by omega⟩) (sPlus B₂ (C₂.vec ⟨d - a.val, by omega⟩)) =
        ∑ b : Fin d, (coeff b.val * Real.sqrt (((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ)) •
          tensVec (C₁.vec ⟨b.val, by omega⟩) (C₂.vec ⟨d - (b.val + 1), by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : sPlus B₂ (C₂.vec ⟨d - (Fin.last d).val, by omega⟩) = 0 := by
        have : (⟨d - (Fin.last d).val, by omega⟩ : Fin (m₂ + 1)) = 0 := Fin.ext (by simp)
        rw [this]; exact C₂.sPlus_zero
      have hzero : coeff (Fin.last d).val • tensVec (C₁.vec ⟨(Fin.last d).val, by omega⟩)
          (sPlus B₂ (C₂.vec ⟨d - (Fin.last d).val, by omega⟩)) = 0 := by
        rw [hlast]; ext η; simp [tensVec]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs := C₂.sPlus_succ (d - (b.val + 1)) (by omega)
      have hidx : (⟨d - b.castSucc.val, by omega⟩ : Fin (m₂ + 1)) = ⟨d - (b.val + 1) + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, hs]
      have harg : (d - (b.val + 1) + 1) * (m₂ - (d - (b.val + 1))) = (d - b.val) * (m₂ - d + b.val + 1) := by
        have h1 : d - (b.val + 1) + 1 = d - b.val := by omega
        have h2 : m₂ - (d - (b.val + 1)) = m₂ - d + b.val + 1 := by omega
        rw [h1, h2]
      rw [harg]
      ext η; simp only [Fin.val_castSucc, Pi.smul_apply, tensVec, smul_eq_mul]; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← add_smul, hcoeff_step b.val]
    have hden_pos : (0 : ℝ) < (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hnum_nn : (0 : ℝ) ≤ (((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcancel : Real.sqrt ((((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ) / (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ)) *
        Real.sqrt (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ) =
        Real.sqrt (((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ) := by
      rw [Real.sqrt_div hnum_nn, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hden_pos).ne']
    have h0 : -coeff b.val * Real.sqrt ((((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ) / (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ)) *
        Real.sqrt (((b.val + 1) * (m₁ - b.val) : ℕ) : ℝ) +
        coeff b.val * Real.sqrt (((d - b.val) * (m₂ - d + b.val + 1) : ℕ) : ℝ) = 0 := by
      rw [mul_assoc, hcancel]; ring
    rw [h0, zero_smul]
  have hraw_z : sZ (B₁ ∪ B₂) raw = (((m₁ + m₂ - 2 * d : ℕ) : ℝ) / 2) • raw := by
    simp only [raw, sZ_sum, sZ_smul, sZ_tensVec hdisj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [C₁.sZ_apply, C₂.sZ_apply]
    ext η; simp only [Pi.smul_apply, Pi.add_apply, tensVec, smul_eq_mul]
    push_cast [Nat.cast_sub (by omega : 2 * d ≤ m₁ + m₂), Nat.cast_sub (by omega : a.val ≤ d)]
    ring
  have hraw_dot : dotProduct raw raw = ∑ a : Fin (d + 1), (coeff a.val) ^ 2 := by
    simp only [raw, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_tensVec hdisj, C₁.orth, C₂.orth]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one, sq]
    · intro b _ hba
      have hne : (⟨a.val, by have := a.isLt; omega⟩ : Fin (m₁ + 1)) ≠ ⟨b.val, by have := b.isLt; omega⟩ := by
        intro h
        have hv : a.val = b.val := by simpa using congr_arg Fin.val h
        exact hba (Fin.ext hv.symm)
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hraw_pos : 0 < dotProduct raw raw := by
    rw [hraw_dot]
    have hge : (coeff 0) ^ 2 ≤ ∑ a : Fin (d + 1), (coeff a.val) ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin (d + 1) => (coeff a.val) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (d + 1)))
    have h1 : (coeff 0) ^ 2 = 1 := by simp [coeff]
    linarith
  let ψ0 : ((B₁ ∪ B₂ : Finset α) → Bool) → ℝ := (1 / Real.sqrt (dotProduct raw raw)) • raw
  have hψ0_norm : dotProduct ψ0 ψ0 = 1 := by
    simp only [ψ0, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq := Real.mul_self_sqrt hraw_pos.le
    field_simp [(Real.sqrt_pos.mpr hraw_pos).ne']; linarith [hsq]
  have hψ0_plus : sPlus (B₁ ∪ B₂) ψ0 = 0 := by simp [ψ0, sPlus_smul, hraw_plus]
  have hψ0_z : sZ (B₁ ∪ B₂) ψ0 = (((m₁ + m₂ - 2 * d : ℕ) : ℝ) / 2) • ψ0 := by
    simp only [ψ0, sZ_smul, hraw_z, smul_smul, mul_comm]
  exact buildSpinChain ψ0 hψ0_norm hψ0_plus hψ0_z

/-- Every vector in `clebschGordanChain` lies in the span of `{tensVec (C₁.vec a) (C₂.vec b)}`. -/
lemma clebschGordanChain_mem_span {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂)
    {m₁ m₂ : ℕ} (C₁ : SpinChain B₁ m₁) (C₂ : SpinChain B₂ m₂)
    (d : ℕ) (hd : d ≤ min m₁ m₂) (k : Fin (m₁ + m₂ - 2 * d + 1)) :
    (clebschGordanChain hdisj C₁ C₂ d hd).vec k ∈
      Submodule.span ℝ (Set.range fun p : Fin (m₁ + 1) × Fin (m₂ + 1) => tensVec (C₁.vec p.1) (C₂.vec p.2)) := by
  set S : Submodule ℝ (((B₁ ∪ B₂ : Finset α) → Bool) → ℝ) :=
    Submodule.span ℝ (Set.range fun p : Fin (m₁ + 1) × Fin (m₂ + 1) => tensVec (C₁.vec p.1) (C₂.vec p.2))
  have hsMinus_mem : ∀ v ∈ S, sMinus (B₁ ∪ B₂) v ∈ S := by
    intro v hv
    refine Submodule.span_induction (p := fun x _ => sMinus (B₁ ∪ B₂) x ∈ S) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      rw [sMinus_tensVec hdisj]
      refine S.add_mem ?_ ?_
      · by_cases ha : a.val < m₁
        · have hs := C₁.sMinus_lt a.val ha
          have ha_eq : (⟨a.val, Nat.lt_succ_of_lt ha⟩ : Fin (m₁ + 1)) = a := Fin.ext rfl
          rw [ha_eq] at hs; rw [hs]
          have hsm : tensVec (Real.sqrt (((a.val + 1) * (m₁ - a.val) : ℕ) : ℝ) • C₁.vec ⟨a.val + 1, Nat.succ_lt_succ ha⟩) (C₂.vec b) =
              Real.sqrt (((a.val + 1) * (m₁ - a.val) : ℕ) : ℝ) • tensVec (C₁.vec ⟨a.val + 1, Nat.succ_lt_succ ha⟩) (C₂.vec b) := by
            ext η; simp [tensVec, mul_assoc]
          rw [hsm]; exact S.smul_mem _ (Submodule.subset_span ⟨(⟨a.val + 1, Nat.succ_lt_succ ha⟩, b), rfl⟩)
        · have ha_eq : a = ⟨m₁, Nat.lt_succ_self m₁⟩ := Fin.ext (show a.val = m₁ by have := a.isLt; omega)
          rw [ha_eq, C₁.sMinus_last]
          have h0 : tensVec (0 : (B₁ → Bool) → ℝ) (C₂.vec b) = 0 := by ext η; simp [tensVec]
          rw [h0]; exact S.zero_mem
      · by_cases hb : b.val < m₂
        · have hs := C₂.sMinus_lt b.val hb
          have hb_eq : (⟨b.val, Nat.lt_succ_of_lt hb⟩ : Fin (m₂ + 1)) = b := Fin.ext rfl
          rw [hb_eq] at hs; rw [hs]
          have hsm : tensVec (C₁.vec a) (Real.sqrt (((b.val + 1) * (m₂ - b.val) : ℕ) : ℝ) • C₂.vec ⟨b.val + 1, Nat.succ_lt_succ hb⟩) =
              Real.sqrt (((b.val + 1) * (m₂ - b.val) : ℕ) : ℝ) • tensVec (C₁.vec a) (C₂.vec ⟨b.val + 1, Nat.succ_lt_succ hb⟩) := by
            ext η; simp [tensVec]; ring
          rw [hsm]; exact S.smul_mem _ (Submodule.subset_span ⟨(a, ⟨b.val + 1, Nat.succ_lt_succ hb⟩), rfl⟩)
        · have hb_eq : b = ⟨m₂, Nat.lt_succ_self m₂⟩ := Fin.ext (show b.val = m₂ by have := b.isLt; omega)
          rw [hb_eq, C₂.sMinus_last]
          have h0 : tensVec (C₁.vec a) (0 : (B₂ → Bool) → ℝ) = 0 := by ext η; simp [tensVec]
          rw [h0]; exact S.zero_mem
    · rw [sMinus_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [sMinus_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [sMinus_smul]; exact S.smul_mem c hx
  -- Induct on `k.val` using `sMinus_lt`!
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    unfold clebschGordanChain buildSpinChain
    dsimp only
    refine S.smul_mem _ (S.sum_mem fun a _ => S.smul_mem _ ?_)
    have hd1 : d ≤ m₁ := le_trans hd (min_le_left _ _)
    have hd2 : d ≤ m₂ := le_trans hd (min_le_right _ _)
    exact Submodule.subset_span ⟨(⟨a.val, by have := a.isLt; omega⟩, ⟨d - a.val, by omega⟩), rfl⟩
  | succ k ih =>
    have hlt : k < m₁ + m₂ - 2 * d := by omega
    have hstep := (clebschGordanChain hdisj C₁ C₂ d hd).sMinus_lt k hlt
    have hpos : (0 : ℝ) < Real.sqrt (((k + 1) * (m₁ + m₂ - 2 * d - k) : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
    have heq : (clebschGordanChain hdisj C₁ C₂ d hd).vec ⟨k + 1, hk⟩ =
        (1 / Real.sqrt (((k + 1) * (m₁ + m₂ - 2 * d - k) : ℕ) : ℝ)) •
          sMinus (B₁ ∪ B₂) ((clebschGordanChain hdisj C₁ C₂ d hd).vec ⟨k, by omega⟩) := by
      rw [hstep, smul_smul, one_div_mul_cancel hpos.ne', one_smul]
    rw [heq]
    exact S.smul_mem _ (hsMinus_mem _ (ih (by omega)))

end SpinOperators

section MergeTreeDecomp

variable {α : Type*} [DecidableEq α]

/-- Binary merge tree whose leaves are sites in `α`. -/
inductive MergeTree (α : Type*) where
  | leaf (x : α)
  | node (left right : MergeTree α)

def MergeTree.leaves : MergeTree α → Finset α
  | .leaf x => {x}
  | .node L R => L.leaves ∪ R.leaves

def MergeTree.Valid : MergeTree α → Prop
  | .leaf _ => True
  | .node L R => L.Valid ∧ R.Valid ∧ Disjoint L.leaves R.leaves

/-- Spin-chain label tree indexed by `T : MergeTree α` and total spin `m = 2j : ℕ`. -/
inductive ChainLabel {α : Type*} : MergeTree α → ℕ → Type _
  | leaf (x : α) : ChainLabel (.leaf x) 1
  | node {L R : MergeTree α} {mL mR : ℕ} (iL : ChainLabel L mL) (iR : ChainLabel R mR)
      (d : Fin (min mL mR + 1)) : ChainLabel (.node L R) (mL + mR - 2 * d.val)

abbrev ChainIdx (T : MergeTree α) := Σ m : ℕ, ChainLabel T m
abbrev chainM (T : MergeTree α) (i : ChainIdx T) : ℕ := i.1

def chainIdxLeafEquiv (x : α) : ChainIdx (.leaf x) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨1, .leaf x⟩
  left_inv := fun ⟨_, lbl⟩ => by cases lbl; rfl
  right_inv := fun ⟨⟩ => rfl

def chainIdxNodeEquiv (L R : MergeTree α) :
    ChainIdx (.node L R) ≃ Σ (p : ChainIdx L × ChainIdx R), Fin (min (chainM L p.1) (chainM R p.2) + 1) where
  toFun := fun ⟨_, lbl⟩ => match lbl with
    | .node iL iR d => ⟨(⟨_, iL⟩, ⟨_, iR⟩), d⟩
  invFun := fun ⟨(⟨_, iL⟩, ⟨_, iR⟩), d⟩ => ⟨_, .node iL iR d⟩
  left_inv := fun ⟨_, lbl⟩ => by cases lbl; rfl
  right_inv := fun ⟨(⟨_, _⟩, ⟨_, _⟩), _⟩ => rfl

instance instFintypeChainIdx : (T : MergeTree α) → Fintype (ChainIdx T)
  | .leaf x => Fintype.ofEquiv Unit (chainIdxLeafEquiv x).symm
  | .node L R =>
    @Fintype.ofEquiv _ _
      (@Sigma.instFintype (ChainIdx L × ChainIdx R)
        (fun p => Fin (min (chainM L p.1) (chainM R p.2) + 1))
        (fun p => Fin.fintype (min (chainM L p.1) (chainM R p.2) + 1))
        (@instFintypeProd (ChainIdx L) (ChainIdx R)
          (instFintypeChainIdx L) (instFintypeChainIdx R)))
      (chainIdxNodeEquiv L R).symm

/-- Total spin defect `D = ∑ d_v` accumulated inside subtree `T`. -/
def chainDLabel : {T : MergeTree α} → {m : ℕ} → ChainLabel T m → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node iL iR d => chainDLabel iL + chainDLabel iR + d.val

def chainD (T : MergeTree α) (i : ChainIdx T) : ℕ := chainDLabel i.2

lemma two_mul_chainDLabel_add_m : ∀ {T : MergeTree α}, T.Valid →
    ∀ {m : ℕ} (lbl : ChainLabel T m), 2 * chainDLabel lbl + m = T.leaves.card
  | .leaf _, _, _, .leaf _ => by simp [chainDLabel, MergeTree.leaves]
  | .node L R, ⟨hL, hR, hdisj⟩, _, @ChainLabel.node _ _ _ mL mR iL iR d => by
    have ihL := two_mul_chainDLabel_add_m hL iL
    have ihR := two_mul_chainDLabel_add_m hR iR
    have hd : 2 * d.val ≤ mL + mR := by
      have h1 : d.val ≤ min mL mR := Nat.le_of_lt_succ d.isLt
      have h2 := le_trans h1 (min_le_left _ _)
      have h3 := le_trans h1 (min_le_right _ _)
      omega
    simp only [chainDLabel, MergeTree.leaves, Finset.card_union_of_disjoint hdisj]
    omega

lemma two_mul_chainD_add_chainM (T : MergeTree α) (hT : T.Valid) (i : ChainIdx T) :
    2 * chainD T i + chainM T i = T.leaves.card :=
  two_mul_chainDLabel_add_m hT i.2

/-- Leaf spin-1/2 chain (`m = 1`). -/
noncomputable def leafSpinChain (x : α) : SpinChain ({x} : Finset α) 1 := by
  let ψ0 : (({x} : Finset α) → Bool) → ℝ := fun η => if η ⟨x, Finset.mem_singleton_self x⟩ = true then 1 else 0
  have hnorm : dotProduct ψ0 ψ0 = 1 := by
    let ηT : ({x} : Finset α) → Bool := fun _ => true
    unfold dotProduct
    rw [Finset.sum_eq_single ηT]
    · simp [ψ0, ηT]
    · intro η _ hne
      have hf : η ⟨x, Finset.mem_singleton_self x⟩ = false := by
        cases h : η ⟨x, Finset.mem_singleton_self x⟩
        · rfl
        · exfalso; apply hne; ext ⟨y, hy⟩
          have : y = x := Finset.mem_singleton.mp hy
          subst this; exact h
      simp [ψ0, hf]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hplus : sPlus {x} ψ0 = 0 := by
    ext η; simp only [sPlus, Pi.zero_apply]
    have huniv : (Finset.univ : Finset ({x} : Finset α)) = {⟨x, Finset.mem_singleton_self x⟩} := by
      ext ⟨y, hy⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
      exact Finset.mem_singleton.mp hy
    rw [huniv, Finset.sum_singleton]
    split_ifs <;> simp [ψ0]
  have hz : sZ {x} ψ0 = ((1 : ℝ) / 2) • ψ0 := by
    ext η; simp only [sZ, Finset.card_singleton, Nat.cast_one, Pi.smul_apply, smul_eq_mul]
    by_cases ht : η ⟨x, Finset.mem_singleton_self x⟩ = true
    · have hfilt : (Finset.univ.filter fun y : ({x} : Finset α) => η y = false) = ∅ := by
        ext ⟨y, hy⟩; have : y = x := Finset.mem_singleton.mp hy; subst this; simp only [Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; rw [ht] at h; cases h
      rw [hfilt, Finset.card_empty]; simp [ψ0, ht]
    · simp [ψ0, ht]
  exact buildSpinChain ψ0 hnorm hplus hz

/-- Construct the `SpinChain T.leaves m` associated to every `ChainLabel T m`. -/
noncomputable def treeSpinChainLabel : {T : MergeTree α} → T.Valid → {m : ℕ} → ChainLabel T m → SpinChain T.leaves m
  | .leaf x, _, _, .leaf _ => leafSpinChain x
  | .node _ _, ⟨hL, hR, hdisj⟩, _, .node iL iR d =>
    clebschGordanChain hdisj (treeSpinChainLabel hL iL) (treeSpinChainLabel hR iR) d.val (Nat.le_of_lt_succ d.isLt)

lemma treeSpinChainLabel_leaf (x : α) (h : (MergeTree.leaf x).Valid) :
    treeSpinChainLabel h (.leaf x) = leafSpinChain x := rfl

lemma treeSpinChainLabel_node {L R : MergeTree α} (hL : L.Valid) (hR : R.Valid) (hdisj : Disjoint L.leaves R.leaves)
    {mL mR : ℕ} (iL : ChainLabel L mL) (iR : ChainLabel R mR) (d : Fin (min mL mR + 1)) :
    treeSpinChainLabel (T := .node L R) ⟨hL, hR, hdisj⟩ (.node iL iR d) =
      clebschGordanChain hdisj (treeSpinChainLabel hL iL) (treeSpinChainLabel hR iR) d.val (Nat.le_of_lt_succ d.isLt) := rfl

/-- Construct the `SpinChain T.leaves (chainM T i)` associated to every `i : ChainIdx T`. -/
noncomputable def treeSpinChain (T : MergeTree α) (hT : T.Valid) (i : ChainIdx T) : SpinChain T.leaves (chainM T i) :=
  treeSpinChainLabel hT i.2

abbrev BasisIdx (T : MergeTree α) := Σ i : ChainIdx T, Fin (chainM T i + 1)

noncomputable def treeBasisVec (T : MergeTree α) (hT : T.Valid) (idx : BasisIdx T) : (T.leaves → Bool) → ℝ :=
  (treeSpinChain T hT idx.1).vec idx.2

/-- Orthonormality of `treeBasisVec T hT` across all `BasisIdx T`! -/
lemma treeBasisVec_orth : ∀ (T : MergeTree α) (hT : T.Valid) (a b : BasisIdx T),
    dotProduct (treeBasisVec T hT a) (treeBasisVec T hT b) = if a = b then 1 else 0
  | .leaf x, h, ⟨⟨_, .leaf _⟩, j⟩, ⟨⟨_, .leaf _⟩, k⟩ => by
    simp only [treeBasisVec, treeSpinChain]
    change dotProduct ((leafSpinChain x).vec j) ((leafSpinChain x).vec k) = _
    rw [(leafSpinChain x).orth]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (⟨⟨1, .leaf x⟩, j⟩ : BasisIdx (.leaf x)) ≠ ⟨⟨1, .leaf x⟩, k⟩ :=
        fun h => hjk (by cases h; rfl)
      simp [hjk, hne]
  | .node L R, ⟨hL, hR, hdisj⟩, ⟨⟨_, .node iL₁ iR₁ d₁⟩, k₁⟩, ⟨⟨_, .node iL₂ iR₂ d₂⟩, k₂⟩ => by
    by_cases hp : ((⟨_, iL₁⟩ : ChainIdx L), (⟨_, iR₁⟩ : ChainIdx R)) = (⟨_, iL₂⟩, ⟨_, iR₂⟩)
    · rcases Prod.mk.inj hp with ⟨hL_eq, hR_eq⟩
      cases hL_eq; cases hR_eq
      by_cases hd : d₁ = d₂
      · subst hd
        simp only [treeBasisVec, treeSpinChain]
        change dotProduct
          ((clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)).vec k₁)
          ((clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)).vec k₂) = _
        rw [(clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)).orth]
        by_cases hk : k₁ = k₂
        · subst hk; simp
        · have hne : (⟨⟨_, .node iL₁ iR₁ d₁⟩, k₁⟩ : BasisIdx (.node L R)) ≠ ⟨⟨_, .node iL₁ iR₁ d₁⟩, k₂⟩ :=
            fun h => hk (by cases h; rfl)
          simp [hk, hne]
      · -- Different `d₁ ≠ d₂`: distinct eigenvalues of symmetric `casimirB (L ∪ R)`!
        have hne_idx : (⟨⟨_, .node iL₁ iR₁ d₁⟩, k₁⟩ : BasisIdx (.node L R)) ≠ ⟨⟨_, .node iL₁ iR₁ d₂⟩, k₂⟩ := by
          intro h
          have h1 : (⟨_, .node iL₁ iR₁ d₁⟩ : ChainIdx (.node L R)) = ⟨_, .node iL₁ iR₁ d₂⟩ := congr_arg Sigma.fst h
          have h2 := congr_arg (chainD (.node L R)) h1
          simp only [chainD, chainDLabel] at h2
          exact hd (Fin.ext (by omega))
        simp only [hne_idx, ↓reduceIte, treeBasisVec, treeSpinChain]
        set v₁ : ((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ :=
          (clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)).vec k₁
        set v₂ : ((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ :=
          (clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₂.val (Nat.le_of_lt_succ d₂.isLt)).vec k₂
        change dotProduct v₁ v₂ = 0
        set n := (L.leaves ∪ R.leaves).card
        set D₁ := chainDLabel (.node iL₁ iR₁ d₁)
        set D₂ := chainDLabel (.node iL₁ iR₁ d₂)
        have hDm1 : 2 * D₁ + _ = (L.leaves ∪ R.leaves).card :=
          two_mul_chainDLabel_add_m (T := .node L R) ⟨hL, hR, hdisj⟩ (.node iL₁ iR₁ d₁)
        have hDm2 : 2 * D₂ + _ = (L.leaves ∪ R.leaves).card :=
          two_mul_chainDLabel_add_m (T := .node L R) ⟨hL, hR, hdisj⟩ (.node iL₁ iR₁ d₂)
        have hDne : D₁ ≠ D₂ := by
          intro h; apply hd; apply Fin.ext
          simp only [D₁, D₂, chainDLabel] at h; omega
        have h1 := casimirB_symm (L.leaves ∪ R.leaves) v₁ v₂
        have hev1 := casimirB_on_spinChain hDm1
          (clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)) k₁
        have hev2 := casimirB_on_spinChain hDm2
          (clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₂.val (Nat.le_of_lt_succ d₂.isLt)) k₂
        change casimirB (L.leaves ∪ R.leaves) v₁ = _ at hev1
        change casimirB (L.leaves ∪ R.leaves) v₂ = _ at hev2
        rw [hev1, hev2, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
        have hlam_ne : ((1 / 2 : ℝ) * (D₂ : ℝ) * ((n : ℝ) + 1 - (D₂ : ℝ))) ≠
            ((1 / 2 : ℝ) * (D₁ : ℝ) * ((n : ℝ) + 1 - (D₁ : ℝ))) := by
          intro heq
          have hfact : ((D₂ : ℝ) - (D₁ : ℝ)) * ((n : ℝ) + 1 - (D₁ : ℝ) - (D₂ : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hfact with hdiff | hsum
          · exact hDne (by exact_mod_cast (show (D₁ : ℝ) = (D₂ : ℝ) by linarith))
          · have hle : D₁ + D₂ ≤ n := by omega
            have hler : (D₁ : ℝ) + (D₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
            linarith
        have h0 : (((1 / 2 : ℝ) * (D₂ : ℝ) * ((n : ℝ) + 1 - (D₂ : ℝ))) -
            ((1 / 2 : ℝ) * (D₁ : ℝ) * ((n : ℝ) + 1 - (D₁ : ℝ)))) * dotProduct v₁ v₂ = 0 := by
          linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hlam_ne)
    · -- Different `(iL₁, iR₁) ≠ (iL₂, iR₂)`: their tensor-product spans are orthogonal!
      have hne_idx : (⟨⟨_, .node iL₁ iR₁ d₁⟩, k₁⟩ : BasisIdx (.node L R)) ≠ ⟨⟨_, .node iL₂ iR₂ d₂⟩, k₂⟩ := by
        intro h
        have h1 : (⟨_, .node iL₁ iR₁ d₁⟩ : ChainIdx (.node L R)) = ⟨_, .node iL₂ iR₂ d₂⟩ := congr_arg Sigma.fst h
        have h2 := congr_arg (fun q => (chainIdxNodeEquiv L R q).1) h1
        exact hp h2
      simp only [hne_idx, ↓reduceIte, treeBasisVec, treeSpinChain]
      change dotProduct
        ((clebschGordanChain hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt)).vec k₁)
        ((clebschGordanChain hdisj (treeSpinChainLabel hL iL₂) (treeSpinChainLabel hR iR₂) d₂.val (Nat.le_of_lt_succ d₂.isLt)).vec k₂) = 0
      have hmem1 := clebschGordanChain_mem_span hdisj (treeSpinChainLabel hL iL₁) (treeSpinChainLabel hR iR₁) d₁.val (Nat.le_of_lt_succ d₁.isLt) k₁
      have hmem2 := clebschGordanChain_mem_span hdisj (treeSpinChainLabel hL iL₂) (treeSpinChainLabel hR iR₂) d₂.val (Nat.le_of_lt_succ d₂.isLt) k₂
      have hspan_orth : ∀ v₁ ∈ Submodule.span ℝ (Set.range fun p : Fin (_ + 1) × Fin (_ + 1) =>
            tensVec ((treeSpinChainLabel hL iL₁).vec p.1) ((treeSpinChainLabel hR iR₁).vec p.2)),
          ∀ v₂ ∈ Submodule.span ℝ (Set.range fun p : Fin (_ + 1) × Fin (_ + 1) =>
            tensVec ((treeSpinChainLabel hL iL₂).vec p.1) ((treeSpinChainLabel hR iR₂).vec p.2)),
          dotProduct v₁ v₂ = 0 := by
        intro v₁ hv₁
        refine Submodule.span_induction (p := fun x _ => ∀ v₂ ∈ _, dotProduct x v₂ = 0) ?_ ?_ ?_ ?_ hv₁
        · rintro _ ⟨⟨a₁, b₁⟩, rfl⟩ v₂ hv₂
          refine Submodule.span_induction (p := fun y _ => dotProduct _ y = 0) ?_ ?_ ?_ ?_ hv₂
          · rintro _ ⟨⟨a₂, b₂⟩, rfl⟩
            rw [dotProduct_tensVec hdisj]
            have hoL := treeBasisVec_orth L hL ⟨⟨_, iL₁⟩, a₁⟩ ⟨⟨_, iL₂⟩, a₂⟩
            have hoR := treeBasisVec_orth R hR ⟨⟨_, iR₁⟩, b₁⟩ ⟨⟨_, iR₂⟩, b₂⟩
            simp only [treeBasisVec, treeSpinChain] at hoL hoR
            by_cases hL_eq : (⟨_, iL₁⟩ : ChainIdx L) = ⟨_, iL₂⟩
            · have hR_ne : (⟨_, iR₁⟩ : ChainIdx R) ≠ ⟨_, iR₂⟩ := fun hR_eq => hp (Prod.ext hL_eq hR_eq)
              have hneR : (⟨⟨_, iR₁⟩, b₁⟩ : BasisIdx R) ≠ ⟨⟨_, iR₂⟩, b₂⟩ := fun h => hR_ne (congr_arg Sigma.fst h)
              simp only [hneR, ↓reduceIte] at hoR
              rw [hoR, mul_zero]
            · have hneL : (⟨⟨_, iL₁⟩, a₁⟩ : BasisIdx L) ≠ ⟨⟨_, iL₂⟩, a₂⟩ := fun h => hL_eq (congr_arg Sigma.fst h)
              simp only [hneL, ↓reduceIte] at hoL
              rw [hoL, zero_mul]
          · simp
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
        · intro v₂ _; simp
        · intro x y _ _ hx hy v₂ hv₂; rw [add_dotProduct, hx v₂ hv₂, hy v₂ hv₂, add_zero]
        · intro c x _ hx v₂ hv₂; rw [smul_dotProduct, smul_eq_mul, hx v₂ hv₂, mul_zero]
      exact hspan_orth _ hmem1 _ hmem2

/-- Dimension check: `Fintype.card (BasisIdx T) = 2 ^ T.leaves.card`. -/
lemma card_basisIdx : ∀ (T : MergeTree α), T.Valid →
    Fintype.card (BasisIdx T) = 2 ^ T.leaves.card
  | .leaf x, _ => by
    simp only [BasisIdx, Fintype.card_sigma, Fintype.card_fin, MergeTree.leaves, Finset.card_singleton, pow_one]
    rw [Fintype.sum_equiv (chainIdxLeafEquiv x) _ (fun _ => 2) (fun ⟨_, lbl⟩ => by cases lbl; rfl)]
    simp
  | .node L R, ⟨hL, hR, hdisj⟩ => by
    have ihL := card_basisIdx L hL
    have ihR := card_basisIdx R hR
    rw [MergeTree.leaves, Finset.card_union_of_disjoint hdisj, pow_add, ← ihL, ← ihR]
    simp only [BasisIdx, Fintype.card_sigma, Fintype.card_fin]
    have hCG_dim : ∀ m₁ m₂ : ℕ,
        ∑ d : Fin (min m₁ m₂ + 1), (m₁ + m₂ - 2 * d.val + 1) = (m₁ + 1) * (m₂ + 1) := by
      intro m₁ m₂
      wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
      · have hcomm := this m₂ m₁ (by omega)
        rw [min_comm, add_comm m₁ m₂, mul_comm (m₁ + 1) (m₂ + 1)]
        exact hcomm
      rw [min_eq_left hle]
      induction m₁ with
      | zero => simp
      | succ m₁ ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep : ∀ d : Fin (m₁ + 1), (m₁ + 1 + m₂ - 2 * d.val + 1) = (m₁ + m₂ - 2 * d.val + 1) + 1 := by
          intro d; have := d.isLt; omega
        simp only [Fin.val_castSucc, hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one, ih (by omega), Fin.val_last]
        have hlast : m₁ + 1 + m₂ - 2 * (m₁ + 1) + 1 = m₂ - m₁ := by omega
        rw [hlast]
        have hm1 : m₁ ≤ m₂ := by omega
        zify [hm1]; ring
    calc ∑ i : ChainIdx (.node L R), (chainM (.node L R) i + 1)
        = ∑ q : Σ (p : ChainIdx L × ChainIdx R), Fin (min (chainM L p.1) (chainM R p.2) + 1),
            (chainM L q.1.1 + chainM R q.1.2 - 2 * q.2.val + 1) := by
          exact Fintype.sum_equiv (chainIdxNodeEquiv L R) _ _ (fun ⟨_, lbl⟩ => by cases lbl; rfl)
      _ = ∑ p : ChainIdx L × ChainIdx R, ∑ d : Fin (min (chainM L p.1) (chainM R p.2) + 1),
            (chainM L p.1 + chainM R p.2 - 2 * d.val + 1) := by
          exact Fintype.sum_sigma _
      _ = ∑ p : ChainIdx L × ChainIdx R, (chainM L p.1 + 1) * (chainM R p.2 + 1) := by
          refine Finset.sum_congr rfl fun p _ => hCG_dim _ _
      _ = (∑ iL : ChainIdx L, (chainM L iL + 1)) * (∑ iR : ChainIdx R, (chainM R iR + 1)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun iL _ => ?_
          rw [Finset.mul_sum]

/-- Construct the `OrthonormalBasis (BasisIdx T) ℝ (EuclideanSpace ℝ (T.leaves → Bool))`! -/
noncomputable def treeOrthonormalBasis (T : MergeTree α) (hT : T.Valid) :
    OrthonormalBasis (BasisIdx T) ℝ (EuclideanSpace ℝ (T.leaves → Bool)) := by
  have horth : Orthonormal ℝ (fun idx : BasisIdx T => WithLp.toLp 2 (treeBasisVec T hT idx)) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [star_trivial, dotProduct_comm] using treeBasisVec_orth T hT a b
  refine OrthonormalBasis.mk horth (le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm)
  rw [finrank_span_eq_card horth.linearIndependent, card_basisIdx T hT]
  simp [Fintype.card_bool]

/-- Subtree Casimir extended to the full space `(B → Bool) → ℝ` (`S ⊆ B`). -/
noncomputable def casimirSub {S B : Finset α} (hSB : S ⊆ B) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, (f η - f (η ∘ Equiv.swap ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩))

lemma casimirSub_add {S B : Finset α} (hSB : S ⊆ B) (f g : (B → Bool) → ℝ) :
    casimirSub hSB (f + g) = casimirSub hSB f + casimirSub hSB g := by
  ext η; simp only [casimirSub, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma casimirSub_smul {S B : Finset α} (hSB : S ⊆ B) (c : ℝ) (f : (B → Bool) → ℝ) :
    casimirSub hSB (c • f) = c • casimirSub hSB f := by
  ext η; simp only [casimirSub, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma casimirSub_zero {S B : Finset α} (hSB : S ⊆ B) : casimirSub hSB (0 : (B → Bool) → ℝ) = 0 := by
  ext η; simp [casimirSub]

lemma casimirSub_tensVec_left {S B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hSB₁ : S ⊆ B₁)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    casimirSub (hSB₁.trans Finset.subset_union_left) (tensVec u w) = tensVec (casimirSub hSB₁ u) w := by
  ext η
  simp only [casimirSub, tensVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hL : (fun z : B₁ => (η ∘ Equiv.swap ⟨x.1, Finset.mem_union_left B₂ (hSB₁ x.2)⟩
        ⟨y.1, Finset.mem_union_left B₂ (hSB₁ y.2)⟩) ⟨z.1, Finset.mem_union_left B₂ z.2⟩) =
      (fun z : B₁ => η ⟨z.1, Finset.mem_union_left B₂ z.2⟩) ∘ Equiv.swap ⟨x.1, hSB₁ x.2⟩ ⟨y.1, hSB₁ y.2⟩ := by
    ext ⟨z, hz⟩
    by_cases hzx : z = x.1
    · subst hzx; simp [Function.comp]
    · by_cases hzy : z = y.1
      · subst hzy; simp [Function.comp]
      · have hne1 : (⟨z, Finset.mem_union_left B₂ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨x.1, Finset.mem_union_left B₂ (hSB₁ x.2)⟩ := by
          intro h; exact hzx (congr_arg Subtype.val h)
        have hne2 : (⟨z, Finset.mem_union_left B₂ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨y.1, Finset.mem_union_left B₂ (hSB₁ y.2)⟩ := by
          intro h; exact hzy (congr_arg Subtype.val h)
        have hne1' : (⟨z, hz⟩ : B₁) ≠ ⟨x.1, hSB₁ x.2⟩ := by intro h; exact hzx (congr_arg Subtype.val h)
        have hne2' : (⟨z, hz⟩ : B₁) ≠ ⟨y.1, hSB₁ y.2⟩ := by intro h; exact hzy (congr_arg Subtype.val h)
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
  have hR : (fun z : B₂ => (η ∘ Equiv.swap ⟨x.1, Finset.mem_union_left B₂ (hSB₁ x.2)⟩
        ⟨y.1, Finset.mem_union_left B₂ (hSB₁ y.2)⟩) ⟨z.1, Finset.mem_union_right B₁ z.2⟩) =
      (fun z : B₂ => η ⟨z.1, Finset.mem_union_right B₁ z.2⟩) := by
    ext ⟨z, hz⟩
    have hzx : z ≠ x.1 := fun h => Finset.disjoint_left.mp hdisj (hSB₁ x.2) (h ▸ hz)
    have hzy : z ≠ y.1 := fun h => Finset.disjoint_left.mp hdisj (hSB₁ y.2) (h ▸ hz)
    have hne1 : (⟨z, Finset.mem_union_right B₁ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨x.1, Finset.mem_union_left B₂ (hSB₁ x.2)⟩ := by
      intro h; exact hzx (congr_arg Subtype.val h)
    have hne2 : (⟨z, Finset.mem_union_right B₁ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨y.1, Finset.mem_union_left B₂ (hSB₁ y.2)⟩ := by
      intro h; exact hzy (congr_arg Subtype.val h)
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hL, hR]; ring

lemma casimirSub_tensVec_right {S B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hSB₂ : S ⊆ B₂)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    casimirSub (hSB₂.trans Finset.subset_union_right) (tensVec u w) = tensVec u (casimirSub hSB₂ w) := by
  ext η
  simp only [casimirSub, tensVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hL : (fun z : B₁ => (η ∘ Equiv.swap ⟨x.1, Finset.mem_union_right B₁ (hSB₂ x.2)⟩
        ⟨y.1, Finset.mem_union_right B₁ (hSB₂ y.2)⟩) ⟨z.1, Finset.mem_union_left B₂ z.2⟩) =
      (fun z : B₁ => η ⟨z.1, Finset.mem_union_left B₂ z.2⟩) := by
    ext ⟨z, hz⟩
    have hzx : z ≠ x.1 := fun h => Finset.disjoint_right.mp hdisj (hSB₂ x.2) (h ▸ hz)
    have hzy : z ≠ y.1 := fun h => Finset.disjoint_right.mp hdisj (hSB₂ y.2) (h ▸ hz)
    have hne1 : (⟨z, Finset.mem_union_left B₂ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨x.1, Finset.mem_union_right B₁ (hSB₂ x.2)⟩ := by
      intro h; exact hzx (congr_arg Subtype.val h)
    have hne2 : (⟨z, Finset.mem_union_left B₂ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨y.1, Finset.mem_union_right B₁ (hSB₂ y.2)⟩ := by
      intro h; exact hzy (congr_arg Subtype.val h)
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hR : (fun z : B₂ => (η ∘ Equiv.swap ⟨x.1, Finset.mem_union_right B₁ (hSB₂ x.2)⟩
        ⟨y.1, Finset.mem_union_right B₁ (hSB₂ y.2)⟩) ⟨z.1, Finset.mem_union_right B₁ z.2⟩) =
      (fun z : B₂ => η ⟨z.1, Finset.mem_union_right B₁ z.2⟩) ∘ Equiv.swap ⟨x.1, hSB₂ x.2⟩ ⟨y.1, hSB₂ y.2⟩ := by
    ext ⟨z, hz⟩
    by_cases hzx : z = x.1
    · subst hzx; simp [Function.comp]
    · by_cases hzy : z = y.1
      · subst hzy; simp [Function.comp]
      · have hne1 : (⟨z, Finset.mem_union_right B₁ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨x.1, Finset.mem_union_right B₁ (hSB₂ x.2)⟩ := by
          intro h; exact hzx (congr_arg Subtype.val h)
        have hne2 : (⟨z, Finset.mem_union_right B₁ hz⟩ : (B₁ ∪ B₂ : Finset α)) ≠ ⟨y.1, Finset.mem_union_right B₁ (hSB₂ y.2)⟩ := by
          intro h; exact hzy (congr_arg Subtype.val h)
        have hne1' : (⟨z, hz⟩ : B₂) ≠ ⟨x.1, hSB₂ x.2⟩ := by intro h; exact hzx (congr_arg Subtype.val h)
        have hne2' : (⟨z, hz⟩ : B₂) ≠ ⟨y.1, hSB₂ y.2⟩ := by intro h; exact hzy (congr_arg Subtype.val h)
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
  rw [hL, hR]; ring

/-- Weighted subtree Casimir operator on `(B → Bool) → ℝ` for any `T` with `T.leaves ⊆ B`. -/
noncomputable def weightedCasimirOp (c : MergeTree α → ℝ) :
    (T : MergeTree α) → {B : Finset α} → (T.leaves ⊆ B) → ((B → Bool) → ℝ) → ((B → Bool) → ℝ)
  | .leaf _, _, _, _ => 0
  | .node L R, _, hB, f =>
    (c (.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ))) • casimirSub hB f +
    weightedCasimirOp c L (Finset.subset_union_left.trans hB) f +
    weightedCasimirOp c R (Finset.subset_union_right.trans hB) f

/-- Weighted subtree defect sum `∑_{S subtree of T} c S * chainD S`. -/
def subtreeDefectSumLabel (c : MergeTree α → ℝ) : {T : MergeTree α} → {m : ℕ} → ChainLabel T m → ℝ
  | _, _, .leaf _ => 0
  | .node L R, _, .node iL iR d =>
    c (.node L R) * (chainDLabel (.node iL iR d) : ℝ) +
    subtreeDefectSumLabel c iL + subtreeDefectSumLabel c iR

def subtreeDefectSum (c : MergeTree α → ℝ) (T : MergeTree α) (i : ChainIdx T) : ℝ :=
  subtreeDefectSumLabel c i.2

/-- Exact eigenvalue of `weightedCasimirOp c T (Finset.Subset.refl _)` on `treeBasisVec T hT idx`! -/
noncomputable def subtreeCasimirEigLabel (c : MergeTree α → ℝ) : {T : MergeTree α} → {m : ℕ} → ChainLabel T m → ℝ
  | _, _, .leaf _ => 0
  | .node L R, _, .node iL iR d =>
    let D := chainDLabel (.node iL iR d)
    let n := (L.leaves ∪ R.leaves).card
    c (.node L R) * (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D : ℝ) * ((n : ℝ) + 1 - (D : ℝ))) +
    subtreeCasimirEigLabel c iL + subtreeCasimirEigLabel c iR

noncomputable def subtreeCasimirEig (c : MergeTree α → ℝ) (T : MergeTree α) (i : ChainIdx T) : ℝ :=
  subtreeCasimirEigLabel c i.2

lemma subtreeDefectSumLabel_le_subtreeCasimirEigLabel (c : MergeTree α → ℝ) (hc : ∀ S, 0 ≤ c S) :
    ∀ {T : MergeTree α}, T.Valid → ∀ {m : ℕ} (lbl : ChainLabel T m),
      subtreeDefectSumLabel c lbl ≤ subtreeCasimirEigLabel c lbl
  | .leaf _, _, _, .leaf _ => le_rfl
  | .node L R, ⟨hL, hR, hdisj⟩, _, .node iL iR d => by
    have ihL := subtreeDefectSumLabel_le_subtreeCasimirEigLabel c hc hL iL
    have ihR := subtreeDefectSumLabel_le_subtreeCasimirEigLabel c hc hR iR
    simp only [subtreeDefectSumLabel, subtreeCasimirEigLabel]
    set D := chainDLabel (.node iL iR d)
    set n := (L.leaves ∪ R.leaves).card
    have hDm := two_mul_chainDLabel_add_m (T := .node L R) ⟨hL, hR, hdisj⟩ (.node iL iR d)
    have h2D : 2 * D ≤ n := by simp only [MergeTree.leaves] at hDm; omega
    have hterm : c (.node L R) * (D : ℝ) ≤
        c (.node L R) * (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D : ℝ) * ((n : ℝ) + 1 - (D : ℝ))) := by
      by_cases hn0 : n = 0
      · have hD0 : D = 0 := by omega
        simp [hD0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2Dr : 2 * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2D
        have hmid : (D : ℝ) ≤ (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D : ℝ) * ((n : ℝ) + 1 - (D : ℝ))) := by
          rw [show (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D : ℝ) * ((n : ℝ) + 1 - (D : ℝ))) =
            (2 * (D : ℝ) * ((n : ℝ) + 1 - (D : ℝ))) / (n : ℝ) by ring, le_div_iff₀ hn_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) D]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmid (hc _)
    linarith

lemma subtreeDefectSum_le_subtreeCasimirEig (c : MergeTree α → ℝ) (hc : ∀ S, 0 ≤ c S)
    (T : MergeTree α) (hT : T.Valid) (i : ChainIdx T) :
    subtreeDefectSum c T i ≤ subtreeCasimirEig c T i :=
  subtreeDefectSumLabel_le_subtreeCasimirEigLabel c hc hT i.2

lemma weightedCasimirOp_add (c : MergeTree α → ℝ) :
    ∀ (T : MergeTree α) {B : Finset α} (hB : T.leaves ⊆ B) (f g : (B → Bool) → ℝ),
      weightedCasimirOp c T hB (f + g) = weightedCasimirOp c T hB f + weightedCasimirOp c T hB g
  | .leaf _, _, _, _, _ => by simp [weightedCasimirOp]
  | .node L R, _, hB, f, g => by
    simp only [weightedCasimirOp, casimirSub_add, smul_add,
      weightedCasimirOp_add c L, weightedCasimirOp_add c R]
    abel

lemma weightedCasimirOp_smul (c : MergeTree α → ℝ) :
    ∀ (T : MergeTree α) {B : Finset α} (hB : T.leaves ⊆ B) (r : ℝ) (f : (B → Bool) → ℝ),
      weightedCasimirOp c T hB (r • f) = r • weightedCasimirOp c T hB f
  | .leaf _, _, _, _, _ => by simp [weightedCasimirOp]
  | .node L R, _, hB, r, f => by
    simp only [weightedCasimirOp, casimirSub_smul, smul_add, smul_comm r,
      weightedCasimirOp_smul c L, weightedCasimirOp_smul c R]

lemma weightedCasimirOp_tensVec_left (c : MergeTree α → ℝ) :
    ∀ (T : MergeTree α) {B₁ B₂ : Finset α} (_hdisj : Disjoint B₁ B₂) (hB₁ : T.leaves ⊆ B₁)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      weightedCasimirOp c T (hB₁.trans Finset.subset_union_left) (tensVec u w) =
        tensVec (weightedCasimirOp c T hB₁ u) w
  | .leaf _, _, _, _, _, _, _ => by ext η; simp [weightedCasimirOp, tensVec]
  | .node L R, _, _, hdisj, hB₁, u, w => by
    simp only [weightedCasimirOp]
    rw [casimirSub_tensVec_left hdisj hB₁,
      weightedCasimirOp_tensVec_left c L hdisj (Finset.subset_union_left.trans hB₁),
      weightedCasimirOp_tensVec_left c R hdisj (Finset.subset_union_right.trans hB₁)]
    ext η; simp only [Pi.add_apply, Pi.smul_apply, tensVec, smul_eq_mul]; ring

lemma weightedCasimirOp_tensVec_right (c : MergeTree α → ℝ) :
    ∀ (T : MergeTree α) {B₁ B₂ : Finset α} (_hdisj : Disjoint B₁ B₂) (hB₂ : T.leaves ⊆ B₂)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      weightedCasimirOp c T (hB₂.trans Finset.subset_union_right) (tensVec u w) =
        tensVec u (weightedCasimirOp c T hB₂ w)
  | .leaf _, _, _, _, _, _, _ => by ext η; simp [weightedCasimirOp, tensVec]
  | .node L R, _, _, hdisj, hB₂, u, w => by
    simp only [weightedCasimirOp]
    rw [casimirSub_tensVec_right hdisj hB₂,
      weightedCasimirOp_tensVec_right c L hdisj (Finset.subset_union_left.trans hB₂),
      weightedCasimirOp_tensVec_right c R hdisj (Finset.subset_union_right.trans hB₂)]
    ext η; simp only [Pi.add_apply, Pi.smul_apply, tensVec, smul_eq_mul]; ring

/-- Every `treeBasisVec T hT idx` is an exact eigenvector of `weightedCasimirOp c T (Finset.Subset.refl _)`
with eigenvalue `subtreeCasimirEig c T idx.1`! -/
lemma weightedCasimirOp_treeBasisVec (c : MergeTree α → ℝ) :
    ∀ (T : MergeTree α) (hT : T.Valid) (idx : BasisIdx T),
      weightedCasimirOp c T (Finset.Subset.refl _) (treeBasisVec T hT idx) =
        subtreeCasimirEig c T idx.1 • treeBasisVec T hT idx
  | .leaf _, _, ⟨⟨_, .leaf _⟩, _⟩ => by simp [weightedCasimirOp, subtreeCasimirEig, subtreeCasimirEigLabel]
  | .node L R, ⟨hL, hR, hdisj⟩, ⟨⟨_, .node iL iR d⟩, k⟩ => by
    have ihL : ∀ a : Fin (_ + 1),
        weightedCasimirOp c L (Finset.Subset.refl _) ((treeSpinChainLabel hL iL).vec a) =
          subtreeCasimirEigLabel c iL • (treeSpinChainLabel hL iL).vec a :=
      fun a => weightedCasimirOp_treeBasisVec c L hL ⟨⟨_, iL⟩, a⟩
    have ihR : ∀ b : Fin (_ + 1),
        weightedCasimirOp c R (Finset.Subset.refl _) ((treeSpinChainLabel hR iR).vec b) =
          subtreeCasimirEigLabel c iR • (treeSpinChainLabel hR iR).vec b :=
      fun b => weightedCasimirOp_treeBasisVec c R hR ⟨⟨_, iR⟩, b⟩
    have hmem := clebschGordanChain_mem_span hdisj (treeSpinChainLabel hL iL) (treeSpinChainLabel hR iR) d.val (Nat.le_of_lt_succ d.isLt) k
    have hL_act : ∀ v ∈ Submodule.span ℝ (Set.range fun p : Fin (_ + 1) × Fin (_ + 1) =>
          tensVec ((treeSpinChainLabel hL iL).vec p.1) ((treeSpinChainLabel hR iR).vec p.2)),
        weightedCasimirOp c L (Finset.subset_union_left.trans (Finset.Subset.refl _)) v = subtreeCasimirEigLabel c iL • v := by
      intro v hv
      refine Submodule.span_induction (p := fun x _ => weightedCasimirOp c L _ x = subtreeCasimirEigLabel c iL • x) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        rw [show (Finset.subset_union_left.trans (Finset.Subset.refl _) : L.leaves ⊆ L.leaves ∪ R.leaves) =
          ((Finset.Subset.refl _).trans Finset.subset_union_left) from rfl,
          weightedCasimirOp_tensVec_left c L hdisj (Finset.Subset.refl _), ihL a]
        ext η; simp [tensVec, mul_assoc]
      · rw [← zero_smul ℝ (0 : ((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ), weightedCasimirOp_smul]; simp
      · intro x y _ _ hx hy; rw [weightedCasimirOp_add, hx, hy, smul_add]
      · intro r x _ hx; rw [weightedCasimirOp_smul, hx, smul_comm]
    have hR_act : ∀ v ∈ Submodule.span ℝ (Set.range fun p : Fin (_ + 1) × Fin (_ + 1) =>
          tensVec ((treeSpinChainLabel hL iL).vec p.1) ((treeSpinChainLabel hR iR).vec p.2)),
        weightedCasimirOp c R (Finset.subset_union_right.trans (Finset.Subset.refl _)) v = subtreeCasimirEigLabel c iR • v := by
      intro v hv
      refine Submodule.span_induction (p := fun x _ => weightedCasimirOp c R _ x = subtreeCasimirEigLabel c iR • x) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        rw [show (Finset.subset_union_right.trans (Finset.Subset.refl _) : R.leaves ⊆ L.leaves ∪ R.leaves) =
          ((Finset.Subset.refl _).trans Finset.subset_union_right) from rfl,
          weightedCasimirOp_tensVec_right c R hdisj (Finset.Subset.refl _), ihR b]
        ext η; simp [tensVec]; ring
      · rw [← zero_smul ℝ (0 : ((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ), weightedCasimirOp_smul]; simp
      · intro x y _ _ hx hy; rw [weightedCasimirOp_add, hx, hy, smul_add]
      · intro r x _ hx; rw [weightedCasimirOp_smul, hx, smul_comm]
    simp only [weightedCasimirOp, subtreeCasimirEig, subtreeCasimirEigLabel, treeBasisVec, treeSpinChain]
    set v : ((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ :=
      (clebschGordanChain hdisj (treeSpinChainLabel hL iL) (treeSpinChainLabel hR iR) d.val (Nat.le_of_lt_succ d.isLt)).vec k
    have hDm : 2 * chainDLabel (.node iL iR d) + _ = (L.leaves ∪ R.leaves).card :=
      two_mul_chainDLabel_add_m (T := .node L R) ⟨hL, hR, hdisj⟩ (.node iL iR d)
    have htop := casimirB_on_spinChain hDm
      (clebschGordanChain hdisj (treeSpinChainLabel hL iL) (treeSpinChainLabel hR iR) d.val (Nat.le_of_lt_succ d.isLt)) k
    change casimirB (L.leaves ∪ R.leaves) v = _ at htop
    have hcas_act : casimirSub (Finset.Subset.refl _ : (L.leaves ∪ R.leaves) ⊆ (L.leaves ∪ R.leaves)) v =
        casimirB (L.leaves ∪ R.leaves) v := rfl
    change (c (.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ))) •
        casimirSub (Finset.Subset.refl _ : (L.leaves ∪ R.leaves) ⊆ (L.leaves ∪ R.leaves)) v +
      weightedCasimirOp c L (Finset.subset_union_left.trans (Finset.Subset.refl _)) v +
      weightedCasimirOp c R (Finset.subset_union_right.trans (Finset.Subset.refl _)) v =
      (c (.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ)) *
        ((1 / 2 : ℝ) * (chainDLabel (.node iL iR d) : ℝ) *
          (((L.leaves ∪ R.leaves).card : ℝ) + 1 - (chainDLabel (.node iL iR d) : ℝ))) +
        subtreeCasimirEigLabel c iL + subtreeCasimirEigLabel c iR) • v
    rw [hcas_act, htop, hL_act v hmem, hR_act v hmem, smul_smul, ← add_smul, ← add_smul]

/-- Diagonalized quadratic form inequality on `T.leaves`:
`∑ idx, subtreeDefectSum c T idx.1 * ⟨b idx, v⟩^2 ≤ dotProduct v (weightedCasimirOp c T (Finset.Subset.refl _) v)`. -/
theorem subtreeDefectSum_le_weightedCasimirQuad (c : MergeTree α → ℝ) (hc : ∀ S, 0 ≤ c S)
    (T : MergeTree α) (hT : T.Valid) (v : EuclideanSpace ℝ (T.leaves → Bool)) :
    ∑ idx : BasisIdx T, subtreeDefectSum c T idx.1 * (inner ℝ (treeOrthonormalBasis T hT idx) v) ^ 2 ≤
      dotProduct v.ofLp (weightedCasimirOp c T (Finset.Subset.refl _) v.ofLp) := by
  let b := treeOrthonormalBasis T hT
  have hv_exp : v = ∑ idx : BasisIdx T, inner ℝ (b idx) v • b idx := (b.sum_repr' v).symm
  have hW_v : weightedCasimirOp c T (Finset.Subset.refl _) v.ofLp =
      ∑ idx : BasisIdx T, (subtreeCasimirEig c T idx.1 * inner ℝ (b idx) v) • treeBasisVec T hT idx := by
    have hv_of : v.ofLp = ∑ idx : BasisIdx T, inner ℝ (b idx) v • treeBasisVec T hT idx := by
      conv_lhs => rw [hv_exp]
      simp [b, treeOrthonormalBasis, WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hv_of]
    have hsum_op : ∀ (s : Finset (BasisIdx T)) (g : BasisIdx T → (T.leaves → Bool) → ℝ),
        weightedCasimirOp c T (Finset.Subset.refl _) (∑ i ∈ s, g i) = ∑ i ∈ s, weightedCasimirOp c T (Finset.Subset.refl _) (g i) := by
      intro s g; induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : (T.leaves → Bool) → ℝ),
          weightedCasimirOp_smul]; simp
      | cons a s ha ih => rw [Finset.sum_cons, weightedCasimirOp_add, ih, Finset.sum_cons]
    rw [hsum_op]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [weightedCasimirOp_smul, weightedCasimirOp_treeBasisVec, smul_smul, mul_comm]
  have hdot : dotProduct v.ofLp (weightedCasimirOp c T (Finset.Subset.refl _) v.ofLp) =
      ∑ idx : BasisIdx T, subtreeCasimirEig c T idx.1 * (inner ℝ (b idx) v) ^ 2 := by
    rw [hW_v, dotProduct_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hin : dotProduct v.ofLp (treeBasisVec T hT idx) = inner ℝ (b idx) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [b, treeOrthonormalBasis, star_trivial]
    rw [hin]; ring
  rw [hdot]
  refine Finset.sum_le_sum fun idx _ => ?_
  exact mul_le_mul_of_nonneg_right (subtreeDefectSum_le_subtreeCasimirEig c hc T hT idx.1) (sq_nonneg _)

/-- Merge-node energy `treeEnergy w T i = ∑_{v internal} w v * d_v`. -/
def treeEnergyLabel (w : MergeTree α → ℝ) : {T : MergeTree α} → {m : ℕ} → ChainLabel T m → ℝ
  | _, _, .leaf _ => 0
  | .node L R, _, .node iL iR d =>
    treeEnergyLabel w iL + treeEnergyLabel w iR + w (.node L R) * (d.val : ℝ)

def treeEnergy (w : MergeTree α → ℝ) (T : MergeTree α) (i : ChainIdx T) : ℝ :=
  treeEnergyLabel w i.2

/-- Product of geometric series bounds `∏_{v internal} 1 / (1 - exp (-w v))`. -/
noncomputable def treeGeomProd (w : MergeTree α → ℝ) : MergeTree α → ℝ
  | .leaf _ => 1
  | .node L R => treeGeomProd w L * treeGeomProd w R * (1 / (1 - Real.exp (-w (.node L R))))

omit [DecidableEq α] in
lemma treeGeomProd_pos (w : MergeTree α → ℝ) (hw : ∀ S, 0 < w S) :
    ∀ T : MergeTree α, 0 < treeGeomProd w T
  | .leaf _ => by simp [treeGeomProd]
  | .node L R => by
    simp only [treeGeomProd]
    have h1 : Real.exp (-w (.node L R)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw _))
    exact mul_pos (mul_pos (treeGeomProd_pos w hw L) (treeGeomProd_pos w hw R)) (div_pos one_pos (by linarith))

omit [DecidableEq α] in
/-- Geometric series bound on the sum over all chain labels `ChainIdx T`. -/
lemma sum_exp_neg_treeEnergy_le (w : MergeTree α → ℝ) (hw : ∀ S, 0 < w S) :
    ∀ T : MergeTree α, ∑ i : ChainIdx T, Real.exp (-treeEnergy w T i) ≤ treeGeomProd w T
  | .leaf x => by
    rw [Fintype.sum_equiv (chainIdxLeafEquiv x) _ (fun _ => (1 : ℝ)) (fun ⟨_, lbl⟩ => by
      cases lbl; simp [treeEnergy, treeEnergyLabel])]
    simp [treeGeomProd]
  | .node L R => by
    have ihL := sum_exp_neg_treeEnergy_le w hw L
    have ihR := sum_exp_neg_treeEnergy_le w hw R
    have hsum_sig : ∑ i : ChainIdx (.node L R), Real.exp (-treeEnergy w (.node L R) i) =
        ∑ p : ChainIdx L × ChainIdx R,
          (Real.exp (-treeEnergy w L p.1) * Real.exp (-treeEnergy w R p.2)) *
            ∑ d : Fin (min (chainM L p.1) (chainM R p.2) + 1), Real.exp (-(w (.node L R) * (d.val : ℝ))) := by
      rw [Fintype.sum_equiv (chainIdxNodeEquiv L R) _
        (fun q => Real.exp (-(treeEnergy w L q.1.1 + treeEnergy w R q.1.2 + w (.node L R) * (q.2.val : ℝ))))
        (fun ⟨_, lbl⟩ => by cases lbl; rfl)]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hgeom : ∀ M : ℕ, ∑ d : Fin (M + 1), Real.exp (-(w (.node L R) * (d.val : ℝ))) ≤
        1 / (1 - Real.exp (-w (.node L R))) := by
      intro M
      set r := Real.exp (-w (.node L R))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw _))
      have hpow : ∑ d : Fin (M + 1), Real.exp (-(w (.node L R) * (d.val : ℝ))) =
          ∑ d ∈ Finset.range (M + 1), r ^ d := by
        rw [Fin.sum_univ_eq_sum_range (fun d => Real.exp (-(w (.node L R) * (d : ℝ))))]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, geom_sum_eq hr1.ne, one_div]
      rw [div_eq_mul_inv, show (r ^ (M + 1) - 1) * (r - 1)⁻¹ = (1 - r ^ (M + 1)) * (1 - r)⁻¹ by
        have hne : (1 - r) ≠ 0 := by linarith
        have hne' : (r - 1) ≠ 0 := by linarith
        field_simp; ring]
      have hle : 1 - r ^ (M + 1) ≤ 1 := by linarith [pow_nonneg hr0 (M + 1)]
      have hinv : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith
    rw [hsum_sig, treeGeomProd]
    calc ∑ p : ChainIdx L × ChainIdx R,
          (Real.exp (-treeEnergy w L p.1) * Real.exp (-treeEnergy w R p.2)) *
            ∑ d : Fin (min (chainM L p.1) (chainM R p.2) + 1), Real.exp (-(w (.node L R) * (d.val : ℝ)))
        ≤ ∑ p : ChainIdx L × ChainIdx R,
            (Real.exp (-treeEnergy w L p.1) * Real.exp (-treeEnergy w R p.2)) *
              (1 / (1 - Real.exp (-w (.node L R)))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact mul_le_mul_of_nonneg_left (hgeom _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = (∑ iL : ChainIdx L, Real.exp (-treeEnergy w L iL)) *
          (∑ iR : ChainIdx R, Real.exp (-treeEnergy w R iR)) *
          (1 / (1 - Real.exp (-w (.node L R)))) := by
          rw [← Finset.sum_mul]
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun iL _ => ?_
          rw [Finset.mul_sum]
      _ ≤ treeGeomProd w L * treeGeomProd w R * (1 / (1 - Real.exp (-w (.node L R)))) := by
          have h1 : Real.exp (-w (.node L R)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw _))
          have hprod : (∑ iL : ChainIdx L, Real.exp (-treeEnergy w L iL)) *
              (∑ iR : ChainIdx R, Real.exp (-treeEnergy w R iR)) ≤ treeGeomProd w L * treeGeomProd w R :=
            mul_le_mul ihL ihR (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (treeGeomProd_pos w hw L).le
          exact mul_le_mul_of_nonneg_right hprod (div_nonneg zero_le_one (by linarith))

/-- Full basis trace upper bound:
`∑ idx : BasisIdx T, exp (-treeEnergy w T idx.1) ≤ (T.leaves.card + 1) * treeGeomProd w T`. -/
theorem sum_basisIdx_exp_neg_treeEnergy_le (w : MergeTree α → ℝ) (hw : ∀ S, 0 < w S)
    (T : MergeTree α) (hT : T.Valid) :
    ∑ idx : BasisIdx T, Real.exp (-treeEnergy w T idx.1) ≤
      ((T.leaves.card : ℝ) + 1) * treeGeomProd w T := by
  have h1 : ∑ idx : BasisIdx T, Real.exp (-treeEnergy w T idx.1) =
      ∑ i : ChainIdx T, ((chainM T i + 1 : ℕ) : ℝ) * Real.exp (-treeEnergy w T i) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  calc ∑ i : ChainIdx T, ((chainM T i + 1 : ℕ) : ℝ) * Real.exp (-treeEnergy w T i)
      ≤ ∑ i : ChainIdx T, ((T.leaves.card : ℝ) + 1) * Real.exp (-treeEnergy w T i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hDm := two_mul_chainD_add_chainM T hT i
        have hle : ((chainM T i + 1 : ℕ) : ℝ) ≤ (T.leaves.card : ℝ) + 1 := by
          have : chainM T i + 1 ≤ T.leaves.card + 1 := by omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = ((T.leaves.card : ℝ) + 1) * ∑ i : ChainIdx T, Real.exp (-treeEnergy w T i) := by
        rw [Finset.mul_sum]
    _ ≤ ((T.leaves.card : ℝ) + 1) * treeGeomProd w T :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_treeEnergy_le w hw T) (by positivity)

end MergeTreeDecomp

end Conjectures.EdgePublic.FerroThermalTraceUniformBound
