import Mathlib
import Conjectures.Collatz.MomentWindowCost

open Finset Filter

namespace WindowMix
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma orthogonal (x y : ι → ZMod m) :
    (∑ k : ι → ZMod m, ZMod.stdAddChar (∑ i, k i * x i) *
        ZMod.stdAddChar (-(∑ i, k i * y i))) =
      if x = y then (Fintype.card (ι → ZMod m) : ℂ) else 0 := by
  have prod (a : ι → ZMod m) (s : Finset ι) :
      ZMod.stdAddChar (∑ i ∈ s, a i) = ∏ i ∈ s, ZMod.stdAddChar (a i) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
  have iden (k : ι → ZMod m) :
      ZMod.stdAddChar (∑ i, k i * x i) * ZMod.stdAddChar (-(∑ i, k i * y i)) =
        ∏ i, ZMod.stdAddChar (k i * (x i - y i)) := by
    simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sum_sub_distrib, ← mul_sub,prod]
  simp_rw [iden]
  rw [← Fintype.prod_sum (fun i (r : ZMod m) => ZMod.stdAddChar (r * (x i - y i)))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
  split
  · subst y
    simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi,sub_eq_zero])

private noncomputable def coeff (p : (ι → ZMod m) → ℝ) (k : ι → ZMod m) :=
  ∑ x, (p x : ℂ) * ZMod.stdAddChar (∑ i, k i * x i)

/-- The sum of the nonconstant Fourier magnitudes controls total L¹ error,
with constant one in every dimension. -/
private lemma variation (p : (ι → ZMod m) → ℝ) (hp : ∑ x, p x = 1) :
    (∑ y, |p y - 1 / (Fintype.card (ι → ZMod m) : ℝ)|) ≤
      ∑ k ∈ univ.erase (0 : ι → ZMod m), ‖coeff p k‖ := by
  let D : ℝ := Fintype.card (ι → ZMod m)
  have pos : 0 < D := by unfold D; positivity
  let R := ∑ k ∈ univ.erase (0 : ι → ZMod m), ‖coeff p k‖
  refine le_trans (b := ∑ _ : ι → ZMod m, R / D) (sum_le_sum ?_) ?_
  · intro y _
    let f := fun k : ι → ZMod m => coeff p k * ZMod.stdAddChar (-(∑ i, k i * y i))
    have inv : ∑ k, f k = p y * (D:ℂ) := by
      unfold f coeff
      simp only [sum_mul,mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, orthogonal]
      simp [D]
    have z : f 0 = 1 := by
      simp [f,coeff, AddChar.map_zero_eq_one, ← Complex.ofReal_sum, hp]
    have est := norm_sum_le (univ.erase 0) f
    rw [← sum_erase_add _ f (mem_univ 0), z] at inv
    rw [eq_sub_of_add_eq inv] at est
    have idc : p y * (D : ℂ) - 1 = ((p y * D - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [idc,Complex.norm_real,Real.norm_eq_abs] at est
    simp only [f,norm_mul,AddChar.norm_apply,mul_one] at est
    apply (le_div_iff₀ pos).mpr
    rw [← abs_of_pos pos,← abs_mul,sub_mul,div_mul_cancel₀ _ pos.ne']
    exact est
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel₀ R pos.ne')

private lemma window (C v : ℕ → ℝ) (a δ : ℝ) (hd : 0 < δ)
    (zero : C 0 = 1) (mono : Monotone C) (sub : ∀ s j, C (s+j) ≤ C s * C j)
    (slow : Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) atTop (nhds 0))
    (ha : 0 ≤ a) (lt : a < 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (step : ∀ s, v (s+1) ≤ a*v s + Real.sqrt (Real.sqrt ((C (s+1)-C s) / C (s+1)))) :
    ∀ᶠ N : ℕ in atTop, ∀ u, (∑ j ∈ range N, v (u+j+1)) ≤ δ * N := by
  have lim : Tendsto (fun N : ℕ => a/(N:ℝ) +
      Real.sqrt (Real.sqrt (Real.log (C N) / N))) atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat a).add slow.sqrt.sqrt
  have gap : 0 < 1-a := sub_pos.mpr lt
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds (mul_pos gap hd))] with N hN h u
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  have e : Real.sqrt (Real.sqrt ((N:ℝ)^3 * Real.log (C N))) =
      Real.sqrt (Real.sqrt (Real.log (C N) / N)) * N := by
    rw [show (N:ℝ)^3 * Real.log (C N) =
          (Real.log (C N) / N) * ((N:ℝ)^2)^2 by field_simp,
        Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),
        Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq n.le]
  apply le_of_mul_le_mul_left _ gap
  refine (Conjectures.Collatz.MomentWindowCost C v a zero mono sub ha lt hv step u N).trans ?_
  rw [e, ← mul_assoc]
  have b := mul_le_mul_of_nonneg_right (le_of_lt h) n.le
  rwa [add_mul,div_mul_cancel₀ _ n.ne'] at b

end WindowMix

open WindowMix

theorem Conjectures.Collatz.MomentTripleMixing : (by
  classical
  exact ∀ (m : ℕ) [NeZero m] (C : ℕ → ℝ)
      (p : ℕ → (Fin 3 → ZMod m) → ℝ), C 0 = 1 → Monotone C → (∀ s j, C (s + j) ≤ C s * C j) →
      (∀ s x, 0 ≤ p s x) → (∀ s, ∑ x, p s x = 1) →
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds 0) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      let V : ℕ → (Fin 3 → ZMod m) → ℝ := fun s k =>
        ‖∑ x : Fin 3 → ZMod m, (p s x : ℂ) * e m (∑ i, k i * x i).val‖
      (∀ k, k ≠ 0 → ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
        ∀ s, V (s + 1) k ≤ a * V s k + Real.sqrt (Real.sqrt ((C (s + 1) - C s) / C (s + 1)))) →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u : ℕ,
        (∑ j ∈ Finset.range N, ∑ x, |p (u + j + 1) x - 1 / (m : ℝ)^3|) ≤
          2 * ε * (N : ℝ)) := by
  classical
  intro m _ C p zero mono sub nn prob slow e V step ε hε
  have char (x : ZMod m) : e m x.val = ZMod.stdAddChar x := by
    simpa [e] using (ZMod.stdAddChar_coe (N := m) (x.val:ℤ)).symm
  have eqV (s k) : V s k = ‖coeff (p s) k‖ := by
    dsimp only [V,coeff]
    simp_rw [char]
  have bd (s k) : 0 ≤ V s k ∧ V s k ≤ 1 := by
    rw [eqV]
    refine ⟨norm_nonneg _, (norm_sum_le _ _).trans ?_⟩
    simp only [norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (nn _ _), prob,le_refl]
  let S := univ.erase (0 : Fin 3 → ZMod m)
  have hm : 0 < m := NeZero.pos m
  let δ := 2 * ε / (m : ℝ)^3
  have hd : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ N : ℕ in atTop, ∀ k ∈ S, ∀ u,
      (∑ j ∈ range N, V (u+j+1) k) ≤ δ * N := by
    apply (eventually_all_finite S.finite_toSet).2
    intro k hk
    obtain ⟨a,ha,lt,rec⟩ := step k (mem_erase.mp hk).1
    exact window C (fun s => V s k) a δ hd zero mono sub slow ha lt (fun s => bd s k) rec
  apply eventually_atTop.mp
  filter_upwards [h] with N hN u
  have card : Fintype.card (Fin 3 → ZMod m) = m^3 := by simp [ZMod.card]
  refine le_trans (b := ∑ j ∈ range N, ∑ k ∈ S, V (u+j+1) k) (sum_le_sum ?_) ?_
  · intro j _
    simpa only [card,Nat.cast_pow,S,eqV] using variation (p (u+j+1)) (prob _)
  · rw [sum_comm]
    refine (sum_le_sum (s := S) (fun k hk => hN k hk u)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have count : (S.card : ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast (card_le_univ S).trans_eq card
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ δ * N)).trans_eq ?_
    rw [← mul_assoc,show (m:ℝ)^3 * δ = 2 * ε from mul_div_cancel₀ _ (by positivity)]
