import Conjectures.TriangleLogSaving.Mv04.InnerRow

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps Mv01Sum1
open scoped Classical

variable {M N X q : ℕ}

def dlt (X q z : ℕ) : ℝ :=
  (if z ≡ X [MOD q] then 1 else 0) - dens X q

def carr (X : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if X.Coprime q ∧ χ ≠ 1 then χ (X:ZMod q)⁻¹ else 0

lemma orth {z : ℕ} (hq : q ∈ mods X) (hz : z.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, carr X χ * χ (z:ZMod q)) =
      (q.totient:ℂ) * (dlt X q z : ℂ) := by
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have : NeZero q := ⟨hq0.ne'⟩
  by_cases hc : X.Coprime q
  · have hu := (ZMod.isUnit_iff_coprime X q).mpr hc
    have hv : IsUnit (X:ZMod q)⁻¹ := ⟨⟨_, (X:ZMod q), ZMod.inv_mul_of_unit _ hu,
      ZMod.mul_inv_of_unit _ hu⟩, rfl⟩
    have hw := (ZMod.isUnit_iff_coprime z q).mpr hz
    have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    have he : (X:ZMod q) = (z : ZMod q) ↔ z ≡ X [MOD q] := by
      rw [eq_comm,ZMod.natCast_eq_natCast_iff]
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, (χ (X:ZMod q)⁻¹ * χ (z:ZMod q) -
          if χ = 1 then 1 else 0) := by
        refine sum_congr rfl fun χ _ => ?_
        by_cases h : χ = 1
        · subst χ
          simp [carr,MulChar.one_apply hv,MulChar.one_apply hw]
        · simp [carr,h,hc]
      _ = _ := by
        rw [sum_sub_distrib, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
        rw [dlt, dens, ite_eq_left hc.symm]
        by_cases h : z ≡ X [MOD q] <;> simp [he,h]; field_simp
  · have he : ¬ z ≡ X [MOD q] := fun h =>
      hc (Nat.coprime_iff_gcd_eq_one.mpr (h.gcd_eq.symm.trans hz.gcd_eq_one))
    have h' : ¬ q.Coprime X := fun h => hc h.symm
    simp [carr,hc,dlt,dens,h',he]

def tri (X : ℕ) (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) (q : ℕ) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin N, if n.val < t m then
    a m * b n * (dlt X q (m.val*n.val) : ℂ) else 0

lemma tri_char (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)
    (hq : q ∈ mods X)
    (ha : ∀ i : Fin M, a i ≠ 0 → i.val.Coprime q)
    (hb : ∀ i : Fin N, b i ≠ 0 → i.val.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, carr X χ * triangularCharacterSum a b t χ) =
      (q.totient:ℂ) * tri X a b t q := by
  simp only [triangularCharacterSum, tri, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.val < t m
  · simp only [hn, ↓reduceIte]
    by_cases ham : a m = 0
    · simp [ham]
    by_cases hbn : b n = 0
    · simp [hbn]
    calc
      _ = (∑ χ : DirichletCharacter ℂ q,
          carr X χ * χ ((m.val*n.val:ℕ) : ZMod q)) * (a m * b n) := by
        rw [sum_mul]
        refine sum_congr rfl fun χ _ => ?_
        rw [Nat.cast_mul, map_mul]
        ring
      _ = _ := by rw [orth hq ((ha m ham).mul_left (hb n hbn))]; ring
  · simp [hn]

lemma tri_bound (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)
    (hq : q ∈ mods X)
    (ha : ∀ i : Fin M, a i ≠ 0 → i.val.Coprime q)
    (hb : ∀ i : Fin N, b i ≠ 0 → i.val.Coprime q) (D : ℝ) :
    ‖tri X a b t q‖ ≤ mass a b t (fun d => d ≠ 1 ∧ (d:ℝ) ≤ D) q +
      mass a b t (fun d => D < (d:ℝ)) q := by
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have : NeZero q := ⟨hq0.ne'⟩
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  unfold mass
  rw [← add_div, ← sum_add_distrib, le_div_iff₀ hφ, mul_comm]
  calc
    _ = ‖(q.totient:ℂ) * tri X a b t q‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ _ := by
      rw [← tri_char a b t hq ha hb]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      unfold carr
      by_cases h : X.Coprime q ∧ χ ≠ 1
      · rw [ite_eq_left h]
        refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
        have hne : χ.conductor ≠ 1 :=
          mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h.2
        rcases le_or_gt (χ.conductor:ℝ) D with h'|h'
        · simp [hne,h',not_lt.mpr h']
        · simp [h',not_le.mpr h']
      · rw [ite_eq_right h, norm_zero, zero_mul]
        split_ifs <;> positivity
end MVFour.Inn
