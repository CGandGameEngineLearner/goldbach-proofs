import Conjectures.ArxivProblems.HoweOrderTwo.Part003
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.MasterEnergy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.MasterEnergy

variable {ι G : Type*} [Fintype ι] [CommGroup G]

def tupleProduct (b : ι → G) {j : ℕ} (u : Fin j → ι) : G := ∏ k, b (u k)

noncomputable def collisionCount (b : ι → G) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    tupleProduct b uv.1 = tupleProduct b uv.2).card

noncomputable def characterSum (b : ι → G) (χ : AddChar (Additive G) ℂ) : ℂ :=
  ∑ i, χ (Additive.ofMul (b i))

omit [Fintype ι] in
private theorem character_tupleProduct (b : ι → G) {j : ℕ} (u : Fin j → ι)
    (χ : AddChar (Additive G) ℂ) :
    χ (Additive.ofMul (tupleProduct b u)) = ∏ k, χ (Additive.ofMul (b (u k))) := by
  exact map_prod χ.toMonoidHom (fun k : Fin j => b (u k)) Finset.univ

private theorem characterSum_pow (b : ι → G) (j : ℕ) (χ : AddChar (Additive G) ℂ) :
    characterSum b χ ^ j = ∑ u : Fin j → ι, χ (Additive.ofMul (tupleProduct b u)) := by
  unfold characterSum
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← character_tupleProduct] using
    (Fintype.prod_sum (fun (_ : Fin j) (i : ι) => χ (Additive.ofMul (b i))))

variable [Fintype G]

private theorem character_moment_term (b : ι → G) (j : ℕ) (χ : AddChar (Additive G) ℂ) :
    (↑(‖characterSum b χ‖ ^ (2 * j)) : ℂ) =
      ∑ u : Fin j → ι, ∑ v : Fin j → ι,
        χ (Additive.ofMul (tupleProduct b u * (tupleProduct b v)⁻¹)) := by
  calc
    _ = characterSum b χ ^ j * conj (characterSum b χ ^ j) := by
      rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm j 2]
    _ = (∑ u : Fin j → ι, χ (Additive.ofMul (tupleProduct b u))) *
          (∑ v : Fin j → ι, χ (Additive.ofMul ((tupleProduct b v)⁻¹))) := by
      rw [characterSum_pow b j χ, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      change conj (χ (Additive.ofMul (tupleProduct b v))) =
        χ (-(Additive.ofMul (tupleProduct b v)))
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact (χ.map_add_eq_mul
        (Additive.ofMul (tupleProduct b u)) (Additive.ofMul ((tupleProduct b v)⁻¹))).symm

theorem sum_even_moment_eq_collisionCount (b : ι → G) (j : ℕ) :
    (∑ χ : AddChar (Additive G) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
      (Fintype.card G : ℝ) * (collisionCount b j : ℝ) := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ χ : AddChar (Additive G) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
    Complex.ofRealHom ((Fintype.card G : ℝ) * (collisionCount b j : ℝ))
  rw [map_sum, map_mul, map_natCast, map_natCast]
  simp_rw [Complex.ofRealHom_eq_coe, character_moment_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar (Additive G) ℂ))),
    AddChar.sum_apply_eq_ite]
  have hHit (u v : Fin j → ι) :
      Additive.ofMul (tupleProduct b u * (tupleProduct b v)⁻¹) = 0 ↔
        tupleProduct b u = tupleProduct b v := by
    change tupleProduct b u * (tupleProduct b v)⁻¹ = 1 ↔ _
    exact mul_inv_eq_one
  simp_rw [hHit, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
  rw [← Fintype.sum_prod_type (fun uv : (Fin j → ι) × (Fin j → ι) =>
    if tupleProduct b uv.1 = tupleProduct b uv.2 then (Fintype.card G : ℂ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, collisionCount, mul_comm]

noncomputable def largeCharacters (b : ι → G) (c : ℝ) :
    Finset (AddChar (Additive G) ℂ) :=
  Finset.univ.filter fun χ => c ≤ ‖characterSum b χ‖

theorem card_largeCharacters_mul_le_collisionCount (b : ι → G) (j : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ((largeCharacters b c).card : ℝ) * c ^ (2 * j) ≤
      (Fintype.card G : ℝ) * (collisionCount b j : ℝ) := by
  rw [← sum_even_moment_eq_collisionCount b j, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ χ ∈ largeCharacters b c, ‖characterSum b χ‖ ^ (2 * j) := by
      apply Finset.sum_le_sum
      intro χ hχ
      exact pow_le_pow_left₀ hc (Finset.mem_filter.mp hχ).2 _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun χ _ _ =>
      pow_nonneg (norm_nonneg _) _)

theorem unit_sum_even_moment_eq_collisionCount {W : ℕ} [NeZero W]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    (∑ χ : AddChar (Additive ((ZMod W)ˣ)) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
      (W.totient : ℝ) * (collisionCount b j : ℝ) := by
  rw [sum_even_moment_eq_collisionCount, ZMod.card_units_eq_totient]

theorem unit_normalized_even_moment_eq_collisionCount {W : ℕ} [NeZero W] [Nonempty ι]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    (∑ χ : AddChar (Additive ((ZMod W)ˣ)) ℂ,
        (‖characterSum b χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) =
      (W.totient : ℝ) * (collisionCount b j : ℝ) / (Fintype.card ι : ℝ) ^ (2 * j) := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, unit_sum_even_moment_eq_collisionCount]

theorem card_unit_largeCharacters_half_le {W : ℕ} [NeZero W] [Nonempty ι]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    ((Finset.univ.filter fun χ : AddChar (Additive ((ZMod W)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖).card : ℝ) ≤
      (2 : ℝ) ^ (2 * j) *
        ((W.totient : ℝ) * (collisionCount b j : ℝ) / (Fintype.card ι : ℝ) ^ (2 * j)) := by
  have hCard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hSet : (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖) =
      largeCharacters b ((Fintype.card ι : ℝ) / 2) := by
    ext χ
    simp only [largeCharacters, Finset.mem_filter, Finset.mem_univ, true_and,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [mul_comm (2 : ℝ)]
  rw [hSet]
  have hHalf : 0 < (Fintype.card ι : ℝ) / 2 := div_pos hCard (by norm_num)
  have hBound := card_largeCharacters_mul_le_collisionCount b j hHalf.le
  rw [ZMod.card_units_eq_totient] at hBound
  calc
    _ ≤ (W.totient : ℝ) * (collisionCount b j : ℝ) / ((Fintype.card ι : ℝ) / 2) ^ (2 * j) :=
      (le_div_iff₀ (pow_pos hHalf _)).mpr hBound
    _ = _ := by rw [div_pow, div_div_eq_mul_div, mul_comm ((W.totient : ℝ) * _), mul_div_assoc]

end BPSW.MasterEnergy
end

/- Adapted from BPSW.MasterNear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterNear

variable {ι : Type*} [Fintype ι] {n d : ℕ}

private theorem unit_mul_sub (x y : ℂ) (hx : ‖x‖ = 1) :
    ‖x * y - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖ := by
  calc
    _ = ‖(x - 1) + x * (y - 1)‖ := by congr 1; ring
    _ ≤ ‖x - 1‖ + ‖x * (y - 1)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, hx, one_mul]

private theorem unit_pow_sub (x : ℂ) (hx : ‖x‖ = 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ k * ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (unit_mul_sub _ _ hx).trans (add_le_add le_rfl ih)

private theorem unit_prod_sub (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ = 1) (S : Finset (Fin n)) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ ∑ i ∈ S, ‖f i - 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (unit_mul_sub _ _ (hf i)).trans (add_le_add le_rfl ih)

theorem word_error_le (z : Fin n → ι → ℂ) (hz : ∀ i j, ‖z i j‖ = 1)
    (e : Fin n → Fin d) :
    (∑ j, ‖(∏ i, z i j ^ (e i).val) - 1‖) ≤
      (d : ℝ) * ∑ i, ∑ j, ‖z i j - 1‖ := by
  calc
    _ ≤ ∑ j, ∑ i, (d : ℝ) * ‖z i j - 1‖ := by
      refine Finset.sum_le_sum fun j _ => (unit_prod_sub (fun i => z i j ^ (e i).val)
        (fun i => by rw [norm_pow, hz, one_pow]) _).trans ?_
      refine Finset.sum_le_sum fun i _ => (unit_pow_sub _ (hz i j) _).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (e i).isLt.le) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

theorem quotient_large_mean (z : Fin n → ι → ℂ) (hz : ∀ i j, ‖z i j‖ = 1)
    (hsmall : 4 * (d : ℝ) * (∑ i, ∑ j, ‖z i j - 1‖) ≤ Fintype.card ι)
    (e f : Fin n → Fin d) (v : ι → ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (heq : ∀ j, v j * (∏ i, z i j ^ (f i).val) = c * (∏ i, z i j ^ (e i).val)) :
    (Fintype.card ι : ℝ) ≤ 2 * ‖∑ j, v j‖ := by
  let w (a : Fin n → Fin d) (j : ι) := ∏ i, z i j ^ (a i).val
  have hw (a : Fin n → Fin d) (j : ι) : ‖w a j‖ = 1 := by
    simp [w, norm_prod, norm_pow, hz]
  have hpoint (j : ι) : ‖v j - c‖ ≤ ‖w e j - 1‖ + ‖w f j - 1‖ := by
    calc
      _ = ‖(v j - c) * w f j‖ := by rw [norm_mul, hw, mul_one]
      _ = ‖c * (w e j - w f j)‖ := by
        rw [sub_mul, mul_sub c, show v j * w f j = c * w e j from heq j]
      _ = ‖w e j - w f j‖ := by rw [norm_mul, hc, one_mul]
      _ ≤ _ := by
        rw [norm_sub_rev (w f j) 1]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hs : ‖(∑ j, v j) - ∑ _j : ι, c‖ ≤
      (∑ j, ‖w e j - 1‖) + (∑ j, ‖w f j - 1‖) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpoint j)
  have he : (∑ j, ‖w e j - 1‖) ≤ _ := word_error_le z hz e
  have hf : (∑ j, ‖w f j - 1‖) ≤ _ := word_error_le z hz f
  have htot : ‖∑ _j : ι, c‖ = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, hc, mul_one, Complex.norm_natCast]
  have hbound := norm_sub_norm_le (∑ _j : ι, c) (∑ j, v j)
  rw [htot, norm_sub_rev] at hbound
  linarith

end BPSW.MasterNear
end

/- Adapted from BPSW.MasterLower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterLower

open MasterPivot MasterNear MasterEnergy

variable {ι G : Type*} [Fintype ι] [CommGroup G] [Fintype G] {n d : ℕ}

structure PivotData (b : ι → G) (n d : ℕ) (H : Type*) (K : Fin n → Type*)
    [∀ i, CommGroup (K i)] where
  χ : Fin n → AddChar (Additive G) ℂ
  π : ∀ i, AddChar (Additive G) ℂ →* K i
  ord : ∀ i, d ≤ orderOf (π i (χ i))
  tri : ∀ i j, i < j → π i (χ j) = 1
  discard : (Fin n → Fin d) → H
  z : Fin n → ι → ℂ
  unit : ∀ i j, ‖z i j‖ = 1
  small : 4 * (d : ℝ) * (∑ i, ∑ j, ‖z i j - 1‖) ≤ Fintype.card ι
  fibre : ∀ e f, discard e = discard f → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j,
    (word χ e / word χ f) (Additive.ofMul (b j)) * (∏ i, z i j ^ (f i).val) =
      c * (∏ i, z i j ^ (e i).val)

theorem pivot_count_le (b : ι → G) {H : Type*} [Fintype H]
    {K : Fin n → Type*} [∀ i, CommGroup (K i)] (h : PivotData b n d H K) :
    d ^ n ≤ Fintype.card H * (Finset.univ.filter fun χ : AddChar (Additive G) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖).card := by
  apply card_of_pivot_differences h.χ h.π h.ord h.tri h.discard
  intro e f hef
  obtain ⟨c, hc, heq⟩ := h.fibre e f hef
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    quotient_large_mean h.z h.unit h.small e f
      (fun j => (word h.χ e / word h.χ f) (Additive.ofMul (b j))) c hc heq⟩

end BPSW.MasterLower
end

/- Adapted from BPSW.MasterFibre in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterFibre

open MasterPivot MasterLower MasterStages

variable {ι G H : Type*} [CommGroup G] [Fintype G] [CommGroup H] {n d : ℕ}

omit [Fintype G] in
private theorem expand (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (u : G) (v : H →* ℂ) (e : Fin n → Fin d) :
    (∏ i, (c i * χ i (Additive.ofMul u) * v (η i)) ^ (e i).val) =
      (∏ i, c i ^ (e i).val) * word χ e (Additive.ofMul u) * v (word η e) := by
  simp only [word, mul_pow, Finset.prod_mul_distrib, AddChar.prod_apply,
    AddChar.pow_apply, map_prod, map_pow]

theorem cancel_extra (b : ι → G) (v : ι → H →* ℂ) (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (e f : Fin n → Fin d) (hef : word η e = word η f) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ j,
      (word χ e / word χ f) (Additive.ofMul (b j)) *
        (∏ i, (c i * χ i (Additive.ofMul (b j)) * v j (η i)) ^ (f i).val) =
      a * (∏ i, (c i * χ i (Additive.ofMul (b j)) * v j (η i)) ^ (e i).val) := by
  let C (g : Fin n → Fin d) := ∏ i, c i ^ (g i).val
  have hn (g : Fin n → Fin d) : ‖C g‖ = 1 := by
    simp [C, norm_prod, norm_pow, hc]
  refine ⟨C f / C e, by rw [norm_div, hn, hn, div_one], ?_⟩
  intro j
  have he : C e ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hf : word χ f (Additive.ofMul (b j)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero)
  rw [expand χ η c (b j) (v j) f, expand χ η c (b j) (v j) e,
    hef, AddChar.div_apply']
  change _ * (C f * _ * _) = _ * (C e * _ * _)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_right_comm _ (C f), div_mul_cancel₀ _ hf, div_mul_cancel₀ _ he]
  exact congrArg (fun z : ℂ => z * v j (word η f)) (mul_comm _ _)

variable [Fintype ι]

theorem of_rows (b : ι → G) (v : ι → H →* ℂ) (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hv : ∀ i j, ‖v j (η i)‖ = 1)
    {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (π : ∀ i, AddChar (Additive G) ℂ →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1)
    (hsmall : 4 * (d : ℝ) *
      (∑ i, ∑ j, ‖c i * χ i (Additive.ofMul (b j)) * v j (η i) - 1‖) ≤ Fintype.card ι) :
    Nonempty (PivotData b n d H K) := by
  refine ⟨⟨χ, π, hord, htri, word η,
    fun i j => c i * χ i (Additive.ofMul (b j)) * v j (η i),
    ?_, hsmall, cancel_extra b v χ η c hc⟩⟩
  intro i j
  rw [norm_mul, norm_mul, hc, AddChar.norm_apply, hv, one_mul, one_mul]

end BPSW.MasterFibre
end

/- Adapted from BPSW.MasterPacking in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterPacking

open MasterLower MasterEnergy MasterStages MasterFibre

variable {γ ι H : Type*} [CommGroup H] {F : γ → Type*} [∀ t, CommGroup (F t)]

noncomputable def evaluate (u : H →* ℂ) (v : ∀ t, F t →* ℂ) (T : Finset γ) :
    (H × (∀ t : ↥T, F t.val)) →* ℂ where
  toFun x := u x.1 * ∏ t : ↥T, v t.val (x.2 t)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

noncomputable def encode (T : Finset γ) (t : ↥T) (a : H) (b : F t.val) :
    H × (∀ t : ↥T, F t.val) :=
  (a, Pi.mulSingle t b)

theorem evaluate_encode (u : H →* ℂ) (v : ∀ t, F t →* ℂ) (T : Finset γ)
    (t : ↥T) (a : H) (b : F t.val) :
    evaluate u v T (encode T t a b) = u a * v t.val b := by
  change u a * (∏ i : ↥T, v i.val ((encode T t a b).2 i)) = _
  rw [Finset.prod_eq_single t]
  · simp [encode]
  · intro j _ hj
    simp [encode, hj]
  · simp

omit [CommGroup H] [∀ t, CommGroup (F t)] in
theorem size_le [Fintype H] [∀ t, Fintype (F t)] {s R : ℕ} (T : Finset γ)
    (hT : T.card ≤ s) (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R) :
    Fintype.card (H × (∀ t : ↥T, F t.val)) ≤ Fintype.card H * R ^ s := by
  rw [Fintype.card_prod, Fintype.card_pi]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _i : ↥T, R := Finset.prod_le_prod' fun t _ => hF t.val
    _ = R ^ T.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hR hT

variable {α β G : Type*} [CommGroup G] [Fintype G] [Fintype ι]

theorem count_of_available [Fintype H] [∀ t, Fintype (F t)]
    (b : ι → G) (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (χ : α → AddChar (Additive G) ℂ) (c : α → ℂ)
    (u : ι → H →* ℂ) (v : ι → ∀ t, F t →* ℂ) (a : α → H) (q : ∀ i, F (tag i))
    {K : β → Type*} [∀ p, CommGroup (K p)] (π : ∀ p, AddChar (Additive G) ℂ →* K p)
    {B D m r s d R : ℕ} {E : ℝ} (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hpool : ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X)
    (hord : ∀ i, valid i → ∀ p ∈ high i, d ≤ orderOf (π p (χ i)))
    (hzero : ∀ i, valid i → ∀ p ∉ full i, π p (χ i) = 1)
    (hc : ∀ i, valid i → ‖c i‖ = 1)
    (huv : ∀ i, valid i → ∀ j, ‖u j (a i) * v j (tag i) (q i)‖ = 1)
    (herr : ∀ i, valid i →
      (∑ j, ‖c i * χ i (Additive.ofMul (b j)) * (u j (a i) * v j (tag i) (q i)) - 1‖) ≤ E)
    (hsmall : 4 * (d : ℝ) * (((r*s : ℕ) : ℝ) * E) ≤ Fintype.card ι) :
    d ^ (r * s) ≤ (Fintype.card H * R ^ s) *
      (Finset.univ.filter fun ψ : AddChar (Additive G) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b ψ‖).card := by
  obtain ⟨i, p, T, hT, hi, hp⟩ :=
    exists_stages high full tag valid hB hD hbin hpool
  let η (l : Fin (r*s)) := encode T ⟨tag (i l), (hi l).2.1⟩ (a (i l)) (q (i l))
  let V (j : ι) := evaluate (u j) (v j) T
  have he (l : Fin (r*s)) (j : ι) :
      V j (η l) = u j (a (i l)) * v j (tag (i l)) (q (i l)) :=
    evaluate_encode (u j) (v j) T ⟨tag (i l), (hi l).2.1⟩ (a (i l)) (q (i l))
  have hs : 4 * (d : ℝ) * (∑ l, ∑ j,
      ‖c (i l) * χ (i l) (Additive.ofMul (b j)) * V j (η l) - 1‖) ≤ Fintype.card ι := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsmall
    simp_rw [he]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
      (Finset.sum_le_sum (s := Finset.univ) fun l _ => herr (i l) (hi l).1)
  obtain ⟨h⟩ := of_rows b V (fun l => χ (i l)) η (fun l => c (i l))
    (fun l => hc _ (hi l).1) (fun l j => by rw [he]; exact huv _ (hi l).1 j)
    (K := fun l => K (p l)) (fun l => π (p l))
    (fun l => hord _ (hi l).1 _ (hi l).2.2)
    (fun l l' hlt => hzero _ (hi l').1 _ (hp l l' hlt)) hs
  exact (pivot_count_le b h).trans (Nat.mul_le_mul_right _ (size_le (H := H) T hT hR hF))

end BPSW.MasterPacking
end

/- Adapted from BPSW.MasterShortage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterShortage

open MasterEnergy MasterFresh MasterSupport MasterPacking MasterThinning
variable {γ ι H Ω : Type*} [CommGroup H] {F : γ → Type*} [∀ t, CommGroup (F t)]
variable {α β G : Type*} [CommGroup G] [Fintype G] [Fintype ι]

theorem exists_shortage [Fintype H] [∀ t, Fintype (F t)]
    (b : ι → G) (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (χ : α → AddChar (Additive G) ℂ) (c : α → ℂ)
    (u : ι → H →* ℂ) (v : ι → ∀ t, F t →* ℂ) (a : α → H) (q : ∀ i, F (tag i))
    {K : β → Type*} [∀ p, CommGroup (K p)] (π : ∀ p, AddChar (Additive G) ℂ →* K p)
    {B D m r s d R : ℕ} {E : ℝ} (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hord : ∀ i, valid i → ∀ p ∈ high i, d ≤ orderOf (π p (χ i)))
    (hzero : ∀ i, valid i → ∀ p ∉ full i, π p (χ i) = 1)
    (hc : ∀ i, valid i → ‖c i‖ = 1)
    (huv : ∀ i, valid i → ∀ j, ‖u j (a i) * v j (tag i) (q i)‖ = 1)
    (herr : ∀ i, valid i →
      (∑ j, ‖c i * χ i (Additive.ofMul (b j)) * (u j (a i) * v j (tag i) (q i)) - 1‖) ≤ E)
    (hsmall : 4 * (d : ℝ) * (((r*s : ℕ) : ℝ) * E) ≤ Fintype.card ι)
    (M : Finset β) (Ω₀ : Finset Ω) (T : Finset γ)
    (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N)
    (hscarce : (Fintype.card H * R ^ s) *
      (Finset.univ.filter fun ψ : AddChar (Additive G) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b ψ‖).card < d ^ (r * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset β, X.card < r*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter fun t => ∃ a : α, Eligible high full tag valid X D l t a ∧
        high a ⊆ selected ω).card : ℝ) < q₀ := by
  by_contra! hno
  apply not_le_of_gt hscarce
  refine count_of_available b high full tag valid χ c u v a q π hR hF hB hD hbin
    ?_ hord hzero hc huv herr hsmall
  refine availability_for_all high full tag valid M Ω₀ T selected p w hρ hρ1 hq
    hp h ?_ hLower hNeed
  intro ω hω X hx hk
  let U := T.filter fun t => ∃ a : α, Eligible high full tag valid X D l t a ∧
    high a ⊆ selected ω
  exact ⟨U, Finset.filter_subset _ _, hno ω hω X hx hk,
    fun _ ht => (Finset.mem_filter.mp ht).2⟩

end BPSW.MasterShortage
end

/- Adapted from BPSW.OldExtension in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldExtension

variable {ι : Type*}

private theorem inter_bound (F : Finset (Finset ι)) (w : Finset ι → ℝ)
    (X : Finset ι) {c : ℝ} (h : ∀ i ∈ X, ∑ J ∈ F.filter (fun J => i ∈ J), w J ≤ c) :
    (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) ≤ X.card * c := by
  rw [MasterSupport.sum_weight_card_tags F X (fun J => X ∩ J) w
    (fun _ _ => Finset.inter_subset_left)]
  calc
    _ ≤ ∑ _i ∈ X, c := by
      refine Finset.sum_le_sum fun i hi => ?_
      simpa only [Finset.mem_inter, hi, true_and] using h i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem disjoint_mass (S X : Finset ι) (F : Finset (Finset ι)) (w : Finset ι → ℝ)
    (hX : X ⊆ S) (hF : ∀ J ∈ F, J ⊆ S) (hw : ∀ J ∈ F, 0 ≤ w J)
    {D θ : ℝ} (hD : 0 < D) (hs : (S.card : ℝ) * θ ≤ D / 4)
    (hx : (X.card : ℝ) * θ ≤ 1 / 4)
    (hm : ∀ i ∈ S, (∑ J ∈ F.filter (fun J => i ∈ J), w J) ≤ θ * ∑ J ∈ F, w J) :
    (∑ J ∈ F, w J) / 2 ≤
      ∑ J ∈ F.filter (fun J => Disjoint X J ∧ (J.card : ℝ) ≤ D), w J := by
  let μ := ∑ J ∈ F, w J
  have hn : 0 ≤ μ := Finset.sum_nonneg hw
  have h₁ : ∑ J ∈ F, w J * (J.card : ℝ) ≤ D / 4 * μ := by
    have hh := inter_bound F w S hm
    rw [← mul_assoc] at hh
    refine le_trans (le_trans ?_ hh) (mul_le_mul_of_nonneg_right hs hn)
    refine Finset.sum_le_sum fun J hJ => ?_
    rw [Finset.inter_eq_right.mpr (hF J hJ)]
  have h₂ : (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) ≤ 1 / 4 * μ := by
    have hh := inter_bound F w X (fun i hi => hm i (hX hi))
    rw [← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hx hn)
  let good (J : Finset ι) := Disjoint X J ∧ (J.card : ℝ) ≤ D
  have hc : μ ≤ (∑ J ∈ F.filter good, w J) +
      (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) + (∑ J ∈ F, w J * (J.card : ℝ)) / D := by
    rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hj := hw J hJ
    have hcard : 0 ≤ w J * (J.card : ℝ) / D := by positivity
    have hi : 0 ≤ w J * ((X ∩ J).card : ℝ) := by positivity
    split_ifs with h
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hi) hcard
    rw [zero_add]
    by_cases hd : Disjoint X J
    · have hJ' : D ≤ (J.card : ℝ) := le_of_not_ge (fun hle => h ⟨hd, hle⟩)
      exact le_add_of_nonneg_of_le hi ((le_div_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hJ' hj))
    · have ha : 1 ≤ ((X ∩ J).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_right hj ha) hcard
  have ht : (∑ J ∈ F, w J * (J.card : ℝ)) / D ≤ μ / 4 :=
    (div_le_iff₀ hD).mpr (h₁.trans_eq (by ring))
  change μ / 2 ≤ ∑ J ∈ F.filter good, w J
  linarith only [hc, h₂, ht]

end BPSW.OldExtension
end

/- Adapted from BPSW.OldUnion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldUnion

open JointBernoulli
variable {ι : Type*}

noncomputable def avg (S : Finset ι) (p : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bernoulliWeight S (fun _ => p) A * f A

theorem avg_insert {x : ι} {S : Finset ι} (hx : x ∉ S) (p : ℝ) (f : Finset ι → ℝ) :
    avg (insert x S) p f = (1-p) * avg S p f + p * avg S p (fun A => f (insert x A)) := by
  unfold avg
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ A = insert x (S \ A) := by
      ext y
      by_cases hy : y = x <;> simp [hy, ha]
    rw [bernoulliWeight, hs, Finset.prod_insert (by simp [hx]), bernoulliWeight]
    ring
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ insert x A = S \ A := by
      ext y
      by_cases hy : y = x <;> simp [hy, hx]
    rw [bernoulliWeight, hs, Finset.prod_insert ha, bernoulliWeight]
    ring

private theorem avg_combo (S : Finset ι) (p u v : ℝ) (f g : Finset ι → ℝ) :
    avg S p (fun A => u * f A + v * g A) = u * avg S p f + v * avg S p g := by
  simp only [avg, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_union (S : Finset ι) (p q : ℝ) (f : Finset ι → ℝ) :
    avg S p (fun A => avg S q (fun B => f (A ∪ B))) =
      avg S (1 - (1-p)*(1-q)) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [avg, bernoulliWeight]
  | @insert x S hx ih =>
    have h₁ (A B : Finset ι) : insert x A ∪ B = insert x (A ∪ B) := by
      ext; simp
    have h₂ (A B : Finset ι) : A ∪ insert x B = insert x (A ∪ B) := by
      ext; simp
    simp only [avg_insert hx, h₁, h₂, Finset.insert_idem, avg_combo]
    rw [ih f, ih (fun A => f (insert x A))]
    ring

theorem avg_zero (S : Finset ι) (f : Finset ι → ℝ) : avg S 0 f = f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp [avg, bernoulliWeight]
  | @insert x S hx ih => simp only [avg_insert hx, ih, sub_zero, one_mul, zero_mul, add_zero]

theorem avg_mono (S : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset ι → ℝ} (h : ∀ A ⊆ S, f A ≤ g A) : avg S p f ≤ avg S p g := by
  refine Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp hA)) ?_
  exact mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

end BPSW.OldUnion
end

/- Adapted from BPSW.OldBernoulliClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OldBernoulliClass

open BPSW.JointBernoulli

variable {ι G : Type*} [CommGroup G]

noncomputable def mass (A : Finset ι) (p : ℝ) (b : ι → G) (g : G) : ℝ :=
  ∑ J ∈ A.powerset.filter (fun J => (∏ i ∈ J, b i) = g), bernoulliWeight A (fun _ => p) J

private theorem weight_nonneg (A : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight A (fun _ => p) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

theorem mass_containing_eq (A : Finset ι) (p : ℝ) (b : ι → G) (g : G)
    {i : ι} (hi : i ∈ A) :
    (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
      bernoulliWeight A (fun _ => p) J) = p * mass (A.erase i) p b (g / b i) := by
  let V := (A.erase i).powerset.filter (fun J => (∏ k ∈ J, b k) = g / b i)
  have hAvoid (J : Finset ι) (hJ : J ∈ V) : i ∉ J := by
    intro hiJ
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hiJ)).1 rfl
  have hProduct (J : Finset ι) (hJ : i ∉ J) :
      (∏ k ∈ insert i J, b k) = g ↔ (∏ k ∈ J, b k) = g / b i := by
    rw [Finset.prod_insert hJ, eq_div_iff_mul_eq'']
  have hImage : A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) =
      V.image (insert i) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hJA, hiJ, hProd⟩ := Finset.mem_filter.mp hJ
      have hInv : insert i (J.erase i) = J := Finset.insert_erase hiJ
      have hTailProd : (∏ k ∈ J.erase i, b k) = g / b i :=
        (hProduct (J.erase i) (Finset.notMem_erase i J)).mp (hInv.symm ▸ hProd)
      apply Finset.mem_image.mpr
      refine ⟨J.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hTailProd⟩, hInv⟩
      intro k hk
      obtain ⟨hne, hkJ⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_powerset.mp hJA) hkJ⟩
    · intro hJ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨hKA, hProd⟩ := Finset.mem_filter.mp hK
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.mem_insert_self _ _, (hProduct K (hAvoid K hK)).mpr hProd⟩
      exact Finset.insert_subset_iff.mpr ⟨hi, (Finset.mem_powerset.mp hKA).trans (Finset.erase_subset _ _)⟩
  have hInj : Set.InjOn (fun J : Finset ι => insert i J) (↑V : Set (Finset ι)) := by
    intro J hJ K hK hEq
    simpa only [Finset.erase_insert (hAvoid J hJ), Finset.erase_insert (hAvoid K hK)]
      using congrArg (fun U : Finset ι => U.erase i) hEq
  rw [hImage, Finset.sum_image hInj]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hRest : A \ insert i J = A.erase i \ J := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
    tauto
  rw [bernoulliWeight, Finset.prod_insert (hAvoid J hJ), hRest, bernoulliWeight, mul_assoc]

variable [Fintype G]

theorem sum_mass_eq_one (A : Finset ι) (p : ℝ) (b : ι → G) : ∑ g, mass A p b g = 1 := by
  calc
    _ = ∑ J ∈ A.powerset, bernoulliWeight A (fun _ => p) J := by
      unfold mass
      exact Finset.sum_fiberwise_of_maps_to
        (fun J _ => Finset.mem_univ (∏ i ∈ J, b i)) _
    _ = _ := by
      simpa using MasterThinning.sum_containing_eq_prod A ∅ (fun _ => p) (Finset.empty_subset A)

private theorem mass_le_one (A : Finset ι) (p : ℝ) (b : ι → G) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : mass A p b g ≤ 1 := by
  rw [← sum_mass_eq_one A p b]
  exact Finset.single_le_sum (f := mass A p b)
    (fun h _ => Finset.sum_nonneg fun J _ => weight_nonneg A p hp hp1 J) (Finset.mem_univ g)

theorem exists_maximal_mass_class (B : Finset ι) (p : ℝ) (b : ι → G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (A : Finset ι) (g : G), A ⊆ B ∧
      (∀ A' ⊆ B, ∀ g' : G, (2 : ℝ) ^ A'.card * mass A' p b g' ≤
        (2 : ℝ) ^ A.card * mass A p b g) ∧
      (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G ∧
      1 / (Fintype.card G : ℝ) ≤ mass A p b g ∧
      ∀ i ∈ A,
        (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
          bernoulliWeight A (fun _ => p) J) ≤ 2 * p * mass A p b g := by
  let d : ℝ := Fintype.card G
  have hd : 0 < d := by
    change 0 < (Fintype.card G : ℝ)
    exact_mod_cast Fintype.card_pos
  have hBase : ∃ g : G, 1 / d ≤ mass B p b g := by
    by_contra! h
    have hlt : (∑ g, mass B p b g) < ∑ _g : G, 1 / d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => h g)
    rw [sum_mass_eq_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    change (1 : ℝ) < d * (1 / d) at hlt
    rw [← mul_div_assoc, mul_one, div_self hd.ne'] at hlt
    exact (lt_irrefl _ hlt)
  let score (q : Finset ι × G) : ℝ := (2 : ℝ) ^ q.1.card * mass q.1 p b q.2
  obtain ⟨⟨A, g⟩, hA, hMax⟩ := Finset.exists_max_image (B.powerset.product Finset.univ) score
    ⟨(B, 1), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Finset.mem_univ _⟩⟩
  have hAB : A ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hA).1
  have hMax' (A' : Finset ι) (hA' : A' ⊆ B) (g' : G) :
      (2 : ℝ) ^ A'.card * mass A' p b g' ≤ (2 : ℝ) ^ A.card * mass A p b g :=
    hMax (A', g') (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA', Finset.mem_univ _⟩)
  obtain ⟨g₀, hg₀⟩ := hBase
  have hCompare : (2 : ℝ) ^ B.card * (1 / d) ≤ (2 : ℝ) ^ A.card * mass A p b g :=
    (mul_le_mul_of_nonneg_left hg₀ (by positivity)).trans (hMax' B (Finset.Subset.refl _) g₀)
  have hPow : 0 < (2 : ℝ) ^ A.card := by positivity
  have hMass : 1 / d ≤ mass A p b g := by
    apply le_of_mul_le_mul_left _ hPow
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_le_card hAB))
      (div_nonneg zero_le_one hd.le)).trans hCompare
  have hDeleted : (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G := by
    have hScale : (2 : ℝ) ^ A.card * ((2 : ℝ) ^ (B \ A).card / d) ≤
        (2 : ℝ) ^ A.card * 1 := by
      calc
        _ = (2 : ℝ) ^ B.card * (1 / d) := by
          rw [← Finset.card_sdiff_add_card_eq_card hAB, pow_add]
          ring
        _ ≤ _ := hCompare.trans (mul_le_mul_of_nonneg_left (mass_le_one A p b g hp hp1) hPow.le)
    have hDiv := (div_le_iff₀ hd).mp (le_of_mul_le_mul_left hScale hPow)
    rw [one_mul] at hDiv
    dsimp only [d] at hDiv
    exact_mod_cast hDiv
  refine ⟨A, g, hAB, hMax', hDeleted, hMass, ?_⟩
  intro i hi
  rw [mass_containing_eq A p b g hi]
  have hLocal := hMax' (A.erase i) ((Finset.erase_subset _ _).trans hAB) (g / b i)
  have hScale : mass (A.erase i) p b (g / b i) ≤ 2 * mass A p b g := by
    have hPowErase : 0 < (2 : ℝ) ^ (A.erase i).card := by positivity
    apply le_of_mul_le_mul_left _ hPowErase
    calc
      _ ≤ (2 : ℝ) ^ A.card * mass A p b g := hLocal
      _ = _ := by rw [← Finset.card_erase_add_one hi, pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hScale hp).trans_eq (by ring)

end BPSW.OldBernoulliClass
end

/- Adapted from BPSW.OldIteration in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldIteration

open JointBernoulli OldUnion OldBernoulliClass OldExtension

variable {ι G : Type*} [CommGroup G]

private theorem wpos (S : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight S (fun _ => p) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

theorem power_mass (S : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ι → G) (g : G) (L : ℕ) {D θ : ℝ} (hD : 0 < D) (hθ : 0 ≤ θ)
    (hs : (S.card : ℝ) * θ ≤ D / 4) (hx : (L : ℝ) * D * θ ≤ 1 / 4)
    (hm : ∀ i ∈ S, (∑ J ∈ S.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
      bernoulliWeight S (fun _ => p) J) ≤ θ * mass S p b g) :
    (mass S p b g / 2) ^ L ≤ mass S (1 - (1-p)^L) b (g^L) := by
  let w := bernoulliWeight S (fun _ => p)
  let F := S.powerset.filter (fun J => (∏ i ∈ J, b i) = g)
  let win (j : ℕ) (X : Finset ι) : Prop :=
    (∏ i ∈ X, b i) = g ^ j ∧ (X.card : ℝ) ≤ (j : ℝ) * D
  let score (j : ℕ) (X : Finset ι) : ℝ := if win j X then 1 else 0
  let μ := mass S p b g
  have hn : 0 ≤ μ := Finset.sum_nonneg fun J _ => wpos S p hp hp1 J
  have step (j : ℕ) (hj : j < L) (X : Finset ι) (hX : X ⊆ S) :
      score j X * (μ / 2) ≤ avg S p (fun J => score (j+1) (X ∪ J)) := by
    have hnn (J : Finset ι) : 0 ≤ w J * score (j+1) (X ∪ J) :=
      mul_nonneg (wpos S p hp hp1 J) (by unfold score; split <;> simp)
    by_cases hw : win j X
    · rw [show score j X = 1 from if_pos hw, one_mul]
      have hcap : (X.card : ℝ) * θ ≤ 1 / 4 := by
        have hle : (j : ℝ) ≤ L := by exact_mod_cast hj.le
        exact (mul_le_mul_of_nonneg_right
          (hw.2.trans (mul_le_mul_of_nonneg_right hle hD.le)) hθ).trans hx
      have hh := disjoint_mass S X F w hX
        (fun J hJ => Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
        (fun J _ => wpos S p hp hp1 J) hD hs hcap (by
          intro i hi
          rw [show F.filter (fun J => i ∈ J) =
                S.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) by
            ext; simp [F, and_left_comm, and_comm, and_assoc]]
          exact hm i hi)
      refine le_trans hh ?_
      let U := F.filter (fun J => Disjoint X J ∧ (J.card : ℝ) ≤ D)
      have hsub : U ⊆ S.powerset := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      refine le_trans (b := ∑ J ∈ U, w J * score (j+1) (X ∪ J)) ?_
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hnn J))
      refine Finset.sum_le_sum fun J hJ => ?_
      obtain ⟨hf, hd, hc⟩ := Finset.mem_filter.mp hJ
      have hg := (Finset.mem_filter.mp hf).2
      have hu : win (j+1) (X ∪ J) := by
        refine ⟨by rw [Finset.prod_union hd, hw.1, hg, pow_succ], ?_⟩
        rw [Finset.card_union_of_disjoint hd, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add hw.2 hc
      rw [show score (j+1) (X ∪ J) = 1 from if_pos hu, mul_one]
    · rw [show score j X = 0 from if_neg hw, zero_mul]
      exact Finset.sum_nonneg fun J _ => hnn J
  have hq (j : ℕ) : 0 ≤ 1 - (1-p)^j ∧ 1 - (1-p)^j ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ hp)),
     sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)⟩
  have lower (j : ℕ) (hj : j ≤ L) : (μ/2)^j ≤ avg S (1 - (1-p)^j) (score j) := by
    induction j with
    | zero => simp [avg_zero, score, win]
    | succ j ih =>
      have he : 1 - (1-p)^(j+1) = 1 - (1 - (1 - (1-p)^j)) * (1-p) := by
        rw [pow_succ, sub_sub_cancel]
      rw [he, ← avg_union, pow_succ]
      refine le_trans (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj))
        (div_nonneg hn (by norm_num))) ?_
      have hc := avg_mono S (hq j).1 (hq j).2 (f := fun X => score j X * (μ/2))
        (g := fun X => avg S p (fun J => score (j+1) (X ∪ J))) (step j hj)
      simpa only [avg, Finset.sum_mul, mul_assoc] using hc
  refine le_trans (lower L le_rfl) ?_
  unfold avg mass
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun J _ => ?_
  have hw := wpos S _ (hq L).1 (hq L).2 J
  simp only [score, win]
  split_ifs with h h' h'
  · simp
  · exact (h' h.1).elim
  · simpa only [mul_zero] using hw
  · simp

end BPSW.OldIteration
end

/- Adapted from BPSW.OldJointClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OldJointClass

open BPSW.JointBernoulli BPSW.OldBernoulliClass

variable {ι G H : Type*} [CommGroup G] [CommGroup H] [Fintype H]

theorem sum_joint_mass_eq (A : Finset ι) (p : ℝ) (b : ι → G) (b' : ι → H) (g : G) :
    (∑ h : H, mass A p (fun i => (b i, b' i)) (g, h)) = mass A p b g := by
  let F := A.powerset.filter (fun J => (∏ i ∈ J, b i) = g)
  have hFilter (h : H) :
      A.powerset.filter (fun J => (∏ i ∈ J, (b i, b' i)) = (g, h)) =
        F.filter (fun J => (∏ i ∈ J, b' i) = h) := by
    ext J
    simp only [F, Finset.mem_filter, ← prod_mk_prod, Prod.mk.injEq, and_assoc]
  unfold mass
  simp_rw [hFilter]
  exact Finset.sum_fiberwise_of_maps_to
    (fun J _ => Finset.mem_univ (∏ i ∈ J, b' i)) _

theorem exists_joint_mass_class (A : Finset ι) (p : ℝ) (b : ι → G) (b' : ι → H) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hMarginal : ∀ i ∈ A,
      (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J) ≤ 2 * p * mass A p b g) :
    ∃ h : H, mass A p b g / (Fintype.card H : ℝ) ≤
      mass A p (fun i => (b i, b' i)) (g, h) ∧
      ∀ i ∈ A,
        (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)),
          bernoulliWeight A (fun _ => p) J) ≤
        (2 * p * (Fintype.card H : ℝ)) * mass A p (fun i => (b i, b' i)) (g, h) := by
  let d : ℝ := Fintype.card H
  have hd : 0 < d := by
    change 0 < (Fintype.card H : ℝ)
    exact_mod_cast Fintype.card_pos
  have hAverage : ∃ h : H, mass A p b g / d ≤ mass A p (fun i => (b i, b' i)) (g, h) := by
    by_contra! hSmall
    have hlt : (∑ h : H, mass A p (fun i => (b i, b' i)) (g, h)) <
        ∑ _h : H, mass A p b g / d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hSmall h)
    rw [sum_joint_mass_eq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    change mass A p b g < d * (mass A p b g / d) at hlt
    rw [mul_comm d, div_mul_cancel₀ _ hd.ne'] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨h, hh⟩ := hAverage
  refine ⟨h, hh, ?_⟩
  intro i hi
  have hWeight (J : Finset ι) : 0 ≤ bernoulliWeight A (fun _ => p) J :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))
  have hs : A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)) ⊆
      A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) := by
    intro J hJ
    obtain ⟨hJA, hiJ, hProd⟩ := Finset.mem_filter.mp hJ
    rw [← prod_mk_prod] at hProd
    exact Finset.mem_filter.mpr ⟨hJA, hiJ, congrArg Prod.fst hProd⟩
  calc
    _ ≤ ∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun J _ _ => hWeight J)
    _ ≤ 2 * p * mass A p b g := hMarginal i hi
    _ ≤ _ := by
      have hMass := (div_le_iff₀ hd).mp hh
      change 2 * p * mass A p b g ≤
        (2 * p * d) * mass A p (fun i => (b i, b' i)) (g, h)
      rw [mul_assoc (2 * p) d, mul_comm d]
      exact mul_le_mul_of_nonneg_left hMass (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp)

end BPSW.OldJointClass
end

/- Adapted from BPSW.OldPrescription in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldPrescription

open JointBernoulli OldUnion OldBernoulliClass OldJointClass OldIteration

variable {ι G : Type*} [CommGroup G]

private theorem nonneg_weight (B : Finset ι) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight B (fun _ => q) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hq))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hq1))

theorem mass_restrict {A B : Finset ι} (h : A ⊆ B) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (b : ι → G) (g : G) : (1-q) ^ (B \ A).card * mass A q b g ≤ mass B q b g := by
  let F (S : Finset ι) := S.powerset.filter fun J => (∏ i ∈ J, b i) = g
  have hsub : F A ⊆ F B := by
    intro J hJ
    obtain ⟨hJ, hg⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hJ).trans h), hg⟩
  refine le_trans (b := ∑ J ∈ F A, bernoulliWeight B (fun _ => q) J) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => nonneg_weight B hq hq1 J))
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hJA := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have he : B \ J = (B \ A) ∪ (A \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have h₁ : x ∈ J → x ∈ A := @hJA x
    have h₂ : x ∈ A → x ∈ B := @h x
    tauto
  have hd : Disjoint (B \ A) (A \ J) := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  simp only [bernoulliWeight, he, Finset.prod_union hd, Finset.prod_const]
  exact le_of_eq (mul_left_comm _ _ _)

theorem exists_prescription [Fintype G] (B : Finset ι) (p : ℝ) (b : ι → G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    ∃ (A : Finset ι) (g : G), A ⊆ B ∧
      (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G ∧
      (∃ J ⊆ A, (∏ i ∈ J, b i) = g) ∧
      ∀ (H : Type) [CommGroup H] [Fintype H] (v : ι → H) (D : ℝ), 0 < D →
        (B.card : ℝ) * (2*p*Fintype.card H) ≤ D/4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1/4 → (∀ h : H, h ^ L = 1) →
        (1 - (1 - (1-p)^L)) ^ (B \ A).card *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L ≤
          mass B (1 - (1-p)^L) (fun i => (b i, v i)) (g^L, 1) := by
  obtain ⟨A, g, ha, _, hc, hl, hm⟩ := exists_maximal_mass_class B p b hp hp1
  refine ⟨A, g, ha, hc, ?_, ?_⟩
  · by_contra! h
    have hz : A.powerset.filter (fun J => (∏ i ∈ J, b i) = g) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      exact h J (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) (Finset.mem_filter.mp hJ).2
    rw [mass, hz, Finset.sum_empty] at hl
    exact (not_le_of_gt (by positivity)) hl
  intro K _ _ v D hD hs hx he
  obtain ⟨h, hmass, hbound⟩ := exists_joint_mass_class A p b v g hp hp1 hm
  have ht : 0 ≤ 2*p*(Fintype.card K : ℝ) := by positivity
  have hs' := (mul_le_mul_of_nonneg_right
    (show (A.card : ℝ) ≤ B.card by exact_mod_cast Finset.card_le_card ha) ht).trans hs
  have hi := power_mass A p hp hp1 (fun i => (b i, v i)) (g,h) L hD ht hs' hx (by
    intro i hi
    refine le_trans ?_ (hbound i hi)
    exact le_of_eq (Finset.sum_congr (by ext; simp) (fun _ _ => rfl)))
  rw [Prod.pow_mk, he] at hi
  have hq : 0 ≤ 1 - (1-p)^L :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ hp))
  have hq1 : 1 - (1-p)^L ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)
  refine le_trans ?_ (mass_restrict ha hq hq1 _ _)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hi) (pow_nonneg (sub_nonneg.mpr hq1) _)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)).trans hmass)
      (by norm_num)) L

end BPSW.OldPrescription
end

/- Adapted from BPSW.OldQuotient in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldQuotient

open JointBernoulli

variable {ι G D : Type*} [CommGroup G] [CommGroup D]

noncomputable def pull (π : G →* D) (ψ : AddChar (Additive D) ℂ) :
    AddChar (Additive G) ℂ := ψ.compAddMonoidHom π.toAdditive

private theorem pull_injective (π : G →* D) (hπ : Function.Surjective π) :
    Function.Injective (pull π) := by
  apply AddChar.compAddMonoidHom_injective_left
  intro y
  obtain ⟨x, hx⟩ := hπ y.toMul
  exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩

theorem exists_pull (π : G →* D) (hπ : Function.Surjective π)
    (χ : AddChar (Additive G) ℂ)
    (h : ∀ x : G, π x = 1 → χ (Additive.ofMul x) = 1) :
    ∃ ψ : AddChar (Additive D) ℂ, pull π ψ = χ := by
  choose f hf using hπ
  have he (x y : G) (heq : π x = π y) :
      χ (Additive.ofMul x) = χ (Additive.ofMul y) := by
    have hz := h (x * y⁻¹) (by rw [map_mul, map_inv, heq, mul_inv_cancel])
    have hv := χ.map_add_eq_mul (Additive.ofMul (x * y⁻¹)) (Additive.ofMul y)
    rw [hz, one_mul] at hv
    change χ (Additive.ofMul (x * y⁻¹ * y)) = _ at hv
    rwa [inv_mul_cancel_right] at hv
  let ψ : AddChar (Additive D) ℂ :=
    { toFun := fun y => χ (Additive.ofMul (f y.toMul))
      map_zero_eq_one' := h _ (hf 1)
      map_add_eq_mul' := by
        intro y z
        refine (he (f (y.toMul * z.toMul)) (f y.toMul * f z.toMul) ?_).trans
          (χ.map_add_eq_mul (Additive.ofMul (f y.toMul)) (Additive.ofMul (f z.toMul)))
        rw [hf, map_mul, hf, hf] }
  refine ⟨ψ, ?_⟩
  apply DFunLike.ext
  intro x
  exact he (f (π x.toMul)) x.toMul (hf _)

variable [Fintype D]

theorem projected_sum (π : G →* D) (hπ : Function.Surjective π)
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (y : G) :
    (∑ χ ∈ Finset.univ.image (pull π),
      χ (Additive.ofMul y⁻¹) * bernoulliCoefficient S p b χ) =
    (Fintype.card D : ℂ) *
      ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, π (b i)) = π y),
        (bernoulliWeight S p J : ℂ) := by
  rw [Finset.sum_image (pull_injective π hπ).injOn,
    ← bernoulli_target_fourier_eq_weight S p (fun i => π (b i)) (π y)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  change ψ (Additive.ofMul (π y⁻¹)) * _ = _
  rw [map_inv]
  rfl

variable [Fintype G]

theorem obstruction (π : G →* D) (hπ : Function.Surjective π)
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (y : G) (E : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (hmiss : ¬ ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, b i) = y)
    (hgap : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      (Fintype.card D : ℝ) *
        ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, π (b i)) = π y),
          bernoulliWeight S p J) :
    ∃ χ : AddChar (Additive G) ℂ, bernoulliEnergy S p b χ < E ∧
      ∃ x : G, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1 := by
  have hpart : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      ‖∑ χ ∈ Finset.univ.image (pull π),
        χ (Additive.ofMul y⁻¹) * bernoulliCoefficient S p b χ‖ := by
    rw [projected_sum π hπ, norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs]
    exact hgap.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  obtain ⟨χ, hχ, hE⟩ :=
    exists_low_energy_character_of_missing_nonempty_target S p b y _ E hp hmiss hpart
  refine ⟨χ, hE, ?_⟩
  by_contra! h
  obtain ⟨ψ, hψ⟩ := exists_pull π hπ χ h
  exact hχ (Finset.mem_image.mpr ⟨ψ, Finset.mem_univ _, hψ⟩)

end BPSW.OldQuotient
end

/- Adapted from BPSW.OldHit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldHit

open JointBernoulli OldPrescription OldQuotient OldBernoulliClass

variable {ι G : Type*} [CommGroup G] [Fintype G]

theorem hit_or_near (B : Finset ι) (p : ℝ) (b : ι → G) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (L : ℕ) {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ (g : G) (t : ℕ), (∃ J ⊆ B, (∏ i ∈ J, b i) = g) ∧ 2 ^ t ≤ Fintype.card G ∧
      ∀ (H : Type) [CommGroup H] [Fintype H] (D : ℝ), 0 < D →
        (B.card : ℝ) * (2*p*Fintype.card H) ≤ D/4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1/4 → (∀ h : H, h ^ L = 1) →
      ∀ (V : Type) [CommGroup V] [Fintype V] (π : V →* G × H), Function.Surjective π →
      ∀ (u : ι → V) (y : V) (E : ℝ), (∀ i ∈ B, (π (u i)).1 = b i) → π y = (g^L, 1) →
        (Fintype.card V : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*E)/2)) <
        (Fintype.card (G × H) : ℝ) * ((1-q)^t *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L) →
        (∃ J ⊆ B, J.Nonempty ∧ (∏ i ∈ J, u i) = y) ∨
        ∃ χ : AddChar (Additive V) ℂ,
          (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2) < E ∧
          ∃ x : V, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1 := by
  obtain ⟨A, g, ha, hc, ⟨J, hJ, hprod⟩, hμ⟩ := exists_prescription B p b hp hp1 L
  refine ⟨g, (B \ A).card, ⟨J, hJ.trans ha, hprod⟩, hc, ?_⟩
  intro H _ _ D hD hs hx he V _ _ π hπ u y E hu hy hgap
  let v (i : ι) := (π (u i)).2
  have hm := hμ H v D hD hs hx he
  rw [← heq] at hm
  have hf : B.powerset.filter (fun K => (∏ i ∈ K, (b i, v i)) = (g ^ L, 1)) =
      B.powerset.filter (fun K => (∏ i ∈ K, π (u i)) = π y) := by
    ext K
    rw [Finset.mem_filter, Finset.mem_filter, hy]
    refine and_congr_right fun hK => ?_
    have hprod' : (∏ i ∈ K, (b i, v i)) = ∏ i ∈ K, π (u i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hu i (Finset.mem_powerset.mp hK hi)]
    rw [hprod']
  unfold mass at hm
  by_cases hit : ∃ K ⊆ B, K.Nonempty ∧ (∏ i ∈ K, u i) = y
  · exact Or.inl hit
  right
  obtain ⟨χ, hχ, hker⟩ := obstruction π hπ B (fun _ => q) u y (q*(1-q)*E)
    (fun _ _ => ⟨hq.le, hq1.le⟩) hit (by
      rw [Finset.prod_const]
      refine hgap.trans_le (mul_le_mul_of_nonneg_left (le_trans hm ?_) (Nat.cast_nonneg _))
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      refine Eq.trans ?_ (Eq.trans hf ?_) <;> ext <;> simp)
  unfold bernoulliEnergy at hχ
  rw [← Finset.mul_sum] at hχ
  exact ⟨χ, lt_of_mul_lt_mul_left hχ (mul_nonneg hq.le (sub_nonneg.mpr hq1.le)), hker⟩

end BPSW.OldHit
end

/- Adapted from BPSW.OldPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldPower

open OldQuotient

variable {ι V D R : Type*} [CommGroup V] [CommGroup D] [CommGroup R]

private theorem pow_bound (z : ℂ) (hz : ‖z‖ = 1) (E : ℕ) :
    ‖1 - z^E‖ ≤ (E : ℝ) * ‖1-z‖ := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    calc
      _ = ‖(1-z) + z * (1-z^E)‖ := by congr 1; ring
      _ ≤ ‖1-z‖ + ‖z * (1-z^E)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hz, one_mul]; exact add_le_add le_rfl ih

variable [Fintype V]

theorem power_error (S : Finset ι) (u : ι → V) (χ : AddChar (Additive V) ℂ) (E : ℕ) :
    (∑ i ∈ S, ‖1 - (χ ^ E) (Additive.ofMul (u i))‖ ^ 2) ≤
      (E : ℝ) ^ 2 * ∑ i ∈ S, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [AddChar.pow_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pow_bound _ (χ.norm_apply _) E) _

theorem rough_order [Fintype R] (S : Finset ι) (u : ι → V) (π : V →* D) (inc : R →* V)
    (K : Set V) (E M : ℕ) (e : ℝ)
    (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E)
    (hpre : ∀ x : V, π x = 1 → ∃ z ∈ K, z ^ E = x)
    (hpure : ∀ ψ : AddChar (Additive V) ℂ, pull inc ψ = 1 →
      (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i))‖ ^ 2) ≤ (E : ℝ)^2 * e →
      ∀ z ∈ K, ψ (Additive.ofMul z) = 1)
    (χ : AddChar (Additive V) ℂ)
    (hχ : (∑ i ∈ S, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2) < e)
    (hker : ∃ x : V, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1) :
    M < orderOf (pull inc χ) := by
  obtain ⟨x, hx, hn⟩ := hker
  obtain ⟨z, hz, rfl⟩ := hpre x hx
  by_contra! hsmall
  have hd : orderOf (pull inc χ) ∣ E :=
    hm _ (orderOf_pos (pull inc χ)) hsmall
  have hp : pull inc (χ ^ E) = 1 := by
    have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    exact (show pull inc (χ ^ E) = (pull inc χ) ^ E by
      apply DFunLike.ext; intro y; rfl).trans hh
  have he := (power_error S u χ E).trans
    (mul_le_mul_of_nonneg_left hχ.le (sq_nonneg _))
  have hone := hpure _ hp he z hz
  rw [AddChar.pow_apply] at hone
  apply hn
  exact (map_pow χ.toMonoidHom z E).trans hone

end BPSW.OldPower
end

/- Adapted from BPSW.OldPowerImage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.OldPowerImage

variable {U : Type*} [CommGroup U]

def powerImage (K : Subgroup U) (e : ℕ) : Subgroup U :=
  K.map (powMonoidHom e)

theorem mem_powerImage_iff (K : Subgroup U) (e : ℕ) (x : U) :
    x ∈ powerImage K e ↔ ∃ z ∈ K, z ^ e = x :=
  Subgroup.mem_map

theorem quotient_powerImage_eq_one_iff (K : Subgroup U) (e : ℕ) (x : U) :
    QuotientGroup.mk' (powerImage K e) x = 1 ↔ ∃ z ∈ K, z ^ e = x :=
  (QuotientGroup.eq_one_iff x).trans (mem_powerImage_iff K e x)

variable [Finite U]

theorem index_powerImage (K : Subgroup U) (e : ℕ) :
    (powerImage K e).index = K.index * Nat.card {z : K // (z : U) ^ e = 1} := by
  let f : U →* U := powMonoidHom e
  have hCard : Nat.card {z : K // (z : U) ^ e = 1} * Nat.card (powerImage K e) =
      Nat.card K := by
    change Nat.card (f.ker.subgroupOf K) * Nat.card (K.map f) = Nat.card K
    rw [← Subgroup.relIndex_ker (K := K) f]
    exact (f.ker.subgroupOf K).card_mul_index
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(powerImage K e)))
  calc
    Nat.card (powerImage K e) * (powerImage K e).index = Nat.card U :=
      (powerImage K e).card_mul_index
    _ = Nat.card K * K.index := K.card_mul_index.symm
    _ = _ := by
      rw [← hCard]
      ac_rfl

theorem index_powerImage_le (K : Subgroup U) (e : ℕ) :
    (powerImage K e).index ≤ K.index * Nat.card {z : U // z ^ e = 1} := by
  rw [index_powerImage]
  apply Nat.mul_le_mul_left
  exact Nat.card_le_card_of_injective
    (fun z : {z : K // (z : U) ^ e = 1} => (⟨z.val.val, z.property⟩ : {z : U // z ^ e = 1}))
    (by
      intro x y h
      have hVal : x.val.val = y.val.val :=
        congrArg (fun z : {z : U // z ^ e = 1} => z.val) h
      exact Subtype.ext (Subtype.ext hVal))

end BPSW.OldPowerImage
end

/- Adapted from BPSW.LocalImage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.LocalImage

variable {ι U : Type*} {G : ι → Type*} [CommGroup U] [∀ i, CommGroup (G i)]

private def coordinatePower (m : ι → ℕ) : (∀ i, G i) →* (∀ i, G i) where
  toFun x i := (x i) ^ m i
  map_one' := funext fun i => one_pow (m i)
  map_mul' x y := funext fun i => mul_pow (x i) (y i) (m i)

def localImage (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) : Subgroup U :=
  (coordinatePower m).range.map ρ.toMonoidHom

theorem mem_localImage_iff (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) (z : U) :
    z ∈ localImage ρ m ↔ ∃ x : ∀ i, G i, ρ (fun i => (x i) ^ m i) = z := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    exact ⟨x, h⟩
  · rintro ⟨x, hx⟩
    exact ⟨coordinatePower m x, ⟨x, rfl⟩, hx⟩

variable [Fintype ι] [∀ i, Finite (G i)]

theorem index_eq_prod_card_roots (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) :
    (localImage ρ m).index = ∏ i, Nat.card {x : G i // x ^ m i = 1} := by
  let f := coordinatePower (G := G) m
  let e : ↥f.ker ≃ (∀ i, {x : G i // x ^ m i = 1}) :=
    { toFun := fun x i => ⟨x.val i, congrFun (show f x.val = 1 from x.property) i⟩
      invFun := fun x => ⟨fun i => (x i).val, funext fun i => (x i).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  calc
    (localImage ρ m).index = f.range.index := Subgroup.index_map_equiv f.range ρ
    _ = Nat.card f.ker := Subgroup.index_range
    _ = Nat.card (∀ i, {x : G i // x ^ m i = 1}) := Nat.card_congr e
    _ = _ := Nat.card_pi

theorem index_le [∀ i, IsCyclic (G i)] (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) :
    (localImage ρ m).index ≤ ∏ i, m i := by
  rw [index_eq_prod_card_roots]
  apply Finset.prod_le_prod'
  intro i _
  letI : Fintype (G i) := Fintype.ofFinite _
  letI : Fintype {x : G i // x ^ m i = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (hm i)

end BPSW.LocalImage
end

/- Adapted from BPSW.LocalJoin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.LocalJoin

variable {α G : Type*} [CommGroup G] [Finite G]

private theorem join_pow {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    (Nat.lcm a b)^n = Nat.lcm (a^n) (b^n) := by
  apply Nat.factorization_inj (show (Nat.lcm a b)^n ≠ 0 from
    pow_ne_zero _ (Nat.lcm_ne_zero ha hb)) (show Nat.lcm (a^n) (b^n) ≠ 0 from
    Nat.lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  rw [Nat.factorization_pow, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Nat.factorization_pow, Nat.factorization_pow]
  ext p
  simp only [Finsupp.sup_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (Nat.mul_max_mul_left _ _ _).symm

private theorem join_dvd (S : Finset α) (f : α → ℕ) (hn : ∀ i, f i ≠ 0)
    (n b : ℕ) (h : ∀ i ∈ S, f i ^ n ∣ b) : (S.lcm f)^n ∣ b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S _ ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm (f j) (S.lcm f))^n ∣ b
    rw [join_pow (hn j) (Finset.lcm_ne_zero_iff.mpr fun i _ => hn i)]
    exact Nat.lcm_dvd (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Finite G] in
private theorem flip_dvd (S : Finset α) (u : α → G) (j : α) (hj : j ∉ S) :
    orderOf (u j) ^ S.powerset.card ∣
      ∏ J ∈ (insert j S).powerset, orderOf (∏ i ∈ J, u i) := by
  rw [Finset.prod_powerset_insert hj, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro J hJ
  have hn : j ∉ J := fun h => hj (Finset.mem_powerset.mp hJ h)
  rw [Finset.prod_insert hn, mul_comm (u j)]
  exact (Commute.orderOf_dvd_lcm_mul (Commute.all _ _)).trans (Nat.lcm_dvd_mul _ _)

theorem coordinate_dvd (S : Finset α) (u : α → G) :
    (S.lcm fun i => orderOf (u i)) ^ S.powerset.card ∣
      (∏ J ∈ S.powerset, orderOf (∏ i ∈ J, u i)) ^ 2 := by
  refine join_dvd S _ (fun i => (orderOf_pos _).ne') _ _ ?_
  intro j hj
  have h := flip_dvd (S.erase j) u j (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hj] at h
  have hn : S.powerset.card = (S.erase j).powerset.card * 2 := by
    rw [Finset.card_powerset, Finset.card_powerset, ← pow_succ,
      Finset.card_erase_add_one hj]
  rw [hn, pow_mul]
  exact pow_dvd_pow_of_dvd h 2

variable {ι : Type*} {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

noncomputable def capacity (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) : ℕ :=
  ∏ i ∈ I, S.lcm fun j => orderOf (u i j)

noncomputable def weight (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) : ℕ :=
  ∏ i ∈ I, orderOf (∏ j ∈ S, u i j)

theorem capacity_dvd (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    capacity I S u ^ S.powerset.card ∣ ∏ J ∈ S.powerset, weight I J u ^ 2 := by
  unfold capacity weight
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm (s := S.powerset)]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [Finset.prod_pow]
  exact coordinate_dvd S (u i)

theorem exists_large (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ J ⊆ S, capacity I S u ≤ weight I J u ^ 2 := by
  by_contra! h
  have hp (J : Finset α) : 0 < weight I J u ^ 2 :=
    pow_pos (Finset.prod_pos fun _ _ => orderOf_pos _) _
  have hle := Nat.le_of_dvd (Finset.prod_pos fun J _ => hp J) (capacity_dvd I S u)
  apply (not_lt_of_ge hle)
  rw [← Finset.prod_const]
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun J _ => hp J) (fun J hJ => h J (Finset.mem_powerset.mp hJ)) ⟨∅, by simp⟩

end BPSW.LocalJoin
end

/- Adapted from BPSW.LocalCompression in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.LocalCompression

open LocalJoin
variable {α ι : Type*} {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

private theorem double_of_dvd_lt {a b : ℕ} (h : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨k, rfl⟩ := h
  have hk : 1 < k := by
    by_contra! hle
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left a hle)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hk

theorem compress (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ T ⊆ S, 2 ^ T.card ≤ capacity I S u ∧
      ∀ i ∈ I, (T.lcm fun j => orderOf (u i j)) = S.lcm fun j => orderOf (u i j) := by
  let c (i : ι) (T : Finset α) := T.lcm fun j => orderOf (u i j)
  have hc (i : ι) (T : Finset α) : 0 < c i T := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp [capacity], fun _ _ => rfl⟩
  | @insert j S hj ih =>
    obtain ⟨T, ht, hpow, he⟩ := ih
    have hd (i : ι) : c i S ∣ c i (insert j S) := by
      exact Finset.lcm_dvd fun _ hm => Finset.dvd_lcm (Finset.mem_insert_of_mem hm)
    have hdiv : capacity I S u ∣ capacity I (insert j S) u := by
      unfold capacity
      apply Finset.prod_dvd_prod_of_dvd
      exact fun i _ => hd i
    by_cases h : ∀ i ∈ I, c i S = c i (insert j S)
    · have hcap : capacity I S u = capacity I (insert j S) u :=
        Finset.prod_congr rfl h
      exact ⟨T, ht.trans (Finset.subset_insert _ _), hpow.trans_eq hcap,
        fun i hi => (he i hi).trans (h i hi)⟩
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      have hle (l : ι) : c l S ≤ c l (insert j S) := Nat.le_of_dvd (hc _ _) (hd l)
      have hlt : capacity I S u < capacity I (insert j S) u :=
        Finset.prod_lt_prod₀ (fun l _ => hc l S) (fun l _ => hle l)
          ⟨i, hi, lt_of_le_of_ne (hle i) hne⟩
      refine ⟨insert j T, Finset.insert_subset_insert j ht, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun hjT => hj (ht hjT)), pow_succ']
        exact (Nat.mul_le_mul_left 2 hpow).trans (double_of_dvd_lt hdiv hlt)
      · intro l hl
        rw [Finset.lcm_insert, Finset.lcm_insert, he l hl]

theorem short_product (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ J ⊆ S, 2 ^ J.card ≤ capacity I S u ∧ capacity I S u ≤ weight I J u ^ 2 := by
  obtain ⟨T, ht, hpow, he⟩ := compress I S u
  obtain ⟨J, hj, hbig⟩ := exists_large I T u
  have heq : capacity I T u = capacity I S u := Finset.prod_congr rfl he
  rw [heq] at hbig
  exact ⟨J, hj.trans ht, (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Finset.card_le_card hj)).trans hpow, hbig⟩

omit [∀ i, Finite (U i)] in
theorem capacity_dvd_card (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    capacity I S u ∣ ∏ i ∈ I, Nat.card (U i) := by
  unfold capacity
  apply Finset.prod_dvd_prod_of_dvd
  exact fun _ _ => Finset.lcm_dvd fun _ _ => orderOf_dvd_natCard _

end BPSW.LocalCompression
end

/- Adapted from BPSW.LocalPure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.LocalPure

open LocalJoin LocalCompression
variable {α ι P : Type*} [CommGroup P]

noncomputable def err (B : Finset α) (f : α → P →* ℂ) (z : P) : ℝ :=
  ∑ i ∈ B, ‖1 - f i z‖ ^ 2

private theorem product_dist (s : Finset P) (f : P →* ℂ) (hf : ∀ z, ‖f z‖ = 1) :
    ‖1 - f (∏ z ∈ s, z)‖ ≤ ∑ z ∈ s, ‖1 - f z‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    rw [Finset.prod_insert hz, map_mul, Finset.sum_insert hz]
    calc
      _ = ‖(1 - f z) + f z * (1 - f (∏ y ∈ s, y))‖ := by congr 1; ring
      _ ≤ ‖1 - f z‖ + ‖f z * (1 - f (∏ y ∈ s, y))‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hf, one_mul]; exact add_le_add le_rfl ih

theorem err_prod (B : Finset α) (f : α → P →* ℂ) (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1)
    (s : Finset P) {e : ℝ} (hs : ∀ z ∈ s, err B f z ≤ e) :
    err B f (∏ z ∈ s, z) ≤ (s.card : ℝ)^2 * e := by
  calc
    _ ≤ ∑ i ∈ B, (s.card : ℝ) * ∑ z ∈ s, ‖1 - f i z‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (product_dist s (f i) (hf i hi)) 2).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun z => ‖1 - f i z‖)
    _ = (s.card : ℝ) * ∑ z ∈ s, err B f z := by
      rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    _ ≤ (s.card : ℝ) * ∑ _z ∈ s, e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

variable {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

theorem capacity_le (I : Finset ι) (π : ∀ i, P →* U i)
    (B : Finset α) (f : α → P →* ℂ) (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1)
    (S : Finset P) {e : ℝ} (he : 0 ≤ e) (hs : ∀ z ∈ S, err B f z ≤ e)
    (N W : ℕ) (hN : (∏ i ∈ I, Nat.card (U i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i ∈ I, orderOf (π i z)) ≤ W) :
    capacity I S (fun i z => π i z) ≤ W ^ 2 := by
  let u := fun (i : ι) (z : P) => π i z
  obtain ⟨J, hJ, hsmall, hbig⟩ := short_product I S u
  have hc : capacity I S u ≤ ∏ i ∈ I, Nat.card (U i) :=
    Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.card_pos) (capacity_dvd_card I S u)
  have hn : J.card ≤ N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hsmall.trans (hc.trans hN))
  have h := err_prod B f hf J (fun z hz => hs z (hJ hz))
  have hbound := hW _ (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _) he))
  simp only [map_prod] at hbound
  exact hbig.trans (Nat.pow_le_pow_left hbound 2)

end BPSW.LocalPure
end

/- Adapted from BPSW.OldProjection in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldProjection

open OldPowerImage
variable {A U R : Type*} [CommGroup A] [CommGroup U] [CommGroup R]

abbrev oldGroup (A : Type*) (K : Subgroup U) (E : ℕ) :=
  A × (U ⧸ (powerImage K E))

abbrev lateGroup (R : Type*) [CommGroup R] (E : ℕ) :=
  R ⧸ powerImage (⊤ : Subgroup R) E

def project (K : Subgroup U) (E : ℕ) :
    (A × U × R) →* oldGroup A K E × lateGroup R E where
  toFun x := ((x.1, QuotientGroup.mk' (powerImage K E) x.2.1),
    QuotientGroup.mk' (powerImage (⊤ : Subgroup R) E) x.2.2)
  map_one' := by simp
  map_mul' x y := by simp

theorem project_onto (K : Subgroup U) (E : ℕ) :
    Function.Surjective (project (A := A) (R := R) K E) := by
  rintro ⟨⟨a, y⟩, z⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) y
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (powerImage (⊤ : Subgroup R) E) z
  exact ⟨(a, u, r), rfl⟩

theorem late_pow (E : ℕ) (h : lateGroup R E) : h ^ E = 1 := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (powerImage (⊤ : Subgroup R) E) h
  rw [← map_pow, quotient_powerImage_eq_one_iff]
  exact ⟨r, Subgroup.mem_top _, rfl⟩

theorem project_root (K : Subgroup U) (E : ℕ) (x : A × U × R)
    (hx : project K E x = 1) :
    ∃ z ∈ {y : A × U × R | y.1 = 1 ∧ y.2.1 ∈ K}, z ^ E = x := by
  have ha : x.1 = 1 := congrArg (fun p : oldGroup A K E × lateGroup R E => p.1.1) hx
  have hu : QuotientGroup.mk' (powerImage K E) x.2.1 = 1 :=
    congrArg (fun p : oldGroup A K E × lateGroup R E => p.1.2) hx
  have hr : QuotientGroup.mk' (powerImage (⊤ : Subgroup R) E) x.2.2 = 1 :=
    congrArg (fun p : oldGroup A K E × lateGroup R E => p.2) hx
  obtain ⟨u, hK, heu⟩ := (quotient_powerImage_eq_one_iff _ _ _).mp hu
  obtain ⟨r, _, her⟩ := (quotient_powerImage_eq_one_iff _ _ _).mp hr
  refine ⟨(1, u, r), ⟨rfl, hK⟩, ?_⟩
  rw [Prod.pow_mk, Prod.pow_mk, one_pow, heu, her, ← ha]

end BPSW.OldProjection
end

/- Adapted from BPSW.SharedWeakCofactor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SharedWeakCofactor

set_option maxHeartbeats 1500000 in
private theorem scalar_annihilates_of_pred_dvd {a m : ℕ} (ha : a.Prime) (haOdd : Odd a)
    (hDiv : a - 1 ∣ m) : (2 : ZMod a) ^ m = 1 := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hPrime : (2 : ZMod a) ^ (a - 1) = 1 := prime_implies_fermat2 ha ha2
  obtain ⟨l, hl⟩ := hDiv
  rw [hl, pow_mul, hPrime, one_pow]

set_option maxHeartbeats 1500000 in
private theorem lucas_annihilates_of_succ_dvd {a m : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (hDiv : a + 1 ∣ m) : lucasU (1 : ZMod a) (-1) m = 0 := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hD5 : jacobiSym (1 - 4 * (-1)) a = -1 := by simpa using haChar
  have hPrime : lucasU (1 : ZMod a) (-1) (a + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
      prime_ordinaryLucas_of_jacobi ha ha2 (-1) hD5
  have hTwo : IsUnit (2 : ZMod a) :=
    (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr haOdd)
  have hUnit : IsUnit (-1 : ZMod a) := isUnit_one.neg
  have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mp hPrime
  exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr (hRank.trans hDiv)

set_option maxHeartbeats 1500000 in
theorem scalar_lift_of_pred_quotient_dvd {a P q : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (hq : q ∣ a - 1)
    (hDiv : (a - 1) / q ∣ P - 1) :
    (2 : ZMod a) ^ (q * (P - 1)) = 1 := by
  apply scalar_annihilates_of_pred_dvd ha haOdd
  calc
    a - 1 = q * ((a - 1) / q) := (Nat.mul_div_cancel' hq).symm
    _ ∣ q * (P - 1) := Nat.mul_dvd_mul_left q hDiv

set_option maxHeartbeats 1500000 in
theorem lucas_lift_of_succ_quotient_dvd {a P q : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (hq : q ∣ a + 1) (hDiv : (a + 1) / q ∣ P - 1) :
    lucasU (1 : ZMod a) (-1) (q * (P - 1)) = 0 := by
  apply lucas_annihilates_of_succ_dvd ha haOdd haChar
  calc
    a + 1 = q * ((a + 1) / q) := (Nat.mul_div_cancel' hq).symm
    _ ∣ q * (P - 1) := Nat.mul_dvd_mul_left q hDiv

set_option maxHeartbeats 1500000 in
theorem shared_weak_cofactor_iff {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 5])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let P := ∏ p ∈ J, p
    let N := a * P
    InputGuards N 0 ∧ ¬ N.Prime ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N 0 ∧ ¬ N.Prime ∧
    (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0)
  have hP : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hP
  have haN : a ∣ N := dvd_mul_right a P
  have hN3 : 3 ≤ N := (by omega : 3 ≤ a).trans (Nat.le_of_dvd hNPos haN)
  have hPOdd : Odd P := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (hPrime p hp).2.2.1))
  have hNOdd : Odd N := haOdd.mul hPOdd
  have hMod5 : N ≡ a [MOD 5] := by simpa only [N, P, mul_one] using hResidue.mul_left a
  have hSame : jacobiSym (N : ℤ) 5 = jacobiSym (a : ℤ) 5 := by
    apply jacobiSym.mod_left'
    rw [← Int.natCast_mod, ← Int.natCast_mod]
    exact congrArg (fun x : ℕ => (x : ℤ)) hMod5
  have hNChar : jacobiSym 5 N = -1 := calc
    jacobiSym 5 N = jacobiSym (N : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hNOdd
    _ = jacobiSym (a : ℤ) 5 := hSame
    _ = jacobiSym 5 a :=
      (jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) haOdd).symm
    _ = -1 := haChar
  have hGuard := d5_inputGuards_of_jacobi_neg_one hN3 hNOdd hNChar
  have hZeroQ : selfridgeQ 0 = -1 := by decide
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hPrimeAll (p : ℕ) (hp : p ∈ insert a J) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ha
    · exact (hPrime p hpJ).1
  have hComposite : ¬ N.Prime := by
    rw [hFac]
    apply distinct_prime_product_not_prime _ hPrimeAll
    rw [Finset.card_insert_of_notMem haJ]
    have := Finset.card_pos.mpr hJ
    omega
  have hWWLocal : bpswWW N = true ↔
      (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0 := by
    constructor
    · intro hWW
      rcases (bpswWW_spec N).mp hWW with hTwo | ⟨l, hGuard', hF, hL⟩
      · omega
      · have hSel : l = 0 := selected_unique hGuard'.2.2.2.1 hGuard.2.2.2.1
        subst l
        have hF' := congrArg (ZMod.castHom haN (ZMod a)) hF
        have hL' : lucasU (1 : ZMod N) (-1) (N + 1) = 0 := by
          simpa only [OrdinaryLucas, hZeroQ, Int.cast_neg, Int.cast_one] using hL
        have hL'' := congrArg (ZMod.castHom haN (ZMod a)) hL'
        exact ⟨by simpa only [map_pow, map_ofNat, map_one] using hF',
          by simpa only [map_lucasU, map_one, map_neg, map_zero] using hL''⟩
    · intro hLocal
      have hAll (p : ℕ) (hp : p ∈ insert a J) :
          (2 : ZMod p) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod p) (-1) (N + 1) = 0 := by
        rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal
        · obtain ⟨hpPrime, _, hpOdd, hpChar⟩ := hPrime p hpJ
          exact ⟨scalar_annihilates_of_pred_dvd hpPrime hpOdd (hNeighbours p hpJ).1,
            lucas_annihilates_of_succ_dvd hpPrime hpOdd hpChar (hNeighbours p hpJ).2⟩
      have hCast (w : ℤ) (hw : ∀ p ∈ insert a J, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
        hFac.symm ▸ intCast_zero_of_distinct_primes _ w hPrimeAll hw
      have hF : Fermat2 N := by
        have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
          apply hCast
          intro p hp
          simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using
            sub_eq_zero.mpr (hAll p hp).1
        exact sub_eq_zero.mp (by simpa only
          [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero)
      have hL : OrdinaryLucas N 1 (selfridgeQ 0 : ZMod N) := by
        have hZero : ((lucasU (1 : ℤ) (-1) (N + 1) : ℤ) : ZMod N) = 0 := by
          apply hCast
          intro p hp
          simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one] using (hAll p hp).2
        simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one, OrdinaryLucas, hZeroQ] using hZero
      exact (bpswWW_spec N).mpr (Or.inr ⟨0, hGuard, hF, hL⟩)
  exact ⟨hGuard, hComposite, hWWLocal.trans
    (SharedNeighbourStarter.local_weak_at_prime_iff_cofactor_index ha haOdd haChar hP)⟩

end BPSW.SharedWeakCofactor
end

/- Adapted from BPSW.SharedInertStages in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SharedInertStages

set_option maxHeartbeats 1500000 in
private theorem negative_power_at_odd_index {R : Type*} [Monoid R] [HasDistribNeg R]
    (g : R) {m c d : ℕ} (hd : Odd d) (hNe : (-1 : R) ≠ 1)
    (hKnown : g ^ (m * c) = -1) (hSquare : (g ^ (m * d)) ^ 2 = 1) :
    g ^ (m * d) = -1 := by
  have hFirstNe : g ^ (m * d) ≠ 1 := by
    intro hOne
    have h := congrArg (fun x : R => x ^ c) hOne
    rw [← pow_mul, show m * d * c = m * c * d by ring, pow_mul,
      hKnown, hd.neg_one_pow, one_pow] at h
    exact hNe h
  have hKnownSquare : (g ^ (m * c)) ^ 2 = 1 := by
    rw [hKnown, pow_two, neg_mul_neg, one_mul]
  exact (pow_involution_unique g (m * d) (m * c) hSquare hFirstNe
    hKnownSquare (fun h => hNe (hKnown.symm.trans h))).trans hKnown

set_option maxHeartbeats 1500000 in
theorem prime_inert_local_stage {p N s e ep : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hpChar : jacobiSym 5 p = -1)
    (hN : N + 1 = 2 ^ (s + 1) * e) (he : Odd e)
    (hP : p + 1 = 2 ^ (s + 1) * ep) (hep : Odd ep)
    (hL : lucasU (1 : ZMod p) (-1) (N + 1) = 0) :
    if s = 0 then lucasU (1 : ZMod p) (-1) e = 0
    else lucasV (1 : ZMod p) (-1) (2 ^ s * e) = 0 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  let Q : ℤ := -1
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have hTwo : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
  have hQp : Q.natAbs.Coprime p := by simp [Q]
  have hu := intCast_isUnit_of_coprime Q p hQp
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) hu
  have hChar : jacobiSym (1 - 4 * Q) p = -1 := by simpa [Q] using hpChar
  have hPHalf : (p + 1) / 2 = 2 ^ s * ep := by
    have h : p + 1 = (2 ^ s * ep) * 2 := by rw [hP, pow_succ]; ring
    omega
  have hHalf : (g ^ (2 ^ s * ep) : A) = algebraMap (ZMod p) A (jacobiSym Q p : ZMod p) := by
    rw [← hPHalf]
    exact prime_lucasRatio_half_inert hp hp2 Q hQp hChar
  have hPow : g ^ (N + 1) = 1 :=
    (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mp
      (by simpa only [Q, Int.cast_neg, Int.cast_one] using hL)
  by_cases hs : s = 0
  · subst s
    have hp4 : p % 4 = 1 := by
      have hh := Nat.odd_iff.mp hep
      norm_num only [Nat.zero_add, pow_one] at hP
      omega
    have hSign : jacobiSym Q p = 1 := by
      change jacobiSym (-1) p = 1
      rw [jacobiSym.at_neg_one hpOdd, ZMod.χ₄_nat_one_mod_four hp4]
    have hPeriod : g ^ ep = 1 := by
      apply Units.ext
      simpa only [hSign, pow_zero, one_mul, Int.cast_one, map_one,
        Units.val_pow_eq_pow_val, Units.val_one] using hHalf
    have hOddOrder : (orderOf g).Coprime 2 :=
      hep.coprime_two_right.of_dvd_left (orderOf_dvd_of_pow_eq_one hPeriod)
    have hFull : orderOf g ∣ 2 * e := by
      have hh := orderOf_dvd_of_pow_eq_one hPow
      simpa only [hN, Nat.zero_add, pow_one] using hh
    have hePow : g ^ e = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hOddOrder.dvd_of_dvd_mul_left hFull)
    rw [if_pos rfl]
    have hU := (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mpr hePow
    simpa only [Q, Int.cast_neg, Int.cast_one] using hU
  · have hFour : 4 ∣ p + 1 := by
      rw [hP]
      exact (pow_dvd_pow 2 (show 2 ≤ s + 1 by omega)).trans (dvd_mul_right _ _)
    have hp4 : p % 4 = 3 := by
      have hh := Nat.dvd_iff_mod_eq_zero.mp hFour
      omega
    have hSign : jacobiSym Q p = -1 := by
      change jacobiSym (-1) p = -1
      rw [jacobiSym.at_neg_one hpOdd, ZMod.χ₄_nat_three_mod_four hp4]
    have hKnown : g ^ (2 ^ s * ep) = -1 := by
      apply Units.ext
      simpa only [hSign, Int.cast_neg, Int.cast_one, map_neg, map_one,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hHalf
    have hNe : (-1 : Aˣ) ≠ 1 := by
      intro h
      have hre := congrArg (fun x : Aˣ => (x : A).re) h
      change (-1 : ZMod p) = 1 at hre
      exact ZMod.neg_one_ne_one hre
    have hSquare : (g ^ (2 ^ s * e)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 ^ s * e * 2 = 2 ^ (s + 1) * e by rw [pow_succ]; ring, ← hN]
      exact hPow
    have hResult := negative_power_at_odd_index g he hNe hKnown hSquare
    rw [if_neg hs]
    have hV := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hu _).mpr hResult
    simpa only [Q, Int.cast_neg, Int.cast_one] using hV

set_option maxHeartbeats 1500000 in
theorem shared_inert_lucas_iff {N t e : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (ht : 0 < t)
    (hDepth : N + 1 = 2 ^ t * e) (he : Odd e)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hLocalDepth : ∀ p ∈ S, ∃ ep : ℕ, Odd ep ∧ p + 1 = 2 ^ t * ep) :
    OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1) := by
  refine ⟨fun hOrd => ?_, strongLucas_implies_ordinaryLucas⟩
  let s := t - 1
  have hts : t = s + 1 := by dsimp [s]; omega
  have hStages (p : ℕ) (hp : p ∈ S) :
      if s = 0 then lucasU (1 : ZMod p) (-1) e = 0
      else lucasV (1 : ZMod p) (-1) (2 ^ s * e) = 0 := by
    have hpN : p ∣ N := hN.symm ▸ (show p ∣ ∏ r ∈ S, r from Finset.dvd_prod_of_mem id hp)
    obtain ⟨hpPrime, hpOdd, hpChar⟩ := hPrime p hp
    obtain ⟨ep, hep, hpShape⟩ := hLocalDepth p hp
    change lucasU (1 : ZMod N) (-1) (N + 1) = 0 at hOrd
    have hh := congrArg (ZMod.castHom hpN (ZMod p)) hOrd
    apply prime_inert_local_stage hpPrime hpOdd hpChar
      (by simpa only [hts] using hDepth) he (by simpa only [hts] using hpShape) hep
    simpa only [map_lucasU, map_one, map_neg, map_zero] using hh
  have hCast (w : ℤ) (hw : ∀ p ∈ S, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hN.symm ▸ intCast_zero_of_distinct_primes S w (fun p hp => (hPrime p hp).1) hw
  refine ⟨t, e, hDepth, he, ?_⟩
  by_cases hs : s = 0
  · left
    have hZero : ((lucasU (1 : ℤ) (-1) e : ℤ) : ZMod N) = 0 := by
      apply hCast
      intro p hp
      simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one, if_pos hs] using hStages p hp
    simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one] using hZero
  · refine Or.inr ⟨s, by omega, ?_⟩
    have hZero : ((lucasV (1 : ℤ) (-1) (2 ^ s * e) : ℤ) : ZMod N) = 0 := by
      apply hCast
      intro p hp
      simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one, if_neg hs] using hStages p hp
    simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one] using hZero

set_option maxHeartbeats 1500000 in
theorem shared_inert_bpswWW_iff_bpswWS {N t e : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hg : InputGuards N 0) (ht : 0 < t)
    (hDepth : N + 1 = 2 ^ t * e) (he : Odd e)
    (hPrime : ∀ p ∈ S, p.Prime ∧ 5 < p ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hLocalDepth : ∀ p ∈ S, ∃ ep : ℕ, Odd ep ∧ p + 1 = 2 ^ t * ep) :
    bpswWW N = true ↔ bpswWS N = true := by
  constructor
  · intro hWW
    apply (bpswWS_spec N).mpr
    rcases (bpswWW_spec N).mp hWW with hTwo | ⟨k, hg', hF, hL⟩
    · exact Or.inl hTwo
    · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
      subst k
      have hQ : selfridgeQ 0 = -1 := by decide
      have hOrd : OrdinaryLucas N 1 (-1) := by
        simpa only [hQ, Int.cast_neg, Int.cast_one] using hL
      have hStrong := (shared_inert_lucas_iff hN ht hDepth he
        (fun p hp => ⟨(hPrime p hp).1, (hPrime p hp).2.2⟩) hLocalDepth).mp hOrd
      exact Or.inr ⟨0, hg, hF, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hStrong⟩
  · exact fun hWS => (bpswWW_spec N).mpr (acceptsWS_implies_WW ((bpswWS_spec N).mp hWS))

end BPSW.SharedInertStages
end

/- Adapted from BPSW.SparseRow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SparseRow

set_option maxHeartbeats 1500000 in
theorem period_dvd_iff_mark_dvd {m r H T : ℕ}
    (hPeriod : H ∣ m) (hPaid : m / r ∣ T)
    (hMark : r = 1 ∨ (r.Prime ∧ r ∣ m ∧ ¬ r ^ 2 ∣ m ∧ r ∣ H)) :
    H ∣ T ↔ r ∣ T := by
  rcases hMark with rfl | ⟨hr, hrm, hr2, hrH⟩
  · have hmT : m ∣ T := by simpa only [Nat.div_one] using hPaid
    exact ⟨fun _ => one_dvd _, fun _ => hPeriod.trans hmT⟩
  · have hCoprime : r.Coprime (m / r) := hr.coprime_iff_not_dvd.mpr (fun h => by
      have hh := Nat.mul_dvd_mul_left r h
      rw [Nat.mul_div_cancel' hrm, ← pow_two] at hh
      exact hr2 hh)
    refine ⟨hrH.trans, fun h => hPeriod.trans ?_⟩
    calc
      m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
      _ ∣ T := hCoprime.mul_dvd_of_dvd_of_dvd h hPaid

set_option maxHeartbeats 1500000 in
private theorem scalar_period_dvd_predecessor {p : ℕ} (hp : p.Prime) (hpOdd : Odd p) :
    orderOf (2 : ZMod p) ∣ p - 1 :=
  orderOf_dvd_iff_pow_eq_one.mpr (prime_implies_fermat2 hp (hpOdd.ne_two_of_dvd_nat (dvd_refl _)))

set_option maxHeartbeats 1500000 in
private theorem lucas_period_dvd_successor {p : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hpChar : jacobiSym 5 p = -1) : lucasRankMod 1 (-1) p (by simp) ∣ p + 1 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  have hD5 : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p (Nat.coprime_two_left.mpr hpOdd) (by simp) _).mp
  simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 (-1) hD5

set_option maxHeartbeats 1500000 in
theorem squarefree_weak_rows_iff_periods {N : ℕ} (hSq : Squarefree N) (hOdd : Odd N) :
    (Fermat2 N ↔ ∀ p : ℕ, p.Prime → p ∣ N → orderOf (2 : ZMod p) ∣ N - 1) ∧
      (OrdinaryLucas N 1 (-1) ↔ ∀ p : ℕ, p.Prime → p ∣ N →
        lucasRankMod 1 (-1) p (by simp) ∣ N + 1) := by
  have hFac := (Nat.prod_primeFactors_of_squarefree hSq).symm
  have hCast (w : ℤ) (hw : ∀ p ∈ N.primeFactors, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hFac.symm ▸ intCast_zero_of_distinct_primes _ w (fun p hp => (Nat.mem_primeFactors.mp hp).1) hw
  have hRank (p : ℕ) (hpN : p ∣ N) :
      lucasU (1 : ZMod p) (-1) (N + 1) = 0 ↔ lucasRankMod 1 (-1) p (by simp) ∣ N + 1 := by
    simpa only [Int.cast_one, Int.cast_neg] using
      lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr (hOdd.of_dvd_nat hpN)) (by simp) (N + 1)
  constructor
  · constructor
    · intro hF p hp hpN
      have h := congrArg (ZMod.castHom hpN (ZMod p)) hF
      exact orderOf_dvd_of_pow_eq_one (by simpa only [map_pow, map_ofNat, map_one] using h)
    · intro hLocal
      have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
        simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using
          sub_eq_zero.mpr (orderOf_dvd_iff_pow_eq_one.mp (hLocal p hpPrime hpN))
      exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero)
  · constructor
    · intro hL p hp hpN
      change lucasU (1 : ZMod N) (-1) (N + 1) = 0 at hL
      have h := congrArg (ZMod.castHom hpN (ZMod p)) hL
      exact (hRank p hpN).mp (by simpa only [map_lucasU, map_one, map_neg, map_zero] using h)
    · intro hLocal
      have hZero : ((lucasU (1 : ℤ) (-1) (N + 1) : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
        simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg] using
          (hRank p hpN).mpr (hLocal p hpPrime hpN)
      simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg, OrdinaryLucas] using hZero

set_option maxHeartbeats 1500000 in
private theorem scalar_depth_one_of_three_mod_eight {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    (orderOf (2 : ZMod p)).factorization 2 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hChar : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hChar] at hEuler
  have hHalf : (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [show (p - 1) / 2 = p / 2 by omega]
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm
  have hF : (2 : ZMod p) ^ (2 ^ 1 * ((p - 1) / 2)) = 1 := by
    rw [pow_one, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact prime_implies_fermat2 hp hp2
  have hDepth := orderOf_odd_power_twoPart (2 : ZMod p)
    (Nat.odd_iff.mpr (show (p - 1) / 2 % 2 = 1 by omega)) hF
  rw [hHalf, orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hp2] at hDepth
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  simpa only [pow_one] using hDepth.symm

set_option maxHeartbeats 1500000 in
theorem squarefree_weak_strong_rows_iff {N : ℕ}
    (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1) :
    (Fermat2 N ↔ StrongMR2 N) ∧
      (OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1)) := by
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  constructor
  · refine ⟨fun hF => (strongMR2_iff_fermat2_and_prime_twoAdic hN1 hNOdd).mpr ⟨hF, 1, ?_⟩,
      strongMR2_implies_fermat2⟩
    exact fun p hp hpN => scalar_depth_one_of_three_mod_eight hp (hPrime p hp hpN).1
  · apply SharedInertStages.shared_inert_lucas_iff (S := N.primeFactors) (t := 2)
      (e := (N + 1) / 4) (Nat.prod_primeFactors_of_squarefree hSq).symm (by decide)
    · norm_num only [show (2 : ℕ) ^ 2 = 4 by decide]
      omega
    · exact Nat.odd_iff.mpr (by omega)
    · intro p hp
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨hpPrime, hNOdd.of_dvd_nat hpN, (hPrime p hpPrime hpN).2⟩
    · intro p hp
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      have hp8 := (hPrime p hpPrime hpN).1
      refine ⟨(p + 1) / 4, Nat.odd_iff.mpr (by omega), ?_⟩
      norm_num only [show (2 : ℕ) ^ 2 = 4 by decide]
      omega

set_option maxHeartbeats 1500000 in
private theorem original_bools_iff_weak_rows {N : ℕ} (hg : InputGuards N 0)
    (hRows : (Fermat2 N ↔ StrongMR2 N) ∧
      (OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1))) :
    (bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1)) ∧
      (bpswSS N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1)) := by
  have hQ : selfridgeQ 0 = -1 := by decide
  have hWW : bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1) := by
    constructor
    · intro h
      rcases (bpswWW_spec N).mp h with hTwo | ⟨k, hg', hF, hL⟩
      · have := hg.1
        omega
      · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
        subst k
        exact ⟨hF, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hL⟩
    · rintro ⟨hF, hL⟩
      exact (bpswWW_spec N).mpr (Or.inr ⟨0, hg, hF,
        by simpa only [hQ, Int.cast_neg, Int.cast_one] using hL⟩)
  refine ⟨hWW, ?_⟩
  constructor
  · exact fun h => hWW.mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp h)))
  · rintro ⟨hF, hL⟩
    exact (bpswSS_spec N).mpr (Or.inr ⟨0, hg, hRows.1.mp hF,
      by simpa only [hQ, Int.cast_neg, Int.cast_one] using hRows.2.mp hL⟩)

set_option maxHeartbeats 1500000 in
theorem sparse_successor_marks_iff {N : ℕ} (r : ℕ → ℕ)
    (hg : InputGuards N 0) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p + 1) / r p ∣ N + 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → r p = 1 ∨
      ((r p).Prime ∧ r p ∣ p + 1 ∧ ¬ (r p) ^ 2 ∣ p + 1 ∧
        r p ∣ lucasRankMod 1 (-1) p (by simp))) :
    StrongMR2 N ∧
      (bpswWW N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1) ∧
      (bpswSS N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1) := by
  have hRows := squarefree_weak_strong_rows_iff hSq hN8 hPrime
  obtain ⟨hFiff, hLiff⟩ := squarefree_weak_rows_iff_periods hSq hg.2.1
  have hF : Fermat2 N := hFiff.mpr (fun p hp hpN =>
    (scalar_period_dvd_predecessor hp (hg.2.1.of_dvd_nat hpN)).trans (hPred p hp hpN))
  have hMarks : OrdinaryLucas N 1 (-1) ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1 := by
    rw [hLiff]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    exact period_dvd_iff_mark_dvd
      (lucas_period_dvd_successor hp (hg.2.1.of_dvd_nat hpN) (hPrime p hp hpN).2)
      (hPaid p hp hpN) (hMark p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_iff_weak_rows hg hRows
  exact ⟨hRows.1.mp hF, hWW.trans ((and_iff_right hF).trans hMarks),
    hSS.trans ((and_iff_right hF).trans hMarks)⟩

set_option maxHeartbeats 1500000 in
theorem sparse_predecessor_marks_iff {N : ℕ} (r : ℕ → ℕ)
    (hg : InputGuards N 0) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p - 1) / r p ∣ N - 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → r p = 1 ∨
      ((r p).Prime ∧ r p ∣ p - 1 ∧ ¬ (r p) ^ 2 ∣ p - 1 ∧ r p ∣ orderOf (2 : ZMod p))) :
    StrongLucas N 1 (-1) ∧
      (bpswWW N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1) ∧
      (bpswSS N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1) := by
  have hRows := squarefree_weak_strong_rows_iff hSq hN8 hPrime
  obtain ⟨hFiff, hLiff⟩ := squarefree_weak_rows_iff_periods hSq hg.2.1
  have hL : OrdinaryLucas N 1 (-1) := hLiff.mpr (fun p hp hpN =>
    (lucas_period_dvd_successor hp (hg.2.1.of_dvd_nat hpN) (hPrime p hp hpN).2).trans (hSucc p hp hpN))
  have hMarks : Fermat2 N ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1 := by
    rw [hFiff]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    exact period_dvd_iff_mark_dvd
      (scalar_period_dvd_predecessor hp (hg.2.1.of_dvd_nat hpN))
      (hPaid p hp hpN) (hMark p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_iff_weak_rows hg hRows
  exact ⟨hRows.2.mp hL, hWW.trans ((and_iff_left hL).trans hMarks),
    hSS.trans ((and_iff_left hL).trans hMarks)⟩

set_option maxHeartbeats 1500000 in
theorem prime_marks_iff_lcm {N T : ℕ} (hN : N ≠ 0) (r : ℕ → ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ N → r p ∣ T) ↔ N.primeFactors.lcm r ∣ T := by
  rw [Finset.lcm_dvd_iff]
  exact ⟨fun h p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1,
    fun h p hp hpN => h p (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩)⟩

end BPSW.SparseRow
end

