import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book084
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
private noncomputable abbrev secantValue87 (f : ℝ → ℝ) (x : ℝ) := slope f x
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F : Type} [Field F] {x y z a b c : ℝ}

private theorem real_weights (h : DiscreteBound F) (hp : Prices F x y z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * ((x + y) * a * b + (x + z) * a * c + (y + z) * b * c) ≤ (a + b + c) ^ 2 := by
  have ha' := tendsto_nat_ceil_mul_div_atTop ha.le
  have hb' := tendsto_nat_ceil_mul_div_atTop hb.le
  have hc' := tendsto_nat_ceil_mul_div_atTop hc.le
  have h₁ := (ha'.const_mul (x + y)).mul hb'
  have h₂ := (ha'.const_mul (x + z)).mul hc'
  have h₃ := (hb'.const_mul (y + z)).mul hc'
  apply le_of_tendsto_of_tendsto (((h₁.add h₂).add h₃).const_mul 4) (((ha'.add hb').add hc').pow 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hd := h ⌈a * t⌉₊ ⌈b * t⌉₊ ⌈c * t⌉₊ (by positivity) (by positivity) (by positivity)
  have hl := ((support F).bound (by positivity) (by positivity) (by positivity) hp).trans hd
  unfold load at hl
  generalize ⌈a * t⌉₊ = A, ⌈b * t⌉₊ = B, ⌈c * t⌉₊ = C at hl ⊢
  field_simp
  linarith only [hl]

theorem diagonal_of_discrete (h : DiscreteBound F) : DiagonalBound (Prices F) := by
  intro x y z hp
  obtain ⟨hx, hy, hz⟩ := hp.nonneg
  by_cases hb : x = 0 ∨ y = 0 ∨ z = 0
  · obtain ⟨f, hf, hxy, hxz, hyz⟩ := hp
    rcases hb with rfl | rfl | rfl
    · simpa [dStar, hyz] using (dist_bounds hf 1 2).2
    · simpa [dStar, hxz] using (dist_bounds hf 0 2).2
    · simpa [dStar, hxy] using (dist_bounds hf 0 1).2
  push Not at hb
  have hx' := hx.lt_of_ne' hb.1
  have hy' := hy.lt_of_ne' hb.2.1
  have hz' := hz.lt_of_ne' hb.2.2
  have hd := real_weights h hp (by positivity : 0 < x * (y + z))
    (by positivity : 0 < y * (x + z)) (by positivity : 0 < z * (x + y))
  let p := x * y + y * z + z * x
  have hpos : 0 < p := by unfold p; positivity
  have he : (x + y) * (x + z) * (y + z) ≤ p := by
    apply le_of_mul_le_mul_right _ hpos
    unfold p
    linarith only [hd]
  unfold dStar
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  unfold p at he
  linarith only [he]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

private theorem symmetric_maximizer {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : load 1 1 1 x y z = 9 / 4) (hD : dStar x y z ≤ 1) :
    x = 3 / 8 ∧ y = 3 / 8 ∧ z = 3 / 8 := by
  have hsum : x + y + z = 9 / 8 := by unfold load at h; linarith
  have hH : 1 / 8 ≤ x * y * z / (x * y + y * z + z * x) := by
    unfold dStar at hD
    linarith
  have hx' : 0 < x := hx.lt_of_ne (by rintro rfl; norm_num at hH)
  have hy' : 0 < y := hy.lt_of_ne (by rintro rfl; norm_num at hH)
  have hz' : 0 < z := hz.lt_of_ne (by rintro rfl; norm_num at hH)
  rw [le_div_iff₀ (by positivity)] at hH
  have he : z * (x - y) ^ 2 + y * (x - z) ^ 2 + x * (y - z) ^ 2 ≤ 0 := by
    calc
      _ = (x + y + z) * (x * y + y * z + z * x) - 9 * x * y * z := by ring
      _ ≤ 0 := by rw [hsum]; linarith
  have h₁ : 0 ≤ z * (x - y) ^ 2 := by positivity
  have h₂ : 0 ≤ y * (x - z) ^ 2 := by positivity
  have h₃ : 0 ≤ x * (y - z) ^ 2 := by positivity
  have hxy : x = y :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm (by linarith) h₁)).resolve_left hz'.ne'))
  have hxz : x = z :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm (by linarith) h₂)).resolve_left hy'.ne'))
  exact ⟨by linarith, by linarith, by linarith⟩

theorem diagonal (F : Type) [Field F] : DiagonalBound (Prices F) :=
  diagonal_of_discrete (discrete_bound F)

theorem square_iff_contact (F : Type) [Field F] :
    MatrixExponent.omega F = 9 / 4 ↔ Prices F (3 / 8) (3 / 8) (3 / 8) := by
  have hD := diagonal F
  have h := support F
  rw [← square]
  constructor
  · intro hω
    obtain ⟨x, y, z, hp, he⟩ := h.attains zero_le_one zero_le_one zero_le_one
    obtain ⟨hx, hy, hz⟩ := hp.nonneg
    obtain ⟨rfl, rfl, rfl⟩ := symmetric_maximizer hx hy hz (he.trans hω) (hD _ _ _ hp)
    exact hp
  · intro hp
    have hl := h.bound zero_le_one zero_le_one zero_le_one hp
    have hu := upper_of_diagonal h hD zero_lt_one zero_lt_one zero_lt_one
    norm_num [U, benchmark] at hu
    norm_num [load] at hl
    exact le_antisymm hu hl

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Minimum Set

structure Tripod (F : Type) [Field F] (D : Vec → ℝ) : Prop where
  pos : ∀ a, Positive a → 0 < D a
  prices : ∀ a, Positive a → Prices F (a 0 / D a) (a 1 / D a) (a 2 / D a)
  scale : ∀ a, Positive a → ∀ s : ℝ, 0 < s → D (s • a) = s * D a
  convex : ∀ a, Positive a → ∀ i, ConvexOn ℝ (Ioi 0) (fun t => D (Function.update a i t))
  transport : ∀ a, Positive a → ∀ i, MonotoneOn (fun t => D (Function.update a i t) + t) (Ioi 0)

def defect (D : Vec → ℝ) (v : Vec) : ℝ :=
  D v⁻¹ - ∑ i, (v i)⁻¹ + (∑ i, v i)⁻¹

variable {F : Type} [Field F] {D : Vec → ℝ} {v a : Vec}

private theorem inv_positive (hv : Positive v) : Positive v⁻¹ := fun i => inv_pos.mpr (hv i)

private theorem total_pos (hv : Positive v) : 0 < ∑ i, v i :=
  Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem defect_inv (D : Vec → ℝ) (ha : Positive a) :
    defect D a⁻¹ = D a - dStar (a 0) (a 1) (a 2) := by
  have hx := ha 0
  have hy := ha 1
  have hz := ha 2
  simp only [defect, dStar, Fin.sum_univ_three, Pi.inv_apply, inv_inv]
  field_simp
  ring

private theorem Tripod.lower (h : Tripod F D) (ha : Positive a) :
    dStar (a 0) (a 1) (a 2) ≤ D a := by
  have hD := h.pos _ ha
  have hx := ha 0
  have hy := ha 1
  have hz := ha 2
  have he : dStar (a 0 / D a) (a 1 / D a) (a 2 / D a) =
      dStar (a 0) (a 1) (a 2) / D a := by
    unfold dStar
    field_simp
  have hd := diagonal F _ _ _ (h.prices _ ha)
  rwa [he, div_le_one hD] at hd

private theorem Tripod.defect_scale (h : Tripod F D) (hv : Positive v) {s : ℝ} (hs : 0 < s) :
    defect D (s • v) = defect D v / s := by
  have he : (s • v)⁻¹ = s⁻¹ • v⁻¹ := by ext; simp [mul_comm]
  rw [defect, he, h.scale _ (inv_positive hv) _ (inv_pos.mpr hs), defect]
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem ray_defect (D : Vec → ℝ) (v : Vec) (i : Fin 3) :
    ray (defect D) v i = fun t =>
      D (Function.update v⁻¹ i (1 / (v i + t))) - 1 / (v i + t) + 1 / ((∑ j, v j) + t) -
        ∑ j ∈ Finset.univ.erase i, (v j)⁻¹ := by
  funext t
  have he : (move v i t)⁻¹ = Function.update v⁻¹ i (1 / (v i + t)) := by
    ext j
    by_cases h : j = i <;> simp [move, h]
  have hs (f : ℝ → ℝ) : ∑ j, f (move v i t j) = f (v i + t) + ∑ j ∈ Finset.univ.erase i, f (v j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [move, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have ht : (∑ j, move v i t j) = (∑ j, v j) + t := by
    have := hs (fun x => x)
    rw [← Finset.add_sum_erase _ v (Finset.mem_univ i)]
    linarith
  rw [ray, defect, he, ht, hs (fun x => x⁻¹)]
  ring

theorem Tripod.regular (h : Tripod F D) : Regular (defect D) := by
  refine ⟨?_, fun v hv s hs => h.defect_scale hv hs, ?_, ?_⟩
  · intro v hv
    have hi := inv_positive hv
    have he := defect_inv D hi
    rw [inv_inv] at he
    rw [he]
    exact sub_nonneg.mpr (h.lower hi)
  · intro v hv i
    rw [ray_defect]
    have hf := (h.convex _ (inv_positive hv) i).continuousOn isOpen_Ioi
    have hinv {a : ℝ} (ha : 0 < a) : ContinuousOn (fun t : ℝ => 1 / (a + t)) (Ici 0) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun _ ht => (add_pos_of_pos_of_nonneg ha ht).ne')
    exact (((hf.comp (hinv (hv i)) (fun t ht => one_div_pos.mpr
      (add_pos_of_pos_of_nonneg (hv i) ht))).sub (hinv (hv i))).add
        (hinv (total_pos hv))).sub continuousOn_const
  · intro v hv
    let C := ∑ i, 2 / (v i) ^ 3
    have hn (i) : 0 ≤ 2 / (v i) ^ 3 := div_nonneg (by norm_num) (pow_nonneg (hv i).le _)
    refine ⟨C, Finset.sum_nonneg fun i _ => hn i, ?_⟩
    intro w hw i
    have hw' : Positive w := fun j => (hv j).trans_le (hw.1 j)
    have hC : 2 / (w i) ^ 3 ≤ C := calc
      _ ≤ 2 / (v i) ^ 3 := by have := hv i; gcongr; exact hw.1 i
      _ ≤ _ := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [ray_defect]
    exact reciprocal_semiconvex (h.convex _ (inv_positive hw') i)
      (h.transport _ (inv_positive hw') i) (hw' i) (total_pos hw') hC

theorem Tripod.boundary (h : Tripod F D) (hc : Comparison (defect D))
    (ha : Positive a) (he : D a = dStar (a 0) (a 1) (a 2)) (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Prices F (x / dStar x y z) (y / dStar x y z) (z / dStar x y z) := by
  let b : Vec := ![x, y, z]
  have hb : Positive b := by intro i; fin_cases i <;> assumption
  have hh := vanishes h.regular hc (inv_positive ha) (by rw [defect_inv D ha, he, sub_self])
    (inv_positive hb)
  rw [defect_inv D hb, sub_eq_zero] at hh
  have hp := h.prices _ hb
  rw [hh] at hp
  exact hp

theorem propagation_of_tripod
    (h : ∀ x y z, 0 < x → 0 < y → 0 < z → Prices F x y z → dStar x y z = 1 →
      ∃ D, Tripod F D ∧ D ![x, y, z] = 1 ∧ Comparison (defect D)) :
    Propagation (Prices F) := by
  rintro ⟨x, y, z, hx, hy, hz, hp, he⟩
  obtain ⟨D, hD, h₁, h₂⟩ := h x y z hx hy hz hp he
  have ha : Positive ![x, y, z] := by intro i; fin_cases i <;> assumption
  exact hD.boundary h₂ ha (h₁.trans he.symm)

theorem propagation_of_potential
    (h : ∀ x y z, 0 < x → 0 < y → 0 < z → Prices F x y z → dStar x y z = 1 →
      ∃ D, Tripod F D ∧ D ![x, y, z] = 1 ∧ HasPotential (defect D)) :
    Propagation (Prices F) := by
  apply propagation_of_tripod
  intro x y z hx hy hz hp he
  obtain ⟨D, hD, h₁, h₂⟩ := h x y z hx hy hz hp he
  exact ⟨D, hD, h₁, comparison_of_potential hD.regular h₂⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

def Escapes (F : Type) [Field F] : Prop :=
  ∀ ε M : ℝ, 0 < ε → 0 ≤ M → ∃ x y z D : ℝ,
    M < x ∧ 0 < y ∧ 0 < z ∧ 0 < D ∧ y + z = 2 ∧
    |y - 1| < ε ∧ |z - 1| < ε ∧ 0 ≤ D - dStar x y z ∧ D - dStar x y z < ε ∧
    Prices F (x / D) (y / D) (z / D)

variable {F : Type} [Field F] {x y z d : ℝ}

private theorem exceed (hd : dual F 1 1 ≤ 1 / 2) (h : 0 < d) (h' : d ≤ 1 / 2) :
    2 < exponent F 1 1 (1 / 2 + d) := by
  have hl := (bounds F zero_le_one zero_le_one (by linarith : 0 ≤ 1 / 2 + d)).1
  by_contra! hu
  have he : exponent F 1 1 (1 / 2 + d) = 1 + 1 := by
    rw [max_le_iff] at hl
    linarith [hl.1]
  have hh : 1 / 2 + d ≤ dual F 1 1 :=
    le_csSup ⟨_, fun _ hx => hx.1.2⟩ ⟨⟨by linarith, by simp; linarith⟩, he⟩
  linarith

private theorem positive_arms (hp : Prices F x y z) (h : d ≤ 1 / 2)
    (hl : 2 < load 1 1 (1 / 2 + d) x y z) : 0 < x ∧ 0 < y ∧ 0 < z := by
  obtain ⟨hx, hy, hz⟩ := hp.nonneg
  have hs : 1 < x + y + z := by
    unfold load at hl
    linarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - d) (add_nonneg hy hz)]
  have hh := diagonal F _ _ _ hp
  refine ⟨hx.lt_of_ne ?_, hy.lt_of_ne ?_, hz.lt_of_ne ?_⟩ <;>
    rintro rfl <;> simp [dStar] at hh <;> linarith

private theorem losses (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : y + z = 2) :
    let g := y * z / 2
    g ^ 2 / (x + g) + (y - 1) ^ 2 / 2 = dStar x y z - x - 3 / 2 := by
  dsimp only
  unfold dStar
  field_simp
  rw [show z = 2 - y by linarith]
  ring

private theorem near_contact (hd : dual F 1 1 ≤ 1 / 2) (h : 0 < d) (h' : d ≤ 1 / 2) :
    ∃ x y z D : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < D ∧ y + z = 2 ∧
      Prices F (x / D) (y / D) (z / D) ∧ 0 ≤ D - dStar x y z ∧
      D - dStar x y z + ((y * z / 2) ^ 2 / (x + y * z / 2) + (y - 1) ^ 2 / 2) < d := by
  obtain ⟨a, b, c, hp, he⟩ := (support F).attains zero_le_one zero_le_one
    (by linarith : 0 ≤ 1 / 2 + d)
  have hl := (exceed hd h h').trans_eq he.symm
  obtain ⟨ha, hb, hc⟩ := positive_arms hp h' hl
  let D := 2 / (b + c)
  have hD : 0 < D := by unfold D; positivity
  let x := a * D
  let y := b * D
  let z := c * D
  have hx : 0 < x := mul_pos ha hD
  have hy : 0 < y := mul_pos hb hD
  have hz : 0 < z := mul_pos hc hD
  have hsum : y + z = 2 := by unfold y z D; field_simp
  have hs : dStar x y z = dStar a b c * D := by
    unfold x y z dStar
    field_simp
  have h' := mul_le_mul_of_nonneg_right (diagonal F _ _ _ hp) hD.le
  refine ⟨x, y, z, D, hx, hy, hz, hD, hsum, ?_, by rw [hs]; linarith, ?_⟩
  · simpa only [x, y, z, mul_div_cancel_right₀ _ hD.ne'] using hp
  rw [losses hx hy hz hsum]
  have he' : load 1 1 (1 / 2 + d) a b c * D = 2 * x + (3 / 2 + d) * (y + z) := by
    unfold load x y z
    ring
  have hh := mul_lt_mul_of_pos_right hl hD
  rw [he', hsum] at hh
  linarith

theorem escapes_of_dual (hd : dual F 1 1 ≤ 1 / 2) : Escapes F := by
  intro ε M hε hM
  let d := min (min ε (ε ^ 2 / 2)) (min (1 / 16) (1 / (16 * (M + 1))))
  have hd' : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ ε ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₄ : d ≤ 1 / (16 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, y, z, D, hx, hy, hz, hD, hs, hp, hl, hu⟩ := near_contact hd hd' (by linarith)
  let g := y * z / 2
  have hg : 0 < g := by unfold g; positivity
  change D - dStar x y z + (g ^ 2 / (x + g) + (y - 1) ^ 2 / 2) < d at hu
  have h₁ : 0 ≤ g ^ 2 / (x + g) := by positivity
  have h₂ : 0 ≤ (y - 1) ^ 2 / 2 := by positivity
  have hsmall : (y - 1) ^ 2 < ε ^ 2 := by linarith
  have hy' : |y - 1| < ε := by
    rw [abs_lt]
    constructor <;> nlinarith only [hsmall, hε]
  have hz' : |z - 1| < ε := by rwa [show z - 1 = -(y - 1) by linarith, abs_neg]
  refine ⟨x, y, z, D, ?_, hy, hz, hD, hs, hy', hz', hl, by linarith, hp⟩
  have he : g = (1 - (y - 1) ^ 2) / 2 := by unfold g; rw [show z = 2 - y by linarith]; ring
  have hgle : g ≤ 1 := by linarith
  have hgge : 1 / 4 ≤ g := by linarith
  have h₃ : g ^ 2 < d * (x + g) := (div_lt_iff₀ (by positivity)).mp (by linarith)
  have h₄ := (le_div_iff₀ (by positivity : 0 < 16 * (M + 1))).mp hd₄
  by_contra! hh
  nlinarith only [h₃, h₄, hgge, mul_le_mul_of_nonneg_left (add_le_add hh hgle) hd'.le]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Minimum Set Filter
open scoped Topology

structure StarTripod (F : Type) [Field F] (D : Vec → ℝ) : Prop extends Tripod F D where
  star : ∀ a, Positive a → D a ≤ ∑ i, a i

variable {F : Type} [Field F] {D : Vec → ℝ} {v : Vec}

private theorem growth_linear {f : ℝ → ℝ} (h : ConvexOn ℝ (Ioi 0) f)
    {L : ℝ} (hL : ∀ x, 0 < x → f x ≤ x + L) : AntitoneOn (fun x => f x - x) (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  by_contra! hbad
  let c := (f b - f a) / (b - a)
  have hc : 1 < c := (lt_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  obtain ⟨t, ht⟩ := exists_gt (max b ((c * b + L - f b) / (c - 1)))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have ht : 0 < t := hb.trans ht₁
  have ht' := h.slope_mono_adjacent ha ht hab ht₁
  change c ≤ (f t - f b) / (t - b) at ht'
  rw [le_div_iff₀ (sub_pos.mpr ht₁)] at ht'
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at ht₂
  linarith only [ht', ht₂, hL t ht]

theorem StarTripod.anti (h : StarTripod F D) (hv : Positive v) (i : Fin 3) :
    AntitoneOn (fun t => D (Function.update v i t) - t) (Ioi 0) := by
  apply growth_linear (h.convex _ hv i) (L := ∑ j ∈ Finset.univ \ {i}, v j)
  intro x hx
  have hp : Positive (Function.update v i x) := by
    intro j
    by_cases he : j = i
    · simpa [he] using hx
    · simpa [he] using hv j
  have ht := h.star _ hp
  rwa [Finset.sum_update_of_mem (Finset.mem_univ i)] at ht

theorem StarTripod.cap (h : StarTripod F D) (hv : Positive v) :
    defect D v ≤ (∑ i, v i)⁻¹ := by
  have he := h.star v⁻¹ (fun i => inv_pos.mpr (hv i))
  unfold defect
  simp only [Pi.inv_apply] at he
  linarith

namespace Face

theorem positive {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : Positive ![x, y, z] := by
  intro i; fin_cases i <;> assumption

private theorem update_inv (x y z : ℝ) :
    (![x, y, z] : Vec)⁻¹ = Function.update ![1, y⁻¹, z⁻¹] 0 x⁻¹ := by
  ext i; fin_cases i <;> simp

variable (h : StarTripod F D) {x y z : ℝ}
include h

theorem monotone (hy : 0 < y) (hz : 0 < z) :
    MonotoneOn (fun x => defect D ![x, y, z] - (x + y + z)⁻¹) (Ioi 0) := by
  intro a ha b hb hab
  have he := h.anti (positive zero_lt_one (inv_pos.mpr hy) (inv_pos.mpr hz)) 0
    (show 0 < b⁻¹ from inv_pos.mpr hb) (show 0 < a⁻¹ from inv_pos.mpr ha) (inv_anti₀ ha hab)
  change D (Function.update ![1, y⁻¹, z⁻¹] 0 a⁻¹) - a⁻¹ ≤ D (Function.update ![1, y⁻¹, z⁻¹] 0 b⁻¹) - b⁻¹ at he
  simp only [defect, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, update_inv]
  linarith

def limit (D : Vec → ℝ) (y z : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun x => defect D ![x, y, z]

theorem tends (hy : 0 < y) (hz : 0 < z) :
    Tendsto (fun x => defect D ![x, y, z]) (𝓝[>] 0) (𝓝 (limit D y z)) := by
  let f x := defect D ![x, y, z] - (x + y + z)⁻¹
  have hb : BddBelow (f '' Ioi 0) := by
    refine ⟨-(y + z)⁻¹, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hd := h.toTripod.regular.nonneg _ (positive hx hy hz)
    have hi : (x + y + z)⁻¹ ≤ (y + z)⁻¹ := inv_anti₀ (by positivity) (by linarith [show 0 < x from hx])
    unfold f; linarith
  have ht := (monotone h hy hz).tendsto_nhdsGT hb
  have hi : ContinuousAt (fun x : ℝ => (x + y + z)⁻¹) 0 := by fun_prop (disch := positivity)
  apply tendsto_nhds_limUnder
  refine ⟨sInf (f '' Ioi 0) + (0 + y + z)⁻¹, ?_⟩
  simpa only [sub_add_cancel] using ht.add hi.continuousWithinAt

end Face
end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Minimum Set

variable {F : Type} [Field F] {D : Vec → ℝ} {v : Vec}

private theorem inv_step {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : s ≤ t) :
    0 ≤ 1 / (a + s) - 1 / (a + t) ∧ 1 / (a + s) - 1 / (a + t) ≤ (t - s) / a ^ 2 := by
  have h₁ : 0 < a + s := by linarith
  have h₂ : 0 < a + t := by linarith
  rw [show 1 / (a + s) - 1 / (a + t) = (t - s) / ((a + s) * (a + t)) by field_simp; ring]
  have h : a ^ 2 ≤ (a + s) * (a + t) := by rw [pow_two]; gcongr <;> linarith
  exact ⟨div_nonneg (sub_nonneg.mpr ht) (by positivity),
    div_le_div_of_nonneg_left (sub_nonneg.mpr ht) (by positivity) h⟩

theorem StarTripod.step (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ray (defect D) v i s - ray (defect D) v i t ≤ (t - s) / (∑ j, v j) ^ 2 ∧
    ray (defect D) v i t - ray (defect D) v i s ≤ 2 * ((t - s) / (v i) ^ 2) := by
  have h₁ : 0 < v i := hv i
  have h₂ : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hi : Positive v⁻¹ := fun j => inv_pos.mpr (hv j)
  have ht' := hs.trans ht
  have hs₀ : 1 / (v i + s) ∈ Ioi (0 : ℝ) := by apply mem_Ioi.mpr; positivity
  have ht₀ : 1 / (v i + t) ∈ Ioi (0 : ℝ) := by apply mem_Ioi.mpr; positivity
  obtain ⟨hi₁, hi₂⟩ := inv_step h₁ hs ht
  obtain ⟨hv₁, hv₂⟩ := inv_step h₂ hs ht
  have hinc := h.transport _ hi i ht₀ hs₀ (sub_nonneg.mp hi₁)
  have hdec := h.anti hi i ht₀ hs₀ (sub_nonneg.mp hi₁)
  rw [ray_defect]
  dsimp only at hinc hdec ⊢
  constructor <;> linarith

theorem StarTripod.ray_bound (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |ray (defect D) v i t - ray (defect D) v i s| ≤ (2 / (v i) ^ 2) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this ht hs (le_of_not_ge hst)
  have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ i)
  obtain ⟨h₁, h₂⟩ := h.step hv i hs hst
  have hp := hv i
  have he : (t - s) / (∑ j, v j) ^ 2 ≤ (t - s) / (v i) ^ 2 := by gcongr
  have he' : 0 ≤ (t - s) / (v i) ^ 2 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_le_iff]
  simp only [div_eq_mul_inv] at he he' h₁ h₂ ⊢
  constructor <;> linarith

theorem StarTripod.tail (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) : ray (defect D) v i t ≤ 1 / t := by
  have hp := hv.move i ht.le
  refine (h.cap hp).trans ?_
  rw [one_div]
  apply inv_anti₀ ht
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i))
  simp [move, (hv i).le]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Face
open Minimum Set Filter
open scoped Topology

def atDepth (t : ℝ) (v : Vec) : Vec := ![t, v 0, v 1 + v 2]

def lifted (D : Vec → ℝ) (v : Vec) : ℝ := limit D (v 0) (v 1 + v 2)

def tangent (i : Fin 3) : Fin 3 := if i = 0 then 1 else 2

variable {v w : Vec} {t : ℝ}

theorem depth_positive (hv : Positive v) (ht : 0 < t) : Positive (atDepth t v) :=
  positive ht (hv 0) (add_pos (hv 1) (hv 2))

theorem tangent_le (hv : Positive v) (t : ℝ) (i : Fin 3) : v i ≤ atDepth t v (tangent i) := by
  fin_cases i <;> simp [tangent, atDepth, (hv 1).le, (hv 2).le]

theorem along (r : ℝ) (v : Vec) (i : Fin 3) (t : ℝ) :
    move (atDepth r v) (tangent i) t = atDepth r (move v i t) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [atDepth, move, tangent, add_comm, add_left_comm, add_assoc]

variable {F : Type} [Field F] {D : Vec → ℝ} (h : StarTripod F D)
include h

theorem lifted_limit (hv : Positive v) :
    Tendsto (fun r => defect D (atDepth r v)) (𝓝[>] 0) (𝓝 (lifted D v)) :=
  tends h (hv 0) (add_pos (hv 1) (hv 2))

theorem ray_limit (hv : Positive v) (i : Fin 3) (ht : 0 ≤ t) :
    Tendsto (fun r => ray (defect D) (atDepth r v) (tangent i) t) (𝓝[>] 0)
      (𝓝 (ray (lifted D) v i t)) := by
  simpa only [ray, along] using lifted_limit h (hv.move i ht)

private theorem lifted_scale (hv : Positive v) {s : ℝ} (hs : 0 < s) :
    lifted D (s • v) = lifted D v / s := by
  have hv' : Positive (s • v) := fun i => mul_pos hs (hv i)
  have he (r : ℝ) : atDepth (s * r) (s • v) = s • atDepth r v := by
    ext i; fin_cases i <;> simp [atDepth, mul_add]
  have ht : Tendsto (fun r : ℝ => s * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul s
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hs hr
  refine tendsto_nhds_unique ((lifted_limit h hv').comp ht) ?_
  refine ((lifted_limit h hv).div_const s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, he, h.toTripod.regular.homogeneous _ (depth_positive hv hr) _ hs]

theorem ray_bound (hv : Positive v) (i : Fin 3) {r s t : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |ray (defect D) (atDepth r v) (tangent i) t - ray (defect D) (atDepth r v) (tangent i) s| ≤
      2 / (v i) ^ 2 * |t - s| := by
  apply (h.ray_bound (depth_positive hv hr) (tangent i) hs ht).trans
  have hp := hv i
  gcongr
  exact tangent_le hv r i

private theorem ray_continuous (hv : Positive v) (i : Fin 3) :
    ContinuousOn (ray (lifted D) v i) (Ici 0) := by
  let C : NNReal := ⟨2 / (v i) ^ 2, by positivity⟩
  apply LipschitzOnWith.continuousOn (K := C)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  simp only [Real.dist_eq]
  apply le_of_tendsto ((ray_limit h hv i ht).sub (ray_limit h hv i hs)).abs
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ray_bound h hv i hr hs ht

private theorem ray_convex (hv : Positive v) (i : Fin 3) {C : ℝ} (hC : 2 / (v i) ^ 3 ≤ C) :
    Semiconvex (ray (lifted D) v i) C := by
  have hc (r : ℝ) (hr : 0 < r) : Semiconvex (ray (defect D) (atDepth r v) (tangent i)) C := by
    have hp := depth_positive hv hr
    have hi : Positive (atDepth r v)⁻¹ := fun j => inv_pos.mpr (hp j)
    have hsum : 0 < ∑ j, atDepth r v j := Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty
    rw [ray_defect]
    apply reciprocal_semiconvex (h.convex _ hi (tangent i))
      (h.transport _ hi (tangent i)) (hp _) hsum
    apply le_trans _ hC
    have he := hv i
    gcongr
    exact tangent_le hv r i
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hf (t) (ht : 0 ≤ t) := (ray_limit h hv i ht).add_const (C * t ^ 2)
  apply le_of_tendsto_of_tendsto (hf _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
    (((hf x hx).const_mul a).add ((hf y hy).const_mul b))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hc r hr).2 hx hy ha hb hab

theorem regular : Regular (lifted D) := by
  refine ⟨?_, fun _ hv _ hs => lifted_scale h hv hs, fun _ hv => ray_continuous h hv, ?_⟩
  · intro v hv
    apply ge_of_tendsto (lifted_limit h hv)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.toTripod.regular.nonneg _ (depth_positive hv hr)
  · intro v hv
    let C := ∑ i, 2 / (v i) ^ 3
    have hp i : 0 ≤ 2 / (v i) ^ 3 := div_nonneg (by norm_num) (pow_nonneg (hv i).le _)
    refine ⟨C, Finset.sum_nonneg (fun i _ => hp i), ?_⟩
    intro w hw i
    apply ray_convex h (fun j => (hv j).trans_le (hw.1 j)) i
    apply le_trans _ (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))
    have h' := hv i
    gcongr
    exact hw.1 i

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Face
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Face
open Minimum Set Filter
open scoped Topology

def Uniform (D : Vec → ℝ) : Prop :=
  ∀ v, Positive v → ∃ E : ℝ, 0 ≤ E ∧ ∀ w, Positive w → w ≤ (2 : ℝ) • v →
    v 1 ≤ w 1 → v 2 ≤ w 2 → ∀ i j, ∀ ζ : ℝ, 0 < ζ →
    ∀ᶠ T : ℝ in atTop, J D w i T - J D w j T ≤ E * D w + ζ

variable {F : Type} [Field F] {D : Vec → ℝ}

theorem Uniform.interior (h : Uniform D) : Comparison D := by
  intro v hv
  obtain ⟨E, hE, hc⟩ := h v hv
  exact ⟨E, hE, fun w hw => hc w (fun i => (hv i).trans_le (hw.1 i)) hw.2 (hw.1 1) (hw.1 2)⟩

theorem comparison (h : StarTripod F D) (hc : Uniform (defect D)) :
    Comparison (lifted D) := by
  intro v hv
  obtain ⟨E, hE, he⟩ := hc (atDepth 1 v) (depth_positive hv zero_lt_one)
  refine ⟨E, hE, ?_⟩
  intro w hw i j ζ hζ
  have hw' : Positive w := fun i => (hv i).trans_le (hw.1 i)
  let f (i : Fin 3) (r : ℝ) := ray (defect D) (atDepth r w) (tangent i)
  have hp r (hr : r ∈ Ioc (0 : ℝ) 1) := depth_positive hw' hr.1
  let C := 2 / (w i) ^ 2 + 2 / (w j) ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hnear (r) (hr : r ∈ Ioc (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) :
      -(C * t) ≤ f i r t - f j r t := by
    have h₁ := ray_bound h hw' i hr.1 le_rfl ht.le
    have h₂ := ray_bound h hw' j hr.1 le_rfl ht.le
    simp only [sub_zero, abs_of_pos ht, ray_zero, abs_le] at h₁ h₂
    unfold C f
    linarith only [h₁.1, h₂.2]
  have hr := h.toTripod.regular
  have hcon i r (hp : Positive (atDepth r w)) := hr.continuous _ hp (tangent i)
  have hnon i r (hp : Positive (atDepth r w)) t (ht : 0 ≤ t) : 0 ≤ f i r t :=
    hr.nonneg _ (hp.move _ ht)
  apply compare_limit (f := f i) (g := f j) hC
    (fun r h' => ⟨hcon _ _ (hp r h'), hcon _ _ (hp r h')⟩)
    (fun r h' t ht => ⟨hnon _ _ (hp r h') t ht, hnon _ _ (hp r h') t ht⟩)
    (fun r h' t ht => ⟨h.tail (hp r h') _ ht, h.tail (hp r h') _ ht⟩) hnear
    (fun t ht => ⟨ray_limit h hw' i ht.le, ray_limit h hw' j ht.le⟩)
    ((lifted_limit h hw').const_mul E) ?_ hζ
  intro r h'
  have hu : atDepth r w ≤ (2 : ℝ) • atDepth 1 v := by
    have he (k : Fin 3) : w k ≤ 2 * v k := hw.2 k
    intro k
    fin_cases k <;> simp [atDepth] <;> linarith [h'.2, he 0, he 1, he 2]
  exact he _ (hp r h') hu (hw.1 0) (add_le_add (hw.1 1) (hw.1 2)) (tangent i) (tangent j)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Face
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Minimum Face Set Filter
open scoped Topology

variable {F : Type} [Field F] {D : Vec → ℝ}

private theorem StarTripod.face_zero (h : StarTripod F D)
    (hc : Uniform (defect D)) (hz : limit D 1 1 = 0) :
    ∃ v, Positive v ∧ defect D v = 0 := by
  have hl (y : ℝ) (hy : 0 < y) : Tendsto (fun r => defect D ![r, y, 1]) (𝓝[>] 0) (𝓝 0) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have he := vanishes (regular h) (comparison h hc) (positive zero_lt_one hhalf hhalf)
      (by norm_num [lifted, Matrix.cons_val_two, hz]) (positive hy hhalf hhalf)
    norm_num [lifted, Matrix.cons_val_two] at he
    have hh := tends h hy zero_lt_one
    rwa [he] at hh
  have h₀ (r t : ℝ) : ray (defect D) ![r, 1, 1] 0 t = defect D ![r + t, 1, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  have h₁ (r t : ℝ) : ray (defect D) ![r, 1, 1] 1 t = defect D ![r, 1 + t, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  obtain ⟨E, _, he⟩ := hc _ (positive zero_lt_one zero_lt_one zero_lt_one)
  apply Minimum.face_zero h.toTripod.regular (E := E) (by norm_num : (0 : ℝ) ≤ 2) hl
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 0 le_rfl ht).1
    rw [ray_zero, h₀, Fin.sum_univ_three] at hh
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero] at hh
    have hd : t / (r + 1 + 1) ^ 2 ≤ t := div_le_self ht (by nlinarith [hr.1])
    linarith
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 1 le_rfl ht).2
    rw [ray_zero, h₁] at hh
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, one_pow, div_one] at hh
    linarith
  · intro r hr t ht
    rw [← h₁]
    exact h.tail (positive hr.1 zero_lt_one zero_lt_one) 1 ht
  · intro r hr
    refine he _ (positive hr.1 zero_lt_one zero_lt_one) ?_ le_rfl le_rfl 0 1
    intro i
    fin_cases i <;> simp; linarith [hr.2]

def Localized (D : Vec → ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → D ![x, 1, 1] ≤ x + 3 / 2 + 1 / (2 * x)

theorem StarTripod.localized_zero (h : StarTripod F D) (hl : Localized D) : limit D 1 1 = 0 := by
  have ht := tends h zero_lt_one zero_lt_one
  have hpos : 0 ≤ limit D 1 1 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.toTripod.regular.nonneg _ (positive hr zero_lt_one zero_lt_one)
  refine le_antisymm ?_ hpos
  apply le_of_tendsto_of_tendsto ht (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  obtain ⟨hr, hr'⟩ := hr
  have hu := hl r⁻¹ ((one_lt_inv₀ hr).mpr hr')
  have he : (![r, 1, 1] : Vec)⁻¹ = ![r⁻¹, 1, 1] := by ext i; fin_cases i <;> simp
  rw [defect, he]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, id_eq]
  have h₁ : (r + 1 + 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h₂ : 1 / (2 * r⁻¹) = r / 2 := by field_simp
  rw [h₂] at hu
  linarith

theorem StarTripod.boundary_of_limit (h : StarTripod F D) (hc : Uniform (defect D))
    (hz : limit D 1 1 = 0) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz' : 0 < z) :
    Prices F (x / dStar x y z) (y / dStar x y z) (z / dStar x y z) := by
  obtain ⟨v, hv, hz⟩ := h.face_zero hc hz
  have ha : Positive v⁻¹ := fun i => inv_pos.mpr (hv i)
  have he := defect_inv D ha
  rw [inv_inv, hz, eq_comm, sub_eq_zero] at he
  exact h.toTripod.boundary hc.interior ha he x y z hx hy hz'

theorem StarTripod.rigidity_of_limit (h : StarTripod F D) (hc : Uniform (defect D))
    (hz : limit D 1 1 = 0) : Rigidity F :=
  rigidity_of_contact (support F) (diagonal F) (fun _ => h.boundary_of_limit hc hz)

theorem StarTripod.square_of_limit (h : StarTripod F D) (hc : Uniform (defect D))
    (hz : limit D 1 1 = 0) : MatrixExponent.omega F = 9 / 4 := by
  have hp := h.boundary_of_limit hc hz 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  norm_num [dStar] at hp
  exact (square_iff_contact F).mpr hp

theorem StarTripod.square (h : StarTripod F D) (hc : Uniform (defect D)) (hl : Localized D) :
    MatrixExponent.omega F = 9 / 4 :=
  h.square_of_limit hc (h.localized_zero hl)

theorem dual_of_localization (h : Escapes F → ∃ D,
    StarTripod F D ∧ Uniform (defect D) ∧ Localized D)
    (hs : MatrixExponent.omega F < 9 / 4) : 1 / 2 < dual F 1 1 := by
  by_contra! he
  obtain ⟨D, hD, hc, hl⟩ := h (escapes_of_dual he)
  exact hs.ne (hD.square hc hl)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

def mass (v : Vec) := ∑ i, v i

def criticalWidth (v : Vec) (i : Fin 3) := 1 - v i / mass v

def opposite (v : Vec) (i : Fin 3) := mass v⁻¹ - (v i)⁻¹

def residual (D : Vec → ℝ) (v : Vec) (i : Fin 3) := D v⁻¹ - opposite v i

variable {v : Vec} {i j k : Fin 3}

theorem mass_pos (hv : Positive v) : 0 < mass v :=
  Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem mass_eq (v : Vec) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mass v = v i + v j + v k := by
  have he : {i, j, k} = (Finset.univ : Finset (Fin 3)) := by
    apply Finset.eq_univ_of_card
    simp [hij, hik, hjk]
  simp [mass, ← he, hij, hik, hjk, add_assoc]

theorem critical_pos (hv : Positive v) : Positive (criticalWidth v) := by
  intro i
  apply sub_pos.mpr
  apply (div_lt_one (mass_pos hv)).mpr
  rw [mass_eq v (i := i) (j := i + 1) (k := i + 2) (by omega) (by omega) (by omega)]
  linarith [hv (i + 1), hv (i + 2)]

theorem critical_le (hv : Positive v) (i : Fin 3) : criticalWidth v i ≤ 1 :=
  sub_le_self _ (div_nonneg (hv i).le (mass_pos hv).le)

theorem critical_sum (hv : Positive v) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    criticalWidth v i + criticalWidth v j + criticalWidth v k = 2 := by
  have hm := (mass_pos hv).ne'
  unfold criticalWidth
  field_simp
  rw [mass_eq v hij hik hjk]
  ring

theorem opposite_eq (v : Vec) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    opposite v i = (v j)⁻¹ + (v k)⁻¹ := by
  rw [opposite, mass_eq v⁻¹ hij hik hjk]
  simp only [Pi.inv_apply]
  ring

theorem opposite_pos (hv : Positive v) : Positive (opposite v) := by
  intro i
  rw [opposite_eq v (i := i) (j := i + 1) (k := i + 2) (by omega) (by omega) (by omega)]
  exact add_pos (inv_pos.mpr (hv _)) (inv_pos.mpr (hv _))

theorem critical_pair (D : Vec → ℝ) (hv : Positive v) (hij : i ≠ j) :
    D v⁻¹ = opposite v i * criticalWidth v j + opposite v j * criticalWidth v i + defect D v := by
  obtain ⟨k, hik, hjk⟩ := other hij
  have hi := hv i
  have hj := hv j
  have hk := hv k
  change _ = _ + (D v⁻¹ - mass v⁻¹ + (mass v)⁻¹)
  unfold opposite criticalWidth
  rw [mass_eq v hij hik hjk, mass_eq v⁻¹ hij hik hjk]
  simp only [Pi.inv_apply]
  field_simp
  ring

theorem residual_eq (D : Vec → ℝ) (hv : Positive v) (i : Fin 3) :
    residual D v i = (v i)⁻¹ * criticalWidth v i + defect D v := by
  unfold residual opposite criticalWidth
  change _ = _ + (D v⁻¹ - mass v⁻¹ + (mass v)⁻¹)
  have hi := hv i
  have hm := mass_pos hv
  field_simp
  ring

theorem residual_bounds {F : Type} [Field F] {D : Vec → ℝ} (h : StarTripod F D)
    (hv : Positive v) (i : Fin 3) : 0 < residual D v i ∧ residual D v i ≤ (v i)⁻¹ := by
  constructor
  · rw [residual_eq D hv i]
    exact add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr (hv i)) (critical_pos hv i))
      (h.toTripod.regular.nonneg _ hv)
  · have he := h.star v⁻¹ (fun i => inv_pos.mpr (hv i))
    unfold residual opposite mass
    linarith

theorem uniform_width (hv : Positive v) : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Positive w →
    w ≤ (2 : ℝ) • v → v 1 ≤ w 1 → v 2 ≤ w 2 → ∀ i, ε ≤ criticalWidth w i := by
  let m := min (v 1) (v 2)
  have hm : 0 < m := lt_min (hv 1) (hv 2)
  have hv' := mass_pos hv
  refine ⟨m / (2 * mass v), by positivity, ?_⟩
  intro w hw hbound h₁ h₂ i
  have hw' := mass_pos hw
  have ht : mass w ≤ 2 * mass v := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound i
  have hi : m ≤ mass w - w i := by
    rw [mass, Fin.sum_univ_three]
    have h₁' : m ≤ w 1 := (min_le_left _ _).trans h₁
    have h₂' : m ≤ w 2 := (min_le_right _ _).trans h₂
    fin_cases i <;> simp <;> linarith [hw 0, hw 1, hw 2]
  calc
    _ ≤ m / mass w := div_le_div_of_nonneg_left hm.le hw' ht
    _ ≤ (mass w - w i) / mass w := div_le_div_of_nonneg_right hi hw'.le
    _ = criticalWidth w i := by rw [sub_div, div_self hw'.ne']; rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

structure Twig where
  arm : Fin 3
  length : ℝ

namespace Twig
open Minimum Spectral

def radius (x : Twig) := max x.length 0

theorem radius_nonneg (x : Twig) : 0 ≤ x.radius := le_max_right _ _

def gap (x y : Twig) : ℝ :=
  if x.arm = y.arm then |x.radius - y.radius| else x.radius + y.radius

instance : PseudoMetricSpace Twig where
  dist := gap
  dist_self x := by simp [gap]
  dist_comm x y := by simp [gap, eq_comm, abs_sub_comm, add_comm]
  dist_triangle x y z := by
    have hx := x.radius_nonneg
    have hy := y.radius_nonneg
    have hz := z.radius_nonneg
    unfold gap
    grind [abs_sub_le, abs_sub_comm]

theorem dist_eq (x y : Twig) : Dist.dist x y =
    if x.arm = y.arm then |x.radius - y.radius| else x.radius + y.radius := rfl

def mark (a : Vec) (i : Fin 3) : Twig := ⟨i, a i⟩
def origin : Twig := ⟨0, 0⟩
def dilate (s : ℝ) (x : Twig) : Twig := ⟨x.arm, s * x.length⟩

theorem radius_dilate (s : ℝ) (hs : 0 ≤ s) (x : Twig) : (dilate s x).radius = s * x.radius := by
  simp [radius, dilate, mul_max_of_nonneg _ _ hs]

theorem dilate_dist (s : ℝ) (hs : 0 ≤ s) (x y : Twig) :
    Dist.dist (dilate s x) (dilate s y) = s * Dist.dist x y := by
  simp only [dist_eq, radius_dilate _ hs, mul_ite, ← mul_sub, abs_mul, abs_of_nonneg hs, ← mul_add]
  rfl

@[simp] theorem origin_dist (x : Twig) : Dist.dist origin x = x.radius := by
  rw [dist_eq]
  simp only [show origin.radius = 0 by simp [origin, radius], zero_sub, zero_add, abs_neg,
    abs_of_nonneg x.radius_nonneg, ite_self]

theorem radial_dist (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Twig) :
    Dist.dist (dilate s x) (dilate t x) = |s - t| * x.radius := by
  rw [dist_eq, ite_eq_left (by rfl), radius_dilate s hs, radius_dilate t ht, ← sub_mul,
    abs_mul, abs_of_nonneg x.radius_nonneg]

theorem mark_dist {x y : Vec} (hx : Positive x) (hy : Positive y) (i j : Fin 3) :
    Dist.dist (mark x i) (mark y j) = if i = j then |x i - y j| else x i + y j := by
  simp [dist_eq, mark, radius, (hx i).le, (hy j).le]

variable {F : Type} [Field F]

def label (A : MatrixExponent.Prices.Atlas F Twig) (x : Vec) := A.price (mark x) 2

def Homogeneous (A : MatrixExponent.Prices.Atlas F Twig) : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → Twig) (s : ℝ), 0 < s →
    ∀ T, A.price (dilate s ∘ v) T = s * A.price v T

end Twig
end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral Minimum
open scoped NNReal

variable {F : Type} [Field F]

theorem prices_of_ordinary {P : Tensor F (Fin 3) → ℝ} {D x y z : ℝ}
    (h : P ∈ Tensor.ordinary F (Fin 3) D) (hxy : P (Tensor.wire F 0 1 2) = x + y)
    (hxz : P (Tensor.wire F 0 2 2) = x + z) (hyz : P (Tensor.wire F 1 2 2) = y + z)
    (hn : 0 < y + z) : 0 < P 2 ∧ Prices F (x / P 2) (y / P 2) (z / P 2) := by
  obtain ⟨d, hd, f, hf, rfl⟩ := h
  have he : Tensor.values d f 2 = d := by
    rw [Tensor.values, map_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]
  have hp : 0 < d := hd.1.lt_of_ne (by intro h; simp [← h, Tensor.values] at hyz; linarith)
  have h₀ (A : Tensor F (Fin 3)) : 0 ≤ f A := by simpa using hf (Tensor.zero_le A)
  let v : Point F :=
    { toFun := fun A => ⟨f A, h₀ A⟩
      map_zero' := Subtype.ext f.map_zero
      map_one' := Subtype.ext f.map_one
      map_add' := fun A B => Subtype.ext (f.map_add A B)
      map_mul' := fun A B => Subtype.ext (f.map_mul A B) }
  have hdist (i j : Fin 3) (a b : ℝ) (h : Tensor.values d f (Tensor.wire F i j 2) = a + b) :
      dist v i j = a / d + b / d := by
    rw [← add_div, eq_div_iff hp.ne', mul_comm]
    exact h
  rw [he]
  exact ⟨hp, v, fun i j h => hf h, hdist _ _ _ _ hxy, hdist _ _ _ _ hxz, hdist _ _ _ _ hyz⟩

namespace Twig

variable (A : MatrixExponent.Prices.Atlas F Twig) {a : Vec}

private theorem positive_update (ha : Positive a) (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    Positive (Function.update a i r) := by
  intro j
  by_cases h : j = i <;> simp [h, hr, ha j]

private theorem update_dist (ha : Positive a) (i j : Fin 3) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Dist.dist (mark (Function.update a i x) j) (mark (Function.update a i y) j) =
      if j = i then |x - y| else 0 := by
  rw [mark_dist (positive_update ha i hx) (positive_update ha i hy)]
  by_cases h : j = i <;> simp [h]

theorem label_convex (ha : Positive a) (i : Fin 3) :
    ConvexOn ℝ (Set.Ioi 0) (fun t => label A (Function.update a i t)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv h
  have he : u = 1 - v := by linarith
  let z := u * x + v * y
  have hz : 0 < z := convex_Ioi (0 : ℝ) hx hy hu hv h
  let f t := mark (Function.update a i t)
  have hh (j : Fin 3) : Dist.dist (f x j) (f z j) = v * Dist.dist (f x j) (f y j) := by
    unfold f
    rw [update_dist ha _ _ hx hz, update_dist ha _ _ hx hy]
    rw [show x - z = v * (x - y) by unfold z; rw [he]; ring, abs_mul, abs_of_nonneg hv, mul_ite, mul_zero]
  have hk (j : Fin 3) : Dist.dist (f z j) (f y j) = (1 - v) * Dist.dist (f x j) (f y j) := by
    unfold f
    rw [update_dist ha _ _ hz hy, update_dist ha _ _ hx hy]
    rw [show z - y = u * (x - y) by unfold z; rw [he]; ring, abs_mul, abs_of_nonneg hu, ← he, mul_ite, mul_zero]
  change A.price (f z) 2 ≤ u * A.price (f x) 2 + v * A.price (f y) 2
  rw [he]
  exact A.chord hv (by linarith) hh hk _

theorem Homogeneous.star {A : MatrixExponent.Prices.Atlas F Twig} (h : Homogeneous A) :
    StarTripod F (label A) := by
  have hp (a : Vec) (ha : Positive a) :
      0 < label A a ∧ Prices F (a 0 / label A a) (a 1 / label A a) (a 2 / label A a) := by
    obtain ⟨D, hD⟩ := A.valid (mark a)
    apply prices_of_ordinary hD
    · simp [A.wire, mark_dist ha ha]
    · simp [A.wire, mark_dist ha ha]
    · simp [A.wire, mark_dist ha ha]
    · exact add_pos (ha 1) (ha 2)
  refine ⟨⟨fun a ha => (hp a ha).1, fun a ha => (hp a ha).2, fun a _ s hs => h (mark a) s hs _,
    fun _ ha i => label_convex A ha i, ?_⟩, ?_⟩
  · intro a ha i x hx y hy hxy
    have hm := A.label_move (mark (Function.update a i x)) (mark (Function.update a i y))
    simp only [update_dist ha i _ hx hy, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      abs_of_nonpos (sub_nonpos.mpr hxy)] at hm
    unfold label
    linarith only [(abs_le.mp hm).2]
  · intro a ha
    have hm := A.label_move (fun _ : Fin 3 => origin) (mark a)
    rw [A.collapsed _ (by simp) 2, zero_sub, abs_neg] at hm
    have he i : Dist.dist origin (mark a i) = a i := by simp [mark, radius, (ha i).le]
    simp only [he] at hm
    exact (le_abs_self _).trans hm

end Twig
end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Twig

open Spectral Filter
open scoped Topology

variable {F S : Type} [Field F] [Fintype S] [DecidableEq S] [Nonempty S]

theorem dilate_mul (t s : ℝ) (x : Twig) : dilate t (dilate s x) = dilate (t * s) x := by
  simp [dilate, mul_assoc]

variable (A : MatrixExponent.Prices.Atlas F Twig) (v : S → Twig) (T : Tensor F S)

private def slope (r : ℝ) := A.price (dilate r ∘ v) T / r

private theorem slope_mono : MonotoneOn (slope A v T) (Set.Ioi 0) := by
  intro a ha b hb h
  change 0 < a at ha
  change 0 < b at hb
  have h₁ (i : S) : Dist.dist origin (dilate a (v i)) = a / b * Dist.dist origin (dilate b (v i)) := by
    rw [origin_dist, origin_dist, radius_dilate _ ha.le, radius_dilate _ hb.le, ← mul_assoc,
      div_mul_cancel₀ _ hb.ne']
  have h₂ (i : S) : Dist.dist (dilate a (v i)) (dilate b (v i)) =
      (1 - a / b) * Dist.dist origin (dilate b (v i)) := by
    rw [origin_dist, radius_dilate _ hb.le, radial_dist _ _ ha.le hb.le, abs_of_nonpos (sub_nonpos.mpr h),
      ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hb.ne', neg_sub]
  have hc := A.chord (x := fun _ => origin) (y := dilate b ∘ v) (z := dilate a ∘ v)
    (div_nonneg ha.le hb.le) ((div_le_one hb).mpr h) h₁ h₂ T
  rw [A.collapsed (fun _ : S => origin) (by simp) T, mul_zero, zero_add] at hc
  rw [slope, slope, div_le_iff₀ ha]
  refine hc.trans_eq ?_
  ring

private theorem slope_rescale {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    slope A (dilate s ∘ v) T t = s * slope A v T (t * s) := by
  have eq : dilate t ∘ (dilate s ∘ v) = dilate (t * s) ∘ v := funext fun i => dilate_mul _ _ _
  rw [slope, slope, eq]
  field_simp

private def mag (n : ℕ) : ℝ := n + 1

private theorem mag_pos (n : ℕ) : 0 < mag n := by unfold mag; positivity

private theorem inv_mag_limit : Tendsto (fun n => (mag n)⁻¹) atTop (𝓝 0) := by
  simpa [mag] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem tangent : ∃ B : MatrixExponent.Prices.Atlas F Twig, Homogeneous B ∧
    ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → Twig) (T : Tensor F S),
      B.price v T ≤ A.price v T := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨B, hB⟩ := MatrixExponent.Prices.Atlas.scaled_limit l (fun _ => Twig) (fun _ => A)
    (fun n => dilate (mag n)⁻¹) mag (fun n => (mag_pos n).le) (fun x y => by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [dilate_dist _ (inv_nonneg.mpr (mag_pos n).le), ← mul_assoc, mul_inv_cancel₀ (mag_pos n).ne',
        one_mul])
  have lim {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → Twig) (T : Tensor F S) :
      Tendsto (fun n => slope A v T (mag n)⁻¹) (l : Filter ℕ) (𝓝 (B.price v T)) := by
    refine (hB v T).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [slope, div_inv_eq_mul, mul_comm]
    rfl
  have below {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → Twig) (T : Tensor F S)
      (r : ℝ) (hr : 0 < r) : B.price v T ≤ slope A v T r := by
    apply le_of_tendsto (lim v T)
    filter_upwards [(inv_mag_limit.mono_left hl).eventually_le_const hr] with n hn
    exact slope_mono A v T (inv_pos.mpr (mag_pos n)) hr hn
  have above {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → Twig) (T : Tensor F S)
      (a : ℝ) (ha : ∀ r, 0 < r → a ≤ slope A v T r) : a ≤ B.price v T :=
    ge_of_tendsto (lim v T) (Eventually.of_forall fun n => ha _ (inv_pos.mpr (mag_pos n)))
  refine ⟨B, ?_, ?_⟩
  · intro S _ _ _ v s hs T
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← div_le_iff₀ hs]
      refine above v T _ fun r hr => ?_
      rw [div_le_iff₀ hs, mul_comm]
      have h := below (dilate s ∘ v) T (r / s) (div_pos hr hs)
      rwa [slope_rescale _ _ _ (div_pos hr hs) hs, div_mul_cancel₀ _ hs.ne'] at h
    · refine above _ _ _ fun t ht => ?_
      rw [slope_rescale _ _ _ ht hs]
      exact mul_le_mul_of_nonneg_left (below _ _ _ (mul_pos ht hs)) hs.le
  · intro S _ _ _ v T
    have he : dilate 1 ∘ v = v := by funext i; simp [dilate]
    simpa [slope, he] using below v T 1 zero_lt_one

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Twig
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter Set
open scoped Topology

private theorem secants {f g : ℕ → ℝ} {m i j k : ℕ} (h : Row f g m)
    (hij : i ≤ j) (hjk : j ≤ k) :
    (f k - f j) * ((j : ℝ) - i) ≤ (f j - f i) * ((k : ℝ) - j) := by
  have hl := (TensorSpectrum.row_secant_bounds f h.dec i (j - i)).2
  have hu := (TensorSpectrum.row_secant_bounds f h.dec j (k - j)).1
  rw [Nat.add_sub_of_le hij, Nat.cast_sub hij] at hl
  rw [Nat.add_sub_of_le hjk, Nat.cast_sub hjk] at hu
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (j : ℝ) ≤ k)),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i : ℝ) ≤ j))]

theorem curve_limit {f g : ℝ → ℕ → ℝ} {F G : ℝ → ℝ} {a : ℝ} {m : ℝ → ℕ} {q : ℝ → ℝ}
    (ha : 0 < a) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a))
    (hq : ∀ n, 0 < n → 0 < q n) (hr : ∀ n, Row (f n) (g n) (m n))
    (hF : ∀ x, 0 < x → 0 < F x)
    (hf : ∀ x, 0 < x → ∀ k : ℝ → ℕ, Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x) →
      Tendsto (fun n => f n (k n) / q n) atTop (𝓝 (F x)))
    (hg : ∀ x, 0 < x → ∀ k : ℝ → ℕ, Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x) →
      Tendsto (fun n => g n (k n) / q n) atTop (𝓝 (G x))) : Curve F G a := by
  let L (x n : ℝ) := ⌊x * n⌋₊
  have hL {x} (hx : 0 < x) : Tendsto (fun n => (L x n : ℝ) / n) atTop (𝓝 x) :=
    tendsto_nat_floor_mul_div_atTop hx.le
  have hfl {x} (hx : 0 < x) := hf x hx _ (hL hx)
  refine ⟨hF, ?_, ?_⟩
  · apply concaveOn_of_slope_anti_adjacent (convex_Ioi 0)
    intro x y z hx hz hxy hyz
    have hy := lt_trans (show 0 < x from hx) hxy
    rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
    apply le_of_tendsto_of_tendsto (((hfl hz).sub (hfl hy)).mul ((hL hy).sub (hL hx)))
      (((hfl hy).sub (hfl hx)).mul ((hL hz).sub (hL hy)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have h₁ : L x n ≤ L y n := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy.le hn.le)
    have h₂ : L y n ≤ L z n := Nat.floor_mono (mul_le_mul_of_nonneg_right hyz.le hn.le)
    simp only [← sub_div, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (secants (hr n) h₁ h₂) (mul_nonneg (hq n hn).le hn.le)
  · intro x hx
    let k n := 3 * L x n + m n + 2
    have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (3 * x + a)) := by
      have h₂ : Tendsto (fun n : ℝ => 2 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc, add_zero]
        using (((hL hx).const_mul 3).add hm).add h₂
    apply le_of_tendsto_of_tendsto (((hfl hx).const_mul 2).add (hg x hx _ (hL hx)))
      (hf _ (by positivity) k hk)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right ((hr n).trip _) (hq n hn).le

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Set Filter
open scoped Topology

variable {f g : ℝ → ℝ} {a b d x : ℝ}

private theorem profile_derivative (c d x y : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => y - c * d * Real.log (1 + (t - x) / c)) (-d) x := by
  have h := (((hasDerivAt_id x).sub_const x).div_const c).const_add 1
  have h' := (h.log (by simp)).const_mul (c * d)
  convert! h'.const_sub y using 1
  simp only [id_eq, sub_self, zero_div, add_zero, div_one]
  field_simp

theorem right_derivative (ha : 0 < a) (hb : 0 < b)
    (h : ∀ u : ℝ, 0 < u →
      a * d * Real.log (1 + u / a) ≤ f x - f (x + u) ∧ f x - f (x + u) ≤ b * d * Real.log (1 + u / b)) :
    HasDerivWithinAt f (-d) (Ioi x) x := by
  let p c t := f x - c * d * Real.log (1 + (t - x) / c)
  have he c : p c x = f x := by simp [p]
  have ht c (hc : 0 < c) := hasDerivWithinAt_iff_tendsto_slope.mp
    ((profile_derivative c d x (f x) hc).hasDerivWithinAt (s := Ioi x))
  have hs (t : ℝ) (ht : x < t) :
      secantValue87 (p b) x t ≤ secantValue87 f x t ∧ secantValue87 f x t ≤ secantValue87 (p a) x t := by
    obtain ⟨h₁, h₂⟩ := h (t - x) (sub_pos.mpr ht)
    rw [show x + (t - x) = t by ring] at h₁ h₂
    simp only [secantValue87, slope_def_field, he]
    constructor <;> apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ht.le) <;>
      unfold p <;> linarith
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht b hb) (ht a ha) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t h; exact (hs t h.1).1
  · filter_upwards [self_mem_nhdsWithin] with t h; exact (hs t h.1).2

theorem of_right (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hd : ∀ t, 0 < t → HasDerivWithinAt f (g t) (Ioi t) t) (hx : 0 < x) :
    HasDerivAt f (g x) x := by
  have hi := intervalIntegral.integral_hasDerivAt_right (f := g) (a := x) (b := x)
    (by simp) (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hg.continuousAt (isOpen_Ioi.mem_nhds hx))
  apply (hi.const_add (f x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have hpos : 0 < min x t := lt_min hx ht
  have hs : uIcc x t ⊆ Ioi 0 := fun _ he => hpos.trans_le he.1
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hs)
    (fun y hy => hd y (hpos.trans hy.1)) (hg.mono hs).intervalIntegrable]
  ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral

variable {K L : Type} [Field K] [Field L]

private theorem map_triple (φ : K →+* L) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (U : X → Y → Z → L) (he : ∀ x y z, φ (T x y z) = U x y z) :
    Tensor.map φ (Tensor.ofRaw (triple T)) = Tensor.ofRaw (triple U) := by
  rw [Tensor.map_ofRaw]
  refine Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_)
  erw [Raw.coeff_map, Raw.coeff_ofTable, Raw.coeff_ofTable]
  exact he _ _ _

theorem binary_of_closed (h : ∀ (L : Type) [Field L] [IsAlgClosed L], BinaryLaw L) : BinaryLaw K := by
  intro f hf p hp he m
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  obtain ⟨g, hg, hmap⟩ := Tensor.extend_field L f hf
  have h₁ (a b : ℕ) : g (binary L a b) = f (binary K a b) := by
    rw [← hmap]
    exact congrArg g (map_triple φ _ _ (fun _ _ _ => by simp [convolution, apply_ite φ])).symm
  have h₂ (a b : ℕ) : g (reverseOutput L a b) = f (reverseOutput K a b) := by
    rw [← hmap]
    exact congrArg g (map_triple φ _ _ (fun _ _ _ => by simp [convolution, apply_ite φ])).symm
  rw [← hmap, Tensor.map_wire] at he
  simpa only [h₁, h₂] using h L g hg p hp he m

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter Minimum Spectral
open scoped Topology

theorem binary_law (K : Type) [Field K] : BinaryLaw K :=
  binary_of_closed (fun L _ _ => (closed_fulfills L).binary)

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X)
    (v : Fin 3 → X) {i j : Fin 3}

private theorem scaled_limit (hij : i ≠ j) {T : ℝ → Tensor K Site} (ht : ∀ n, T n ≠ 0)
    {B d : ℝ} (hd : 0 < d) (hD : 0 < A.price v 2)
    (h : Tendsto (fun n => Real.log 2 * A.price (placement v i j) (T n) -
      A.price v 2 * Real.log n) atTop (𝓝 B)) :
    Tendsto (fun n : ℝ => (point A (placement v i j) (T n) : ℝ) ^ (1 / (d / A.price v 2)) /
      n ^ (1 / (d / A.price v 2))) atTop (𝓝 (Real.exp (B / d))) := by
  apply ((h.div_const d).rexp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have hp := point_pos (point_mono A (placement v i j)) (ht n)
  rw [price_eq A (placement v i j), placement_two A v hij, Real.rpow_def_of_pos hp,
    Real.rpow_def_of_pos hn, ← Real.exp_sub]
  congr 1
  field_simp

theorem family [Infinite K] (u d : Vec) (hu : Positive u) (hd : Positive d)
    (hopp : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Dist.dist (v j) (v k) = d i) :
    Family (pairs A v) d u (A.price v 2) := by
  refine ⟨pairs_symm A v, fun i j hij _ _ _ => pairs_scale A v hij, ?_⟩
  intro i j k hij hik hjk
  obtain ⟨hD, he⟩ := scaled_wire A v hij hik hjk (hd i) (hopp i j k hij hik hjk)
  let f := point A (placement v i j)
  let p := d i / A.price v 2
  have hp : 0 < p := div_pos (hd i) hD
  let a (n : ℝ) := ⌊u i * n⌋₊
  have ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 (u i)) := tendsto_nat_floor_mul_div_atTop (hu i).le
  have hr (n : ℝ) := binary_law K f (point_mono _ _) p hp he (a n)
  apply curve_limit (q := fun n => n ^ (1 / p)) (hu i) ha (fun _ hn => by positivity) hr
    (fun _ _ => Real.exp_pos _)
  · intro x hx b hb
    exact scaled_limit A v hij (fun n => binary_ne_zero _ _) (hd i) hD
      (binary_limit A v hij (hu i) hx ha hb)
  · intro x hx b hb
    have h := binary_limit A v hik (hu i) hx ha hb
    simp_rw [price_turn A v hij hik hjk] at h
    exact scaled_limit A v hij (fun n => reverse_ne_zero _ _) (hd i) hD h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Set Filter

structure Radial (D : Vec → ℝ) (Q : Vec → Vec → ℝ) : Prop where
  continuous : ∀ v, Positive v → ContinuousOn (Q v) {s | Positive s}
  scale : ∀ v s, Positive v → Positive s → ∀ r : ℝ, 0 < r →
    Q v (r • s) = Q v s - D v⁻¹ * Real.log r
  contract : ∀ v w s, Positive v → Positive w → Positive s → v ≤ w → ∀ t : ℝ, 0 < t →
    Q w s - Q w (s + t • w) ≤ Q v s - Q v (s + t • v)

def potential (Q : Vec → Vec → ℝ) (v s : Vec) : ℝ :=
  Q v s + ∑ i, (v i)⁻¹ * Real.log (s i) - (∑ i, v i)⁻¹ * Real.log (∑ i, s i)

variable {F : Type} [Field F] {D : Vec → ℝ} {Q : Vec → Vec → ℝ} {v s : Vec}

private theorem pos_inv (h : Positive v) : Positive v⁻¹ := fun i => inv_pos.mpr (h i)
private theorem pos_sum (h : Positive v) : 0 < ∑ i, v i :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
private theorem pos_scale (h : Positive v) {r : ℝ} (hr : 0 < r) : Positive (r • v) :=
  fun i => mul_pos hr (h i)

theorem Radial.potential_scale (h : Radial D Q) (hv : Positive v) (hs : Positive s)
    {r : ℝ} (hr : 0 < r) :
    potential Q v (r • s) = potential Q v s - defect D v * Real.log r := by
  unfold potential defect
  rw [h.scale _ _ hv hs _ hr]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Real.log_mul hr.ne' (pos_sum hs).ne']
  simp_rw [Real.log_mul hr.ne' (hs _).ne', mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem Radial.potential_continuous (h : Radial D Q) (hv : Positive v) :
    ContinuousOn (potential Q v) {s | Positive s} := by
  have hi (i : Fin 3) : ContinuousOn (fun s : Vec => Real.log (s i)) {s | Positive s} :=
    (continuous_apply i).continuousOn.log fun _ hs => (hs i).ne'
  have hs : ContinuousOn (fun s : Vec => Real.log (∑ i, s i)) {s | Positive s} :=
    (continuous_finsetSum _ (fun i _ => continuous_apply i)).continuousOn.log
      fun _ hs => (pos_sum hs).ne'
  exact ((h.continuous v hv).add (continuousOn_finsetSum _ (fun i _ =>
    (hi i).const_mul _))).sub (hs.const_mul _)

private theorem common_cost (h : Radial D Q) (hd : Tripod F D) (hs : Positive s)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Q (r⁻¹ • s) s - Q (r⁻¹ • s) (s + t • (r⁻¹ • s)) =
      r * D s⁻¹ * Real.log (1 + t / r) := by
  have he : s + t • (r⁻¹ • s) = (1 + t / r) • s := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hi : (r⁻¹ • s)⁻¹ = r • s⁻¹ := by ext i; simp [mul_comm]
  rw [he, h.scale _ _ (pos_scale hs (inv_pos.mpr hr)) hs _ (by positivity), hi,
    hd.scale _ (pos_inv hs) r hr]
  ring

private theorem radii (hv : Positive v) (hs : Positive s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v ≤ a⁻¹ • s ∧ b⁻¹ • s ≤ v := by
  let x := ∑ i, v i / s i
  let y := ∑ i, s i / v i
  have hx : 0 < x := Finset.sum_pos (fun i _ => div_pos (hv i) (hs i)) Finset.univ_nonempty
  have hy : 0 < y := Finset.sum_pos (fun i _ => div_pos (hs i) (hv i)) Finset.univ_nonempty
  refine ⟨x⁻¹, y, by positivity, hy, ?_, ?_⟩
  · rw [inv_inv]
    intro i
    exact (div_le_iff₀ (hs i)).mp (Finset.single_le_sum
      (fun j _ => (div_pos (hv j) (hs j)).le) (Finset.mem_univ i))
  · intro i
    have he : s i / v i ≤ y := Finset.single_le_sum
      (fun j _ => (div_pos (hs j) (hv j)).le) (Finset.mem_univ i)
    exact (inv_mul_le_iff₀ hy).2 ((div_le_iff₀ (hv i)).mp he)

private theorem Radial.right (h : Radial D Q) (hd : Tripod F D) (hv : Positive v)
    {p : ℝ → Vec} {x : ℝ} (hs : Positive (p x))
    (hp : ∀ t : ℝ, p (x + t) = p x + t • v) :
    HasDerivWithinAt (fun t => Q v (p t)) (-D (p x)⁻¹) (Ioi x) x := by
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := radii hv hs
  apply right_derivative ha hb
  intro t ht
  rw [hp t, ← common_cost h hd hs ha ht, ← common_cost h hd hs hb ht]
  exact ⟨h.contract _ _ _ hv (pos_scale hs (by positivity)) hs ha' t ht,
    h.contract _ _ _ (pos_scale hs (by positivity)) hv hs hb' t ht⟩

theorem Radial.direction (h : Radial D Q) (hd : Tripod F D) (hv : Positive v)
    {u : Vec} {t : ℝ} (hp : Positive (u + t • v)) :
    HasDerivWithinAt (fun s => potential Q v (u + s • v))
      (-defect D (u + t • v)) (Ioi t) t := by
  let p (s : ℝ) := u + s • v
  have he := h.right hd hv (p := p) hp (by intro x; unfold p; rw [add_smul, add_assoc])
  have h₁ (i : Fin 3) : HasDerivAt (fun s => p s i) (v i) t := by
    simpa only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using!
      ((hasDerivAt_id t).mul_const (v i)).const_add (u i)
  have h₂ (i : Fin 3) :
      HasDerivAt (fun s => (v i)⁻¹ * Real.log (p s i)) (p t i)⁻¹ t := by
    have he : (v i)⁻¹ * (v i / p t i) = (p t i)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hv i).ne', one_mul]
    rw [← he]
    exact ((h₁ i).log (hp i).ne').const_mul _
  have h₃ : HasDerivAt (fun s => ∑ i, p s i) (∑ i, v i) t :=
    HasDerivAt.fun_sum fun i _ => h₁ i
  have h₄ : HasDerivAt (fun s => (∑ i, v i)⁻¹ * Real.log (∑ i, p s i)) (∑ i, p t i)⁻¹ t := by
    have he : (∑ i, v i)⁻¹ * ((∑ i, v i) / ∑ i, p t i) = (∑ i, p t i)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pos_sum hv).ne', one_mul]
    rw [← he]
    exact (h₃.log (pos_sum hp).ne').const_mul _
  have h₅ : HasDerivAt (fun s => ∑ i, (v i)⁻¹ * Real.log (p s i)) (∑ i, (p t i)⁻¹) t :=
    HasDerivAt.fun_sum fun i _ => h₂ i
  rw [show -defect D (u + t • v) = -D (p t)⁻¹ + (∑ i, (p t i)⁻¹) - (∑ i, p t i)⁻¹ by
    unfold defect p; ring]
  exact (he.add h₅.hasDerivWithinAt).sub h₄.hasDerivWithinAt

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Set Filter
open scoped Topology

def unit (i : Fin 3) : Vec := fun j => if j = i then 1 else 0

theorem unit_move (v : Vec) (i : Fin 3) : unit i + v = move v i 1 := by
  ext j; by_cases h : j = i <;> simp [unit, move, h, add_comm]

def along (Q : Vec → Vec → ℝ) (v : Vec) (i : Fin 3) (t : ℝ) : ℝ :=
  potential Q v (unit i + t • v)

variable {F : Type} [Field F] {D : Vec → ℝ} {Q : Vec → Vec → ℝ} {v u : Vec} {s t : ℝ}

theorem pos_along (hv : Positive v) (i : Fin 3) (ht : 0 < t) :
    Positive (unit i + t • v) := by
  rw [unit_move]
  exact (show Positive (t • v) from fun j => mul_pos ht (hv j)).move i zero_le_one

theorem Radial.axis_deriv (h : Radial D Q) (hd : Tripod F D) (hv : Positive v) (i : Fin 3)
    (ht : 0 < t) : HasDerivAt (along Q v i) (-defect D (move (t • v) i 1)) t := by
  have hp : ContinuousOn (along Q v i) (Ioi 0) :=
    (h.potential_continuous hv).comp (by fun_prop) (fun _ hx => pos_along hv i hx)
  let f (x : ℝ) := -defect D (move (x • v) i 1)
  have hc : ContinuousOn f (Ioi 0) := by
    have he : ContinuousOn (fun x : ℝ => 1 / x) (Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx)
    have h₁ := (hd.regular.continuous _ hv i).comp he (fun x hx => mem_Ici.mpr (one_div_pos.mpr (show 0 < x from hx)).le)
    refine ((h₁.div continuousOn_id (fun _ hx => ne_of_gt hx)).neg).congr ?_
    intro x hx
    exact congrArg Neg.neg (hd.regular.scale hv i hx zero_le_one)
  refine of_right hp hc ?_ ht
  intro x hx
  unfold f
  rw [← unit_move]
  exact h.direction hd hv (pos_along hv i hx)

theorem Radial.axis_far (h : Radial D Q) (hv : Positive v) (i j : Fin 3) :
    Tendsto (fun T : ℝ => along Q v i T - along Q v j T) atTop (𝓝 0) := by
  let p (i : Fin 3) (T : ℝ) := T⁻¹ • unit i + v
  have hpos i T (ht : 0 < T) : Positive (p i T) := by
    intro j
    have := hv j
    unfold p unit
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split <;> positivity
  have he i T (ht : 0 < T) : along Q v i T = potential Q v (p i T) - defect D v * Real.log T := by
    unfold along
    rw [show unit i + T • v = T • p i T by simp [p, smul_add, ht.ne']]
    exact h.potential_scale hv (hpos _ _ ht) ht
  have hl (i : Fin 3) : Tendsto (fun T => potential Q v (p i T)) atTop (𝓝 (potential Q v v)) := by
    apply ((h.potential_continuous hv) v hv).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, (eventually_gt_atTop 0).mono (fun T hT => hpos _ _ hT)⟩
    simpa [p] using ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).smul_const (unit i)).add_const v
  have hh := (hl i).sub (hl j)
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with T ht
  rw [he _ _ ht, he _ _ ht]
  ring

theorem Radial.segment (h : Radial D Q) (hd : StarTripod F D) (hv : Positive v)
    (hu : Positive u) (hs : 1 ≤ ∑ i, u i) (ht : 0 ≤ t) :
    |potential Q v (u + t • v) - potential Q v u| ≤ t := by
  let p (x : ℝ) := u + x • v
  have hu' (x) (hx : 0 ≤ x) : u ≤ p x :=
    fun i => le_add_of_nonneg_right (mul_nonneg hx (hv i).le)
  have hp x (hx : 0 ≤ x) : Positive (p x) := fun i => (hu i).trans_le (hu' x hx i)
  have hc : ContinuousOn (fun x => potential Q v (p x)) (Icc 0 t) :=
    (h.potential_continuous hv).comp (by unfold p; fun_prop) (fun _ hx => hp _ hx.1)
  have hb (x : ℝ) (hx : x ∈ Ico 0 t) : ‖-defect D (p x)‖ ≤ 1 := by
    rw [norm_neg, Real.norm_of_nonneg (hd.toTripod.regular.nonneg _ (hp _ hx.1))]
    refine (hd.cap (hp _ hx.1)).trans (inv_le_one_of_one_le₀ ?_)
    exact hs.trans (Finset.sum_le_sum (fun i _ => hu' x hx.1 i))
  have he := norm_image_sub_le_of_norm_deriv_right_le_segment hc
    (fun _ hx => (h.direction hd.toTripod hv (hp _ hx.1)).Ici_of_Ioi) hb t ⟨ht, le_rfl⟩
  simpa only [p, zero_smul, add_zero, Real.norm_eq_abs, sub_zero, one_mul] using he

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Set Filter
open scoped Topology

def near (i : Fin 3) (r : ℝ) : Vec := fun j => if j = i then 1 else r

private theorem near_pos (i : Fin 3) {r : ℝ} (hr : 0 < r) : Positive (near i r) := by
  intro j
  unfold near
  split <;> positivity

private theorem near_sum (i : Fin 3) {r : ℝ} (hr : 0 < r) : 1 ≤ ∑ j, near i r j := by
  have he := Finset.single_le_sum (fun j _ => (near_pos i hr j).le) (Finset.mem_univ i)
  simpa [near] using he

private theorem near_limit (i : Fin 3) : Tendsto (near i) (𝓝[>] 0) (𝓝 (unit i)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : j = i
  · simp [near, unit, h]
  · simpa only [near, unit, ite_eq_right h] using!
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))

variable {F : Type} [Field F] {D : Vec → ℝ} {Q : Vec → Vec → ℝ} {v : Vec}

private theorem Radial.axis_near (h : Radial D Q) (hd : StarTripod F D)
    (hv : Positive v) {i : Fin 3} {b : ℝ}
    (hb : Tendsto (fun r => potential Q v (near i r)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun T : ℝ => along Q v i (1 / T)) atTop (𝓝 b) := by
  have he (t : ℝ) (ht : 0 < t) : |along Q v i t - b| ≤ t := by
    have hu : Tendsto (fun r => potential Q v (near i r + t • v)) (𝓝[>] 0)
        (𝓝 (along Q v i t)) := by
      apply ((h.potential_continuous hv) _ (pos_along hv i ht)).tendsto.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(near_limit i).add_const _, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr j
      exact add_pos (near_pos i hr j) (mul_pos ht (hv j))
    apply le_of_tendsto (hu.sub hb).abs
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.segment hd hv (near_pos i hr) (near_sum i hr) ht.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 / ε)] with T hT
  rw [Real.dist_eq]
  have hT₀ := (one_div_pos.mpr hε).trans hT
  exact (he _ (one_div_pos.mpr hT₀)).trans_lt ((one_div_lt hT₀ hε).mpr hT)

def AxisLimits (D : Vec → ℝ) (Q : Vec → Vec → ℝ) : Prop :=
  ∀ v, Positive v → ∃ E : ℝ, 0 ≤ E ∧ ∀ w, Positive w → w ≤ (2 : ℝ) • v →
    v 1 ≤ w 1 → v 2 ≤ w 2 → ∃ b : Fin 3 → ℝ,
      (∀ i, Tendsto (fun r => potential Q w (near i r)) (𝓝[>] 0) (𝓝 (b i))) ∧
      ∀ i j, b i - b j ≤ E * defect D w

theorem Radial.uniform (h : Radial D Q) (hd : StarTripod F D) (ha : AxisLimits D Q) :
    Face.Uniform (defect D) := by
  intro v hv
  obtain ⟨E, hE, hb⟩ := ha v hv
  refine ⟨E, hE, ?_⟩
  intro w hw hu h₁ h₂ i j ζ hζ
  obtain ⟨b, hl, he⟩ := hb w hw hu h₁ h₂
  have ht := ((h.axis_near hd hw (hl i)).sub (h.axis_near hd hw (hl j))).sub
    (h.axis_far hw i j)
  rw [sub_zero] at ht
  have hs := (he i j).trans_lt (lt_add_of_pos_right _ hζ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_lt_const hs] with T hT hh
  have hm (k : Fin 3) := integral_potential hd.toTripod.regular hw
    (fun x hx => h.axis_deriv hd.toTripod hw k hx) hT
  rw [hm i, hm j]
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Profile Set

variable {p d x s : ℝ}

theorem log_max (hp : 0 < p) (hs : 0 < s) (hx : 0 < x) :
    p * Real.log x - s * x ≤ p * Real.log (p / s) - p := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hs hx) hp)
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul hs.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p (s * x / p), mul_div_cancel₀ _ hp.ne'] at hh
  rw [Real.log_div hp.ne' hs.ne']
  linarith only [hh]

def cost {ι : Type} [Fintype ι] (s x : ι → ℝ) := ∑ i, s i * x i

def variational {ι : Type} [Fintype ι] (R : (ι → ℝ) → ℝ) (d : ℝ) (s : ι → ℝ) : ℝ :=
  sSup ((fun x => d + R x - cost s x) '' {x | ∀ i, 0 < x i})

structure Growth (R : Vec → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  scale : ∀ x, Positive x → ∀ t : ℝ, 0 < t → R (t • x) = R x + d * Real.log t
  bound : ∀ x, Positive x → R x ≤ d * Real.log (mass x)

variable {R : Vec → ℝ} {v w u : Vec} {t : ℝ}

theorem variational_le {s : Vec} {B : ℝ} (h : ∀ x, Positive x → d + R x - cost s x ≤ B) :
    variational R d s ≤ B := by
  apply csSup_le
  · exact ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem Growth.lower (h : Growth R d) (hv : Positive v) (hw : Positive w) :
    d + R w - cost v w ≤ variational R d v := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  let p := min (v 0) (min (v 1) (v 2))
  have hp : 0 < p := lt_min (hv _) (lt_min (hv _) (hv _))
  have hv' (i : Fin 3) : p ≤ v i := by fin_cases i <;> simp [p]
  refine ⟨d * Real.log (d / p), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hc : p * mass x ≤ cost v x := by
    rw [cost, mass, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hv' i) (hx i).le)
  linarith only [hc, h.bound _ hx, log_max h.pos hp (mass_pos hx)]

private theorem cost_scale (s x : Vec) (t : ℝ) : cost (t • s) x = cost s (t • x) := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Growth.log_scale (h : Growth R d) (hv : Positive v) (ht : 0 < t) :
    variational R d (t • v) = variational R d v - d * Real.log t := by
  have upper {v : Vec} {t : ℝ} (hv : Positive v) (ht : 0 < t) :
      variational R d (t • v) ≤ variational R d v - d * Real.log t := by
    apply variational_le
    intro x hx
    have he := h.lower hv (show Positive (t • x) from fun i => mul_pos ht (hx i))
    rw [h.scale x hx _ ht, ← cost_scale] at he
    linarith
  refine le_antisymm (upper hv ht) ?_
  have he := upper (show Positive (t • v) from fun i => mul_pos ht (hv i)) (inv_pos.mpr ht)
  rw [inv_smul_smul₀ ht.ne', Real.log_inv] at he
  linarith

private theorem open_positive : IsOpen {v : Vec | Positive v} := by
  simp only [Positive, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem Growth.continuous (h : Growth R d) :
    ContinuousOn (variational R d) {v | Positive v} := by
  apply ConvexOn.continuousOn open_positive
  constructor
  · intro v hv w hw a b ha hb hab i
    change 0 < a * v i + b * w i
    rcases eq_or_lt_of_le ha with rfl | ha
    · simpa [show b = 1 by linarith] using hw i
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hv i)) (mul_nonneg hb (hw i).le)
  intro v hv w hw a b ha hb hab
  apply variational_le
  intro x hx
  have he : cost (a • v + b • w) x = a * cost v x + b * cost w x := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hh : (a + b) * (d + R x) = d + R x := by rw [hab, one_mul]
  rw [he, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (h.lower hv hx) ha,
    mul_le_mul_of_nonneg_left (h.lower hw hx) hb, hh]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Profile

structure Root (D : Vec → ℝ) (v : Vec) (R : Vec → ℝ) (P : PairPrices) : Prop where
  growth : Growth R (D v⁻¹)
  family : Family P (opposite v) (criticalWidth v) (D v⁻¹)
  chord : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, Positive x →
    opposite v i * R x ≤ (v j)⁻¹ * P i j (x i) (x j) + (v k)⁻¹ * P i k (x i) (x k)
  pairing : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, Positive x → x k = x i + x j →
    P i j (x i) (x j) ≤ R x

def adjusted (D : Vec → ℝ) (R : Vec → Vec → ℝ) (v s : Vec) :=
  variational (R v⁻¹) (D v⁻¹) (s / v)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum Filter
open scoped Topology

variable {F : Type} [Field F] {D : Vec → ℝ} {v : Vec} {P : PairPrices}

def axisValue (D : Vec → ℝ) (v : Vec) (P : PairPrices) (i : Fin 3) : ℝ :=
  intercept P (opposite v) (criticalWidth v) i +
    residual D v i * Real.log (residual D v i / ((v i)⁻¹ * criticalWidth v i))

theorem Family.at_critical (h : Family P (opposite v) (criticalWidth v) (D v⁻¹))
    (hd : StarTripod F D) (hv : Positive v) :
    Critical (criticalWidth v) (intercept P (opposite v) (criticalWidth v)) (opposite v)
      (fun i j => P i j (criticalWidth v i) (criticalWidth v j)) (defect D v) :=
  h.critical (critical_pos hv) (opposite_pos hv) (hd.pos _ (fun i => inv_pos.mpr (hv i))).le
    (fun _ _ _ => critical_sum hv) (fun _ _ => critical_pair D hv)

private theorem correction {a u b Δ ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hu : ε ≤ u)
    (hΔ : 0 ≤ Δ) (hb : b = a * u + Δ) (hb' : b ≤ a) :
    0 ≤ b * Real.log (b / (a * u)) ∧ b * Real.log (b / (a * u)) ≤ Δ / ε := by
  have hu' := hε.trans_le hu
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hh := (one_le_div (mul_pos ha hu')).mpr (show a * u ≤ b by linarith)
  have hl := Real.log_nonneg hh
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ a * Real.log (b / (a * u)) := mul_le_mul_of_nonneg_right hb' hl
    _ ≤ a * (b / (a * u) - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ha.le
    _ = Δ / u := by rw [hb]; field_simp; ring
    _ ≤ Δ / ε := div_le_div_of_nonneg_left hΔ hε hu

theorem Family.axis_bound (h : Family P (opposite v) (criticalWidth v) (D v⁻¹))
    (hd : StarTripod F D) (hv : Positive v) {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ i, ε ≤ criticalWidth v i) (i j : Fin 3) :
    axisValue D v P i - axisValue D v P j ≤ (5 / ε ^ 2 + 1 / ε) * defect D v := by
  have hz := hd.toTripod.regular.nonneg _ hv
  have he := (h.at_critical hd hv).intercepts (opposite_pos hv) hz hε hu (critical_le hv) i j
  have hh (i) := correction (inv_pos.mpr (hv i)) hε (hu i) hz (residual_eq D hv i)
    (residual_bounds hd hv i).2
  have hi := (hh i).2
  have hj := (hh j).1
  unfold axisValue
  simp only [div_eq_mul_inv] at hi hj he ⊢
  linarith only [hi, hj, he]

theorem axisLimits {Q : Vec → Vec → ℝ} (hd : StarTripod F D)
    (h : ∀ v, Positive v → ∃ P : PairPrices, Family P (opposite v) (criticalWidth v) (D v⁻¹) ∧
      ∀ i, Tendsto (fun r => Energy.potential Q v (Energy.near i r)) (𝓝[>] 0)
        (𝓝 (axisValue D v P i))) :
    Energy.AxisLimits D Q := by
  intro v hv
  obtain ⟨ε, hε, he⟩ := uniform_width hv
  refine ⟨5 / ε ^ 2 + 1 / ε, by positivity, ?_⟩
  intro w hw hw' h₁ h₂
  obtain ⟨P, hp, hlim⟩ := h w hw
  exact ⟨axisValue D w P, hlim, hp.axis_bound hd hw hε (he _ hw hw' h₁ h₂)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Spectral Minimum Filter
open scoped Topology

variable {F : Type} [Field F] (A : MatrixExponent.Prices.Atlas F Twig) {a v x : Vec} {i j k : Fin 3}

def rootPlacement (a : Vec) : Option (Fin 3) → Twig := Multi.sites Twig.origin (Twig.mark a)

def rootPrices (a x : Vec) : ℝ :=
  Twig.label A a * Real.log (profile (point A (rootPlacement a)) x)

private theorem root_chord (ha : Positive a) (hjk : j ≠ k) (T : Tensor F (Option (Fin 3))) :
    (a j + a k) * A.price (rootPlacement a) T ≤
      a j * A.price (Twig.mark a ∘ terminal k) T + a k * A.price (Twig.mark a ∘ terminal j) T := by
  let t := a k / (a j + a k)
  have hd := add_pos (ha j) (ha k)
  have ht : 0 ≤ t := (div_pos (ha k) hd).le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith [ha j])
  have hk : t * (a j + a k) = a k := div_mul_cancel₀ _ hd.ne'
  have hj : (1 - t) * (a j + a k) = a j := by linarith
  let f l := Twig.mark a ∘ terminal l
  have hm (l) : Dist.dist Twig.origin (Twig.mark a l) = a l := by
    simp [Twig.mark, Twig.radius, (ha l).le]
  have hdist : Dist.dist (Twig.mark a k) (Twig.mark a j) = a j + a k := by
    rw [Twig.mark_dist ha ha, ite_eq_right hjk.symm, add_comm]
  have h₁ (s) : Dist.dist (f k s) (rootPlacement a s) = t * Dist.dist (f k s) (f j s) := by
    cases s with
    | some l => simp [f, terminal, rootPlacement, Multi.sites]
    | none =>
      change Dist.dist (Twig.mark a k) Twig.origin = t * Dist.dist (Twig.mark a k) (Twig.mark a j)
      rw [dist_comm, hm, hdist, hk]
  have h₂ (s) : Dist.dist (rootPlacement a s) (f j s) = (1 - t) * Dist.dist (f k s) (f j s) := by
    cases s with
    | some l => simp [f, terminal, rootPlacement, Multi.sites]
    | none =>
      change Dist.dist Twig.origin (Twig.mark a j) = (1 - t) * Dist.dist (Twig.mark a k) (Twig.mark a j)
      rw [hm, hdist, hj]
  have h := mul_le_mul_of_nonneg_left (A.chord ht ht' h₁ h₂ T) hd.le
  rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a j + a k) (1 - t), hj, mul_comm (a j + a k) t, hk] at h

theorem root_label (ha : Positive a) : A.price (rootPlacement a) 2 = Twig.label A a := by
  have he (l : Fin 3) : A.price (Twig.mark a ∘ terminal l) 2 = Twig.label A a := by
    have hs : Function.Surjective (terminal l) := fun m => ⟨some m, rfl⟩
    rw [A.place, Function.comp_apply, Tensor.place_eq_group _ hs, map_ofNat]
    rfl
  apply le_antisymm
  · have h := root_chord A ha (j := 0) (k := 1) (by decide) 2
    rw [he, he, ← add_mul] at h
    exact le_of_mul_le_mul_left h (add_pos (ha 0) (ha 1))
  · change A.price (rootPlacement a ∘ some) 2 ≤ _
    rw [A.place, Function.comp_apply]
    apply Multi.monotone_price
    have h := Tensor.place_add_le (K := F) (some : Fin 3 → Option (Fin 3)) 1 1
    simp only [Tensor.place_one, one_add_one_eq_two] at h
    exact h

variable [Infinite F]

theorem root_limit (ha : Positive a) (hx : Positive x)
    {α : Type*} {l : Filter α} {N : α → ℝ} (hN : Tendsto N l atTop) {L : α → Fin 3 → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (x i))) :
    Tendsto (fun n => Real.log 2 * A.price (rootPlacement a) (polynomial F (L n)) -
      Twig.label A a * Real.log (N n)) l (𝓝 (rootPrices A a x)) := by
  have h := (log_profile_limit (point_mono A (rootPlacement a)) hx hN hL).const_mul (Twig.label A a)
  apply h.congr'
  filter_upwards [] with n
  rw [price_eq A (rootPlacement a), root_label A ha, mul_sub]

theorem root_growth (hA : Twig.Homogeneous A) (ha : Positive a) :
    Energy.Growth (rootPrices A a) (Twig.label A a) := by
  let f := point A (rootPlacement a)
  have hf : Monotone f := point_mono A _
  have hp := hA.star.pos a ha
  refine ⟨hp, ?_, ?_⟩
  · intro x hx s hs
    have he : profile f (s • x) = s * profile f x := (scaling_polynomial f hf).scale_smul hx hs
    unfold rootPrices
    rw [he, Real.log_mul hs.ne' (profile_pos hf hx).ne']
    ring
  · intro x hx
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (profile_pos hf hx)
      ((scaling_polynomial f hf).scale_bound hx)) hp.le

private def floors (x : Vec) (N : ℝ) (i : Fin 3) := ⌊x i * N⌋₊

private theorem floor_lim (hx : Positive x) (i : Fin 3) :
    Tendsto (fun N : ℝ => (floors x N i : ℝ) / N) atTop (𝓝 (x i)) :=
  tendsto_nat_floor_mul_div_atTop (hx i).le

private theorem floors_pos (hx : Positive x) (i : Fin 3) :
    ∀ᶠ N : ℝ in atTop, 0 < floors x N i := by
  filter_upwards [eventually_ge_atTop (1 / x i)] with N hN
  exact Nat.floor_pos.mpr (by rw [mul_comm]; exact (div_le_iff₀ (hx i)).mp hN)

private theorem pair_lim (a : Vec) (hx : Positive x) (hij : i ≠ j) :
    Tendsto (fun N : ℝ =>
      Real.log 2 * A.price (placement (Twig.mark a) i j)
        (polynomial F (two (floors x N i) (floors x N j))) - Twig.label A a * Real.log N)
      atTop (𝓝 (pairs A (Twig.mark a) i j (x i) (x j))) := by
  apply pairs_limit A (Twig.mark a) hij (hx i) (hx j) tendsto_id
  rintro (_ | _) <;> exact floor_lim hx _

theorem profile_pairing (ha : Positive a) (hx : Positive x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : x k = x i + x j) :
    pairs A (Twig.mark a) i j (x i) (x j) ≤ rootPrices A a x := by
  refine le_of_tendsto_of_tendsto (pair_lim A a hx hij)
    (root_limit A ha hx tendsto_id (floor_lim hx)) ?_
  filter_upwards [floors_pos hx i, eventually_ge_atTop 0] with N h₁ hN
  have h₂ : floors x N i + floors x N j ≤ floors x N k := by
    unfold floors
    rw [hk, add_mul]
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le (mul_nonneg (hx i).le hN)) (Nat.floor_le (mul_nonneg (hx j).le hN))
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show placement (Twig.mark a) i j = rootPlacement a ∘ (some ∘ pairSite i j) from rfl,
    A.place, Function.comp_apply]
  exact Multi.monotone_price A _ (extract_pair hij hik hjk h₁ h₂)

theorem profile_chord (ha : Positive a) (hx : Positive x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (a j + a k) * rootPrices A a x ≤
      a j * pairs A (Twig.mark a) i j (x i) (x j) + a k * pairs A (Twig.mark a) i k (x i) (x k) := by
  refine le_of_tendsto_of_tendsto
    ((root_limit A ha hx tendsto_id (floor_lim hx)).const_mul (a j + a k))
    (((pair_lim A a hx hij).const_mul (a j)).add ((pair_lim A a hx hik).const_mul (a k))) ?_
  filter_upwards [floors_pos hx i] with N h₁
  let T := polynomial F (floors x N)
  have hbound {j k} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      A.price (Twig.mark a ∘ terminal k) T ≤ A.price (placement (Twig.mark a) i j)
        (polynomial F (two (floors x N i) (floors x N j))) := by
    rw [placement, A.place, A.place]
    exact Multi.monotone_price A _ (absorb hij hik hjk h₁)
  have h := (root_chord A ha hjk T).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hbound hij hik hjk) (ha j).le)
      (mul_le_mul_of_nonneg_left (hbound hik hij hjk.symm) (ha k).le))
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.log 2 by positivity)
  dsimp only [id_eq, T] at h' ⊢
  linarith only [h']

theorem root (hA : Twig.Homogeneous A) (hv : Positive v)
    (hf : Family (pairs A (Twig.mark v⁻¹)) (opposite v) (criticalWidth v) (Twig.label A v⁻¹)) :
    Energy.Root (Twig.label A) v (rootPrices A v⁻¹) (pairs A (Twig.mark v⁻¹)) := by
  have ha : Positive v⁻¹ := fun i => inv_pos.mpr (hv i)
  refine ⟨root_growth A hA ha, hf, ?_, ?_⟩
  · intro i j k hij hik hjk x hx
    rw [opposite_eq v hij hik hjk]
    exact profile_chord A ha hx hij hik hjk
  · intro i j k hij hik hjk x hx hk
    exact profile_pairing A ha hx hij hik hjk hk

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end
end
