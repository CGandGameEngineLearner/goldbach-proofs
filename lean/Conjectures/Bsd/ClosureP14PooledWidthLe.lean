import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC05Ext2

import Conjectures.Bsd.ClosureExportRadcomCatStackB

/- Adapted from openai/math, Copyright OpenAI contributors, Apache-2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/C05/Perm/{ChargeMoment,WidthMean}.lean
   and C05/Geom/{StackBox,StackWidth}.lean. The charge norm identity
   here uses iterated integration of indicator pairings on finite sums. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC05.PermCharge Conjectures.Bsd.SeedC10C13b
open Conjectures.Bsd.SeedC10C13b.StackHelpers
open Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section
namespace P14Width
variable {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Fintype ι] (s : C.Stack ι)

section
variable {I : Type} {n : ℕ} (π : Equiv.Perm I)
variable [Fintype I]

/-- Pooled charge restricted to some positions, retaining original normalization. -/
def partialPooled (s : Finset I) (z : Fin n → Signs I) : ℝ :=
  (∑ x ∈ Finset.univ ×ˢ s, atom π x z) / Real.sqrt (Fintype.card I)

theorem partialPooled_univ (z : Fin n → Signs I) :
    partialPooled π Finset.univ z = pooled π z := by
  rw [partialPooled, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul]
  rfl

variable [DecidableEq I]

theorem expect_atom_mul (x y : Fin n × I) :
    𝔼 z, atom π x z * atom π y z = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, h]
    simp_rw [← sq, atom_sq]
    rw [Finset.expect_const Finset.univ_nonempty]
  rw [ite_eq_right h]
  let e : Fin n → Signs I := fun t => (fun i => if (t, i) = y then 1 else 0, 0)
  have hx : atom π x e = 1 := by simp [atom, e, h]
  have hy : atom π y e = -1 := by simp [atom, e]
  apply neg_eq_self.mp
  rw [← Finset.expect_neg_distrib]
  refine Fintype.expect_equiv (Equiv.addRight e) _ _ fun z => ?_
  change _ = atom π x (z + e) * atom π y (z + e)
  rw [atom_add, atom_add, hx, hy]; ring

theorem expect_atom_sum_sq (s : Finset (Fin n × I)) :
    𝔼 z, (∑ x ∈ s, atom π x z) ^ 2 = (s.card : ℝ) := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.expect_sum_comm, expect_atom_mul]
  simp

theorem expect_partialPooled_sq (s : Finset I) :
    𝔼 z : Fin n → Signs I, partialPooled π s z ^ 2 =
      (n : ℝ) * s.card / Fintype.card I := by
  simp_rw [partialPooled, div_pow]
  rw [← Finset.expect_div, expect_atom_sum_sq, Real.sq_sqrt (by positivity)]
  simp

theorem expect_pooled_sq [Nonempty I] :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 = (n : ℝ) := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  simp_rw [← partialPooled_univ]
  rw [expect_partialPooled_sq, Finset.card_univ,
    mul_div_cancel_right₀ _ (by positivity)]

theorem expect_pooled_sq_le :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 ≤ (n : ℝ) := by
  cases isEmpty_or_nonempty I
  · simp_rw [← partialPooled_univ]
    rw [expect_partialPooled_sq]
    simp
  · exact (expect_pooled_sq π).le

end

theorem cap_bound {X : C.Ob} {x : X.Flag} {L : ℝ} (hx : InCap (-L) L x) :
    size x ≤ L * Real.sqrt X.rk := by
  have h := hx.shift L
  have n : 0 ≤ shift x L := by simpa using h.1
  have a := pair_mono_right n h.2
  rw [pair_self,pair_anchor,size_sq_shift,len_shift] at a
  have rt : rate X.Flag = X.rk := by rw [rate_F]; rfl
  rw [rt] at a
  have b := len_mono (hx.1.trans hx.2)
  rw [len_anchor,len_anchor,rt] at b
  apply le_of_sq_le_sq
  · rw [mul_pow, Real.sq_sqrt X.rk_nonneg]
    linarith
  · rcases X.rk_nonneg.eq_or_lt with e | e
    · rw [← e, Real.sqrt_zero,mul_zero]
    · exact mul_nonneg (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ X.rk * L) e)
        (Real.sqrt_nonneg _)

abbrev Part (i : ι) := Set.Iic (s.part i).full

def joinCut (U : ∀ i, Part s i) : Set.Iic s.total.full :=
  ⟨s.box (fun i => (U i).val), s.box_le_full _⟩

omit [C.Length] [C.Complete] in
theorem top_join : joinCut s (fun _ => ⊤) = ⊤ := Subtype.ext s.box_full

theorem join_pair (U V : ∀ i, Part s i) :
    pair (indic (joinCut s U)) (indic (joinCut s V)) =
      ∑ i, pair (indic (U i)) (indic (V i)) := by
  simp only [indic,pair_ind]
  change len (s.box (fun i => (U i).val) ⊓ s.box (fun i => (V i).val)) =
    ∑ i, len ((U i).val ⊓ (V i).val)
  rw [← s.box_inf]
  exact s.len_box (fun i => inf_le_left.trans (U i).property)

def levels (a : ι → ℝ) (t : ℝ) (i : ι) : Part s i :=
  cut (anchor (a i) : (s.part i).Flag) t

theorem cut_charge (a : ι → ℝ) (t : ℝ) :
    cut (chargeFlag s a) t = joinCut s (levels s a t) := by
  let g : ℝ → Set.Iic s.total.full := fun u => joinCut s (levels s a u)
  obtain ⟨l,hl⟩ := (Set.finite_range a).bddBelow
  obtain ⟨r,hr⟩ := (Set.finite_range a).bddAbove
  have hf : IsFil g := by
    refine isFil_bounded (X := s.total.Flag) g ?_ ?_ l r ?_ ?_
    · intro u v huv
      exact s.box_mono (U := fun i => (levels s a v i).val)
        (V := fun i => (levels s a u i).val)
        (fun i => (isFil_cut (anchor (a i) : (s.part i).Flag)).anti huv)
    · intro u
      have he : ∀ᶠ v in 𝓝[Set.Iic u] u, ∀ i, levels s a v i = levels s a u i := by
        apply eventually_all.mpr
        intro i
        by_cases h : u ≤ a i
        · filter_upwards [self_mem_nhdsWithin] with v hv
          simp only [levels,cut_anchor,ite_eq_left h,ite_eq_left ((show v ≤ u from hv).trans h)]
        · have hv : Set.Ioi (a i) ∈ 𝓝[Set.Iic u] u :=
            mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (lt_of_not_ge h))
          filter_upwards [hv] with v h'
          simp only [levels,cut_anchor,ite_eq_right h,ite_eq_right (not_le.mpr (show a i < v from h'))]
      exact (continuousWithinAt_const (b := g u)).congr_of_eventuallyEq
        (he.mono fun v hv => congrArg (joinCut s) (funext hv)) rfl
    · intro u hu
      apply Eq.trans _ (top_join s)
      apply congrArg (joinCut s)
      funext i
      simp only [levels,cut_anchor,ite_eq_left (hu.trans (hl (Set.mem_range_self i)))]
    · intro u hu
      have e : levels s a u = fun _ => ⊥ := by
        funext i
        simp only [levels,cut_anchor,ite_eq_right (not_le.mpr ((hr (Set.mem_range_self i)).trans_lt hu))]
      unfold g
      rw [e]
      exact Subtype.ext s.box_bot
  have eq : (fun u => s.total.full.bound (s.box fun i =>
      (anchor (a i) : (s.part i).Flag).atCut u)) = g := by
    funext u
    exact Subtype.ext (inf_eq_left.mpr (s.box_le_full _))
  unfold chargeFlag boxFlag Ob.ofCuts Cut.ofCuts
  rw [eq,cut_assemble (X := s.total.Flag) hf]

theorem pair_decomp (a : ι → ℝ) (y : s.total.Flag) (z : ∀ i, (s.part i).Flag)
    (h : ∀ U : ∀ i, Part s i, pair (indic (joinCut s U)) y =
      ∑ i, pair (indic (U i)) (z i)) :
    pair (chargeFlag s a) y = ∑ i, pair (anchor (a i)) (z i) := by
  let g (i : ι) := layer (fun U => pair (ind U) (z i)) (anchor (a i))
  have e : layer (fun U => pair (ind U) y) (chargeFlag s a) = fun t => ∑ i, g i t := by
    funext t
    have top := h (fun _ => ⊤)
    rw [top_join] at top
    simp only [g,layer,cut_charge]
    change pair (indic (joinCut s (levels s a t))) y - (if t ≤ 0 then pair (indic (⊤ : Set.Iic s.total.full)) y else 0) =
      ∑ i, (pair (indic (levels s a t i)) (z i) - if t ≤ 0 then pair (indic (⊤ : Part s i)) (z i) else 0)
    rw [h,top,Finset.sum_sub_distrib]
    by_cases ht : t ≤ 0 <;> simp [ht]
  rw [← integral_layer_pair,e,integral_finsetSum _ (f := g) (fun i _ => integrable_layer_pair _ _)]
  exact Finset.sum_congr rfl fun i _ => integral_layer_pair _ _

theorem charge_sq (a : ι → ℝ) :
    size (chargeFlag s a) ^ 2 = ∑ i, (s.part i).rk * (a i)^2 := by
  have e (U : ∀ i, Part s i) : pair (indic (joinCut s U)) (chargeFlag s a) =
      ∑ i, pair (indic (U i)) (anchor (a i)) := by
    rw [pair_comm,pair_decomp s a _ (fun i => indic (U i)) (fun V => join_pair s V U)]
    exact Finset.sum_congr rfl fun i _ => pair_comm _ _
  rw [← pair_self,pair_decomp s a _ (fun i => anchor (a i)) e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_self,size_sq_anchor,rate_F]
  rfl

theorem width_bound (x : s.total.Flag) (a : ι → ℝ) :
    width s x a ≤ 2 * size x * size (chargeFlag s a) := by
  have e : size (chargeFlag s (-a)) = size (chargeFlag s a) := by
    apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    simp only [charge_sq,Pi.neg_apply,neg_sq]
  have u := (abs_le.mp (abs_pair_le x (chargeFlag s a))).1
  have v := (abs_le.mp (abs_pair_le x (chargeFlag s (-a)))).1
  rw [e] at v
  unfold width
  linarith

variable {J : Type} [Fintype J]
theorem expected_sq (a : J → ι → ℝ) {B : ℝ} (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (chargeFlag s (a j)) ^ 2 ≤ s.total.rk * B := by
  simp_rw [charge_sq, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [s.rk_total, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (s.part i).rk_nonneg

theorem expected [Nonempty J] (a : J → ι → ℝ) {B : ℝ} (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (chargeFlag s (a j)) ≤ Real.sqrt s.total.rk * Real.sqrt B := by
  rw [← Real.sqrt_mul s.total.rk_nonneg]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (expected_sq s a h)
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => size (chargeFlag s (a j))) (fun _ => 1)

theorem expected_width [Nonempty J] {x : s.total.Flag} {L : ℝ}
    (hx : InCap (-L) L x) (a : J → ι → ℝ) {B : ℝ} (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, width s x (a j) ≤ 2 * L * Real.sqrt B * s.total.rk := by
  calc
    _ ≤ 𝔼 j, 2 * size x * size (chargeFlag s (a j)) :=
      Finset.expect_le_expect fun j _ => width_bound s x (a j)
    _ ≤ 2 * (L * Real.sqrt s.total.rk) * (Real.sqrt s.total.rk * Real.sqrt B) := by
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (cap_bound hx) (by norm_num))
        (expected s a h) (mul_nonneg (by norm_num) (size_nonneg _)) (by positivity)
    _ = _ := by
      linear_combination 2 * L * Real.sqrt B * Real.sq_sqrt s.total.rk_nonneg

end P14Width

theorem Conjectures.Bsd.ClosureP14PooledWidthLe : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] [C.Complete] (ι I : Type) [Finite ι] [Fintype I] [DecidableEq I] (P : Conjectures.Bsd.SeedC10C13b.PermObj C ι I) (L : ℝ) (n : ℕ), Conjectures.Bsd.SeedC03.HeckeWeil.AR.InCap (-L) L P.F → P.pooledWidth n ≤ 2 * L * Real.sqrt (n : ℝ) * P.X.total.rk) := by
  intro C lenC compC ι I finι finI dec P L n h
  letI := Fintype.ofFinite ι
  exact P14Width.expected_width P.X h (fun z : Fin n → Signs I => fun i => pooled (P.π i) z)
    (B := (n : ℝ)) (fun i => P14Width.expect_pooled_sq_le (P.π i))
