
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel

/-! The rank-one Iwahori correspondence from matrices and finite chambers. -/


noncomputable section

namespace LFInfra.IwahoriSatake.RankOne

open Matrix Finset

abbrev G (O : Type*) [CommRing O] := GL (Fin 2) O

/-- The two affine charts reduced to [1:0] and [t:1]. -/
abbrev Line (k : Type*) := Option k

section Chambers

variable {O k : Type*} [CommRing O] [Field k] (ρ : O →+* k)

def pivot (g : G O) : k := ρ (g.val 1 0)

theorem pivot_mul (g h : G O) :
    pivot ρ (g * h) = pivot ρ g * ρ (h.val 0 0) + ρ (g.val 1 1) * pivot ρ h := by
  simp [pivot, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem pivot_one : pivot ρ 1 = 0 := by simp [pivot]

theorem pivot_inv (g : G O) (h : pivot ρ g = 0) : pivot ρ g⁻¹ = 0 := by
  have diag : ρ (g.val 1 1) * ρ (g⁻¹.val 1 1) = 1 := by
    have he := congrArg (fun a : G O => ρ (a.val 1 1)) (mul_inv_cancel g)
    change ρ (g.val 1 0) = 0 at h
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, map_add, map_mul, h, zero_mul, zero_add, map_one] at he
    exact he
  have hne : ρ (g.val 1 1) ≠ 0 := left_ne_zero_of_mul_eq_one diag
  have he := pivot_mul ρ g g⁻¹
  rw [mul_inv_cancel, pivot_one, h, zero_mul, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hne

/-- The inverse image of the upper triangular subgroup. For ρ = id this is B(k). -/
def iwahori : Subgroup (G O) where
  carrier := {g | pivot ρ g = 0}
  one_mem' := pivot_one ρ
  mul_mem' := by
    intro a b ha hb
    change pivot ρ (a * b) = 0
    rw [pivot_mul, show pivot ρ a = 0 from ha, show pivot ρ b = 0 from hb]
    simp
  inv_mem' := fun {g} h => pivot_inv ρ g h

theorem mem_iff (g : G O) : g ∈ iwahori ρ ↔ pivot ρ g = 0 := Iff.rfl

theorem reduction (g : G O) : g ∈ iwahori ρ ↔
    GeneralLinearGroup.map ρ g ∈ iwahori (RingHom.id k) := Iff.rfl

/-- n(t)s with s the permutation matrix. These lifts work over any base ring. -/
def cell (t : O) : G O where
  val := !![t, 1; 1, 0]
  inv := !![0, 1; 1, -t]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem pivot_cell (t : O) : pivot ρ (cell t) = 1 := by simp [pivot, cell]

theorem pivot_cell_inv_mul (t : O) (g : G O) :
    pivot ρ ((cell t)⁻¹ * g) = ρ (g.val 0 0) - ρ t * pivot ρ g := by
  rw [pivot_mul]
  change ρ 1 * ρ (g.val 0 0) + ρ (-t) * pivot ρ g = _
  rw [map_one, one_mul, map_neg, neg_mul, sub_eq_add_neg]

theorem cell_coset (t u : O) :
    (QuotientGroup.mk (cell t) : G O ⧸ iwahori ρ) = QuotientGroup.mk (cell u) ↔
      ρ t = ρ u := by
  rw [QuotientGroup.eq, mem_iff, pivot_cell_inv_mul, pivot_cell, mul_one, sub_eq_zero]
  exact eq_comm

def representative (onto : Function.Surjective ρ) : Line k → G O
  | none => 1
  | some x => cell (Function.surjInv onto x)

theorem representative_inj (onto : Function.Surjective ρ) :
    Function.Injective (fun p => (QuotientGroup.mk (representative ρ onto p) :
      G O ⧸ iwahori ρ)) := by
  have h (t : O) : (QuotientGroup.mk (1 : G O) : G O ⧸ iwahori ρ) ≠
      QuotientGroup.mk (cell t) := by
    rw [Ne, QuotientGroup.eq, inv_one, one_mul, mem_iff, pivot_cell]
    exact one_ne_zero
  rintro (_ | x) (_ | y) he
  · rfl
  · exact (h _ he).elim
  · exact (h _ he.symm).elim
  · have hx := (cell_coset ρ (Function.surjInv onto x) (Function.surjInv onto y)).mp he
    rw [Function.surjInv_eq onto, Function.surjInv_eq onto] at hx
    exact congrArg some hx

theorem cell_cover (onto : Function.Surjective ρ) (g : G O) (hg : g ∉ iwahori ρ) :
    ∃ x : k, (cell (Function.surjInv onto x))⁻¹ * g ∈ iwahori ρ := by
  refine ⟨ρ (g.val 0 0) / pivot ρ g, ?_⟩
  rw [mem_iff, pivot_cell_inv_mul, Function.surjInv_eq onto, div_mul_cancel₀ _ hg, sub_self]

def chambers (onto : Function.Surjective ρ) : Line k ≃ (G O ⧸ iwahori ρ) :=
  Equiv.ofBijective (fun p => QuotientGroup.mk (representative ρ onto p))
    ⟨representative_inj ρ onto, by
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      by_cases hg : g ∈ iwahori ρ
      · refine ⟨none, QuotientGroup.eq.mpr ?_⟩
        simpa [representative] using hg
      · obtain ⟨x, hx⟩ := cell_cover ρ onto g hg
        exact ⟨some x, QuotientGroup.eq.mpr hx⟩⟩

def borelChambers (K : Type*) [Field K] :
    Line K ≃ (G K ⧸ iwahori (RingHom.id K)) :=
  chambers _ (fun x => ⟨x, rfl⟩)

def residueChambers (A : Type*) [CommRing A] [IsLocalRing A] :
    Line (IsLocalRing.ResidueField A) ≃ (G A ⧸ iwahori (IsLocalRing.residue A)) :=
  chambers _ IsLocalRing.residue_surjective

/-- The nonidentity double coset consists exactly of matrices with nonzero
reduced lower-left entry. -/
theorem big_cell (onto : Function.Surjective ρ) (g : G O) :
    g ∈ DoubleCoset.doubleCoset (cell 0) (iwahori ρ) (iwahori ρ) ↔ g ∉ iwahori ρ := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a ∈ iwahori ρ at ha
    change b ∈ iwahori ρ at hb
    rw [(iwahori ρ).mul_mem_cancel_right hb, (iwahori ρ).mul_mem_cancel_left ha,
      mem_iff, pivot_cell]
    exact one_ne_zero
  · intro h
    obtain ⟨x, hx⟩ := cell_cover ρ onto g h
    let t := Function.surjInv onto x
    refine ⟨cell t * (cell 0)⁻¹, ?_, (cell t)⁻¹ * g, hx, ?_⟩
    · change cell t * (cell 0)⁻¹ ∈ iwahori ρ
      rw [mem_iff, pivot_mul, pivot_cell]
      change (1 : k) * ρ 0 + ρ 0 * pivot ρ (cell 0)⁻¹ = 0
      simp
    · rw [inv_mul_cancel_right, mul_inv_cancel_left]

theorem adjacent_iff (onto : Function.Surjective ρ) (g h : G O) :
    g⁻¹ * h ∈ DoubleCoset.doubleCoset (cell 0) (iwahori ρ) (iwahori ρ) ↔
      (QuotientGroup.mk g : G O ⧸ iwahori ρ) ≠ QuotientGroup.mk h := by
  rw [big_cell ρ onto, Ne, QuotientGroup.eq]

end Chambers

section Adjacency

open scoped Classical
variable {k R : Type*} [Fintype k] [Ring R]

def neighbors (p : Line k) := univ.erase p

theorem line_card : Fintype.card (Line k) = Fintype.card k + 1 := Fintype.card_option

theorem neighbor_count (p : Line k) : (neighbors p).card = Fintype.card k := by
  rw [neighbors, card_erase_of_mem (mem_univ _), card_univ, line_card, Nat.add_sub_cancel]

/-- The unnormalised right-coset sum, one summand per adjacent chamber. -/
def T : Module.End R (Line k → R) where
  toFun f p := ∑ t ∈ neighbors p, f t
  map_add' f g := by
    funext p
    exact sum_add_distrib
  map_smul' r f := by
    funext p
    exact (Finset.smul_sum (r := r) (f := f) (s := neighbors p)).symm

theorem T_apply (f : Line k → R) (p : Line k) :
    T f p = ∑ t ∈ neighbors p, f t := rfl

theorem neighbors_doubleCoset {O : Type*} [CommRing O] [Field k]
    (ρ : O →+* k) (onto : Function.Surjective ρ) (g : G O) :
    neighbors ((chambers ρ onto).symm (QuotientGroup.mk g)) =
      univ.filter (fun t => g⁻¹ * representative ρ onto t ∈
        DoubleCoset.doubleCoset (cell 0) (iwahori ρ) (iwahori ρ)) := by
  ext t
  simp only [neighbors, mem_erase, mem_filter, mem_univ, and_true, true_and,
    adjacent_iff ρ onto, Ne, Equiv.eq_symm_apply]
  exact not_congr (eq_comm (a := chambers ρ onto t))

theorem T_doubleCoset {O : Type*} [CommRing O] [Field k]
    (ρ : O →+* k) (onto : Function.Surjective ρ) (g : G O) (f : Line k → R) :
    T f ((chambers ρ onto).symm (QuotientGroup.mk g)) =
      ∑ t with g⁻¹ * representative ρ onto t ∈
        DoubleCoset.doubleCoset (cell 0) (iwahori ρ) (iwahori ρ), f t := by
  rw [T_apply, neighbors_doubleCoset]

theorem T_add (f : Line k → R) (p : Line k) : T f p + f p = ∑ t, f t :=
  sum_erase_add univ f (mem_univ p)

theorem two_steps (f : Line k → R) (p : Line k) :
    T (T f) p + T f p = (Fintype.card k : R) * (T f p + f p) := by
  calc
    _ = ∑ t ∈ neighbors p, (T f t + f t) := sum_add_distrib.symm
    _ = ∑ _ ∈ neighbors p, ∑ t, f t := sum_congr rfl (fun t _ => T_add f t)
    _ = _ := by rw [sum_const, neighbor_count, nsmul_eq_mul, T_add]

theorem quadratic (f : Line k → R) (p : Line k) :
    T (T f) p = ((Fintype.card k : R) - 1) * T f p + (Fintype.card k : R) * f p := by
  rw [eq_sub_of_add_eq (two_steps f p)]
  rw [mul_add, sub_mul, one_mul]
  abel

theorem quadratic_end (K A : Type*) [Fintype K] [CommRing A] :
    (T : Module.End A (Line K → A)) ^ 2 =
      ((Fintype.card K : A) - 1) • T + (Fintype.card K : A) • 1 := by
  rw [pow_two]
  apply LinearMap.ext
  intro f
  funext p
  exact quadratic f p

/-- Right multiplication gives an R-linear formula even for noncommutative R. -/
def inverse (h : IsUnit (Fintype.card k : R)) : Module.End R (Line k → R) where
  toFun f p := (T f p + f p) * ↑h.unit⁻¹ - f p
  map_add' f g := by
    funext p
    simp only [map_add, Pi.add_apply, add_mul]
    abel
  map_smul' r f := by
    funext p
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub,
      mul_add, add_mul, mul_assoc]

variable (h : IsUnit (Fintype.card k : R))

theorem inverse_formula (f : Line k → R) (p : Line k) :
    inverse h f p = (↑h.unit⁻¹ : R) * T f p - (1 - ↑h.unit⁻¹) * f p := by
  have hc (x : R) : Commute (↑h.unit⁻¹ : R) x :=
    Commute.units_inv_left (show Commute (↑h.unit : R) x from Nat.cast_commute _ _)
  change (T f p + f p) * ↑h.unit⁻¹ - f p = _
  rw [← (hc _).eq, mul_add, sub_mul, one_mul]
  abel

theorem inverse_T : inverse h * T = 1 := by
  apply LinearMap.ext
  intro f
  funext p
  change (T (T f) p + T f p) * ↑h.unit⁻¹ - T f p = f p
  rw [two_steps, (Nat.cast_commute _ _).eq, mul_assoc, h.mul_val_inv, mul_one, add_sub_cancel_left]

theorem T_inverse : T * inverse h = 1 := by
  rw [← inverse_T h]
  apply LinearMap.ext
  intro f
  funext p
  change (∑ t ∈ neighbors p, ((T f t + f t) * ↑h.unit⁻¹ - f t)) =
    (T (T f) p + T f p) * ↑h.unit⁻¹ - T f p
  rw [sum_sub_distrib, ← sum_mul, sum_add_distrib]
  rfl

theorem invertible_T (hu : IsUnit (Fintype.card k : R)) :
    IsUnit (T : Module.End R (Line k → R)) :=
  ⟨⟨T, inverse hu, T_inverse hu, inverse_T hu⟩, rfl⟩

end Adjacency
end LFInfra.IwahoriSatake.RankOne
