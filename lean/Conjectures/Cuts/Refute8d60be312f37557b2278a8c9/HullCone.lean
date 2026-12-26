import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.SmallHull

/-! The induced lattice, dilations and shifts form a BTCone and preserve
displacement measures, including their choice-based definition. -/

noncomputable section

namespace CastingBoundary.Hull

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {ι : Type} {X : Type*} [BTCone X] {g : ι → X}

instance : Axis (Carrier g) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := injective (by rw [val_shift, shift_zero])
  shift_shift x s t := injective (by rw [val_shift, val_shift, val_shift, shift_shift])
  len_zero := by rw [len_val', val_zero, len_zero]
  len_shift x s := by
    rw [len_val', val_shift, len_shift]
    rfl

instance : ShiftLat (Carrier g) where
  len_mono := fun _ _ h => len_mono (L := X) h
  len_val x y := by
    rw [len_val', val_inf, len_val' (x ⊔ y), val_sup, len_val]
    rfl
  shift_mono s := by
    intro x y h
    change val (shift x s) ≤ val (shift y s)
    rw [val_shift, val_shift]
    exact shift_mono s h
  monotone_shift x := by
    intro a b h
    change val (shift x a) ≤ val (shift x b)
    rw [val_shift, val_shift]
    exact monotone_shift (val x) h

instance : Cone (Carrier g) where
  dil_nonpos h x := injective (by rw [val_dil, val_zero, dil_nonpos h])
  dil_one x := injective (by rw [val_dil, dil_one])
  dil_mul h k x := injective (by rw [val_dil, val_dil, val_dil, dil_mul h k])
  dist_dil h x y := by
    rw [dist_val, val_dil, val_dil, dist_dil h]
    rfl
  dist_dil_self h k x := by
    rw [dist_val, val_dil, val_dil, dist_dil_self h k, size, size, dist_val x, val_zero]

instance : Axial (Carrier g) where
  dist_sq_shift x y s := by
    rw [dist_val, val_shift, dist_sq_shift]
    rfl

instance : WBT (Carrier g) where
  dist_sq_sort x y z w := by
    rw [dist_val, val_inf, val_inf, dist_val (x ⊔ y), val_sup, val_sup]
    exact dist_sq_sort (val x) (val y) (val z) (val w)

theorem val_anchor (g : ι → X) (s : ℝ) : val (anchor s : Carrier g) = anchor s := by
  rw [anchor, val_shift, val_zero, anchor]

instance : BT (Carrier g) where
  tight x := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let e : Set.Ioi (0 : ℝ) := ⟨ε, hε⟩
    let y := make g (.bounded (rep x) e)
    have hy : val y = (approx (val x) e).choose := by
      unfold y
      rw [val_make, eval]
      exact congrArg (fun t => (approx t e).choose) (val_rep x)
    obtain ⟨⟨a, b, ha, hb⟩, hdist⟩ := (approx (val x) e).choose_spec
    refine ⟨y, ⟨a, b, ?_, ?_⟩, ?_⟩
    · change val (anchor a : Carrier g) ≤ val y
      rwa [val_anchor, hy]
    · change val y ≤ val (anchor b : Carrier g)
      rwa [val_anchor, hy]
    · rw [dist_val, hy]
      exact hdist

instance : AxialCone (Carrier g) where

instance : WBTCone (Carrier g) where
  dil_mono s := by
    intro x y h
    change val (dil s x) ≤ val (dil s y)
    rw [val_dil, val_dil]
    exact dil_mono s h

instance : BTCone (Carrier g) where

theorem val_cadd (x y : Carrier g) : val (cadd x y) = cadd (val x) (val y) :=
  similarity_cadd (c := 1) (val_zero g) (fun a b => by rw [one_mul]; rfl) x y

theorem val_displ (x y : Carrier g) : displ x y = displ (val x) (val y) := by
  have h : call x y = call (val x) (val y) := by
    funext s
    unfold call gap
    rw [len_val' y, len_val' (y ⊓ shift x s), val_inf, val_shift]
  unfold displ
  rw [h]

end CastingBoundary.Hull
