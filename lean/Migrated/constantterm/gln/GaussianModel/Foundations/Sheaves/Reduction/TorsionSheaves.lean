-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Sheaves.Basic
import GaussianModel.Foundations.Sheaves.Reduction.Length

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Core L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {X Y : L.Sub ι}

theorem len_reduction (p : 0 ≤ V) (h : Bdl X) : len (sheaf X) ((ideal V).pow ι) = ddeg V * rk X := by
  rw [len_eq, height_inf_ideal p h, height_sheaf h]; ring

theorem lenAt_eq_len (p : 0 ≤ V) (f : Mat ι κ) (h : Bdl X) : lenAt V f X = len ((sheaf X).map f) ((ideal V).pow κ) := by
  have e {L : Lin} (X : L.Sub ι) : X.map (.pair (1 : Mat ι ι) f) = X.comap .fst ⊓ ker (f.comp .fst - .snd) :=
    le_antisymm (map_le_iff.2 fun x m => by simpa using m) fun x m => ⟨_, m.1, by simpa [sub_eq_zero, funext_iff] using m.2⟩
  have := height_inf_ideals (V := Sum.elim (fun _ : ι => 0) fun _ : κ => V) (by simp [p]) (Bdl.map (f := .pair (1 : Mat ι ι) f) h)
  rw [deg, ht_map_eq .fst h (by simp)] at this
  conv_lhs at this => rw [e, sheaf_inf (by in_class) (by in_class), sheaf_comap _ h, sheaf_ker, ← e, ← map_inf_comap,
    height_map_eq (fun x _ z => by simpa [funext_iff] using congrArg (Mat.app .fst) z), ideals_elim, comap_pair_prod]
  simp only [ideals_const, ideal_zero, pow_top, comap_top, top_inf_eq] at this
  rw [len_map, len_eq, this, height_sheaf h, lenAt, neg_sub, sub_sub_cancel_left]; congr 2; ext1 (_ | _) <;> simp

end GaussianFoundations.Sheaf
