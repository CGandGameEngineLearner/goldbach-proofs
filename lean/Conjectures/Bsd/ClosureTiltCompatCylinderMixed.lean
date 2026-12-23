import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2

theorem Conjectures.Bsd.ClosureTiltCompatCylinderMixed : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Metric] [W.TiltCompat] (A B : W.C.Ob) (X Y : W.G.Ob) (ι κ : Type) [Fintype ι] [Fintype κ], W.Bundle A → W.Bundle B → W.η.ob A = X → W.η.ob B = Y → ∀ (x : ι → X.Flag) (y : κ → Y.Flag), ((W.D (A * B)).tilt (Sum.elim (fun i => X.lFlag Y (x i)) (fun j => X.rFlag Y (y j)))).slope = ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) := by
  classical
  open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
    Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness in
    intro W _ _ A B X Y ι κ _ _ ha hb ea eb
    subst X
    subst Y
    intro x y
    have zeroCut (U : W.G.Ob) (t : ℝ) :
        F.atCut (0 : U.Flag) t = if t ≤ 0 then U.full else ⊥ := by
      rw [F.atCut,cut_zero]
      split <;> rfl
    have lz (U V : W.G.Ob) : U.lFlag V 0 = 0 := by
      refine Eq.trans ?_ (Cut.ofCuts_atCut (0 : (U * V).Flag))
      unfold Ob.lFlag Ob.ofCuts
      congr 1
      funext t
      rw [zeroCut,zeroCut, Rectangle.full_mul]
      split
      · rfl
      · exact Rectangle.bot_mul _
    have rz (U V : W.G.Ob) : U.rFlag V 0 = 0 := by
      refine Eq.trans ?_ (Cut.ofCuts_atCut (0 : (U * V).Flag))
      unfold Ob.rFlag Ob.ofCuts
      congr 1
      funext t
      rw [zeroCut,zeroCut, Rectangle.full_mul]
      split
      · rfl
      · exact Rectangle.mul_bot _
    let e := (Fintype.equivFin (ι ⊕ κ)).symm
    have ri (D : Deg W.G.Cut ℝ) (U : W.G.Ob) (z : ι ⊕ κ → U.Flag) :
        D.tilt (fun i => z (e i)) = D.tilt z := by
      unfold Deg.tilt
      apply congrArg D.plus
      funext Z
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    let X' := W.η.ob A
    let Y' := W.η.ob B
    let x' : ι ⊕ κ → X'.Flag := Sum.elim x (fun _ => 0)
    let y' : ι ⊕ κ → Y'.Flag := Sum.elim (fun _ => 0) y
    have px : (W.D A).tilt x' = (W.D A).tilt x := by
      unfold Deg.tilt
      apply congrArg (W.D A).plus
      funext Z
      simp [Fintype.sum_sum_type, x']
      rfl
    have py : (W.D B).tilt y' = (W.D B).tilt y := by
      unfold Deg.tilt
      apply congrArg (W.D B).plus
      funext Z
      simp [Fintype.sum_sum_type, y']
      rfl
    let z : ι ⊕ κ → (X' * Y').Flag :=
      Sum.elim (fun i => X'.lFlag Y' (x i)) (fun j => X'.rFlag Y' (y j))
    have mix (i : ι ⊕ κ) : X'.tensorFlag Y' (x' i) (y' i) = z i := by
      cases i <;> simp [x', y', z, Ob.tensorFlag, lz, rz]
    have hh := Coh.TiltCompat.mul ha hb (fun i => x' (e i)) (fun i => y' (e i))
    change ((W.D (A*B)).tilt (fun i => X'.tensorFlag Y' (x' (e i)) (y' (e i)))).slope =
      ((W.D A).tilt (fun i => x' (e i))).slope * ((W.D B).tilt (fun i => y' (e i))).slope at hh
    simp only [mix] at hh
    rw [ri _ _ z, ri _ _ x', ri _ _ y', px, py] at hh
    exact hh
