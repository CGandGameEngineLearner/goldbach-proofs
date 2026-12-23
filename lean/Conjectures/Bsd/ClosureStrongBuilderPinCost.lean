import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Task L-bsd-closure-strong-builder-pin-cost.
A cut below the full cut of an object is the image of a mono inclusion (Sheet.Reg), so the
fields PP.map, PP.full, PP.comap, PP.bot, the charge law Arr.len_map_add and the rank field
Builder.rk give that g.cut keeps the length. The pressure of the one-point pen over Unit equals
the pressure of the same pen over Fin 1, and Builder.P_fin moves that pressure along g. -/

namespace ClosureStrongBuilderPinCostAux

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem len_cut_eq {C D : Conjectures.Bsd.SeedC03.Sheet}
    [Conjectures.Bsd.SeedC03.Sheet.Reg C] [Conjectures.Bsd.SeedC03.Sheet.Length C]
    [Conjectures.Bsd.SeedC03.Sheet.Length D]
    (g : Conjectures.Bsd.SeedC03.Sheet.Map C D)
    [Conjectures.Bsd.SeedC03.Sheet.Map.Total g] [Conjectures.Bsd.SeedC03.Sheet.Map.PP g]
    (hrk : ∀ X : C.Ob, (g.ob X).rk = X.rk) (O : C.Ob) (X : C.Cut) (hX : X ≤ O.full) :
    len (g.cut X) = len X := by
  have hdom : ∀ Y, g.Dom Y := Conjectures.Bsd.SeedC03.Sheet.Map.Total.all
  have him : (Conjectures.Bsd.SeedC03.Sheet.Reg.incl O X hX).im = X :=
    Conjectures.Bsd.SeedC03.Sheet.Reg.incl_im O X hX
  have hmono : (Conjectures.Bsd.SeedC03.Sheet.Reg.incl O X hX).ker = ⊥ :=
    Conjectures.Bsd.SeedC03.Sheet.Reg.incl_mono O X hX
  generalize Conjectures.Bsd.SeedC03.Sheet.Reg.incl O X hX = i at him hmono
  have h1 : len X = i.src.rk := by
    have h := Conjectures.Bsd.SeedC03.Sheet.Arr.len_map_add i (le_refl i.src.full)
    rw [hmono, inf_bot_eq, Conjectures.Bsd.SeedC03.Sheet.Cut.len_bot, add_zero] at h
    rw [← him]
    exact h
  have hcutim : g.cut X = (g.arr i).map (g.ob i.src).full := by
    have h : g.cut (i.map i.src.full) = (g.arr i).map (g.cut i.src.full) :=
      Conjectures.Bsd.SeedC03.Sheet.Map.PP.map (F := g) i i.src.full (hdom _) (hdom _) le_rfl
    have h2 : g.cut i.src.full = (g.ob i.src).full :=
      Conjectures.Bsd.SeedC03.Sheet.Map.PP.full (F := g) i.src (hdom _)
    rw [h2] at h
    rw [← him]
    exact h
  have hker : (g.arr i).ker = ⊥ := by
    have h : g.cut (i.comap ⊥) = (g.arr i).comap (g.cut ⊥) :=
      Conjectures.Bsd.SeedC03.Sheet.Map.PP.comap (F := g) i ⊥ (hdom _) (hdom _) bot_le
    have hb : g.cut ⊥ = ⊥ := Conjectures.Bsd.SeedC03.Sheet.Map.PP.bot (F := g)
    have h' : i.comap ⊥ = ⊥ := hmono
    rw [h', hb] at h
    exact h.symm
  have h2 : len ((g.arr i).map (g.ob i.src).full) = (g.ob i.src).rk := by
    have hle : (g.ob i.src).full ≤ (g.arr i).src.full := by rw [g.src_arr]
    have h := Conjectures.Bsd.SeedC03.Sheet.Arr.len_map_add (g.arr i) hle
    rw [hker, inf_bot_eq, Conjectures.Bsd.SeedC03.Sheet.Cut.len_bot, add_zero] at h
    exact h
  rw [hcutim, h2, hrk, h1]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem P_single_eq {L : Type*} [Min L] [Len L] (D : Conjectures.Bsd.SeedC03.Deg L ℝ)
    (w : ℝ) (x : L) (t : ℝ) :
    D.P (Conjectures.Bsd.SeedC03.Pens.single w x) t
      = D.P (⟨fun _ => w, fun _ => x⟩ : Conjectures.Bsd.SeedC03.Pens (Fin 1) L) t := by
  have hpen : D.penalize (Conjectures.Bsd.SeedC03.Pens.single w x)
      = D.penalize (⟨fun _ => w, fun _ => x⟩ : Conjectures.Bsd.SeedC03.Pens (Fin 1) L) := by
    unfold Conjectures.Bsd.SeedC03.Deg.penalize
    congr 1
  unfold Conjectures.Bsd.SeedC03.Deg.P
  rw [hpen]

end ClosureStrongBuilderPinCostAux

theorem Conjectures.Bsd.ClosureStrongBuilderPinCost : (∀ (W V : Conjectures.Bsd.SeedC03.Coh) [W.Strict] [V.Strict] (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict] (R : W.C.Ob → V.C.Ob → Prop) (h : Conjectures.Bsd.SeedC03.Coh.Strong.Builder W V g R) (A : W.C.Ob) (B : V.C.Ob) (X : W.G.Cut) (t s : ℝ), R A B → X ≤ (W.η.ob A).full → 0 ≤ t + s → (V.D B).pinCost (g.cut X) t s = (W.D A).pinCost X t s) := by
  intro W V _ _ g _ _ _ _ R h A B X t s hR hX hts
  have hlen : Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (g.cut X)
      = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X :=
    ClosureStrongBuilderPinCostAux.len_cut_eq g h.rk (W.η.ob A) X hX
  have hP : (V.D B).P (⟨fun _ => t + s, fun _ => g.cut X⟩ :
        Conjectures.Bsd.SeedC03.Pens (Fin 1) V.G.Cut) t
      = (W.D A).P (⟨fun _ => t + s, fun _ => X⟩ :
        Conjectures.Bsd.SeedC03.Pens (Fin 1) W.G.Cut) t :=
    h.P_fin hR (n := 1)
      (⟨fun _ => t + s, fun _ => X⟩ : Conjectures.Bsd.SeedC03.Pens (Fin 1) W.G.Cut) t
      (fun _ => hts) (fun _ => hX)
  unfold Conjectures.Bsd.SeedC03.Deg.pinCost
  rw [hlen, ClosureStrongBuilderPinCostAux.P_single_eq,
    ClosureStrongBuilderPinCostAux.P_single_eq, hP]
