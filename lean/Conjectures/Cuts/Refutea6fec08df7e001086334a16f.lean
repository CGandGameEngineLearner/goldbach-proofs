import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Cuts.Refutea6fec08df7e001086334a16f.UpTheory
import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Cuts.Refutea6fec08df7e001086334a16f.DyadicSheet

/-!
Refutation of Conjectures.Bsd.LowerWaveEV1.OriPDClosureTheory (and hence the conjunction
for L-bsd-wavee-p347-orientation-synth-pdclosure).
OriPDClosureTheory omits FullScale C, requiring only Ab, Linear KB, Tensor, Rectangle,
Biexact, Length, and ProductLength. In the dyadic graded KB-vector-space Sheet D,
every object has dyadic rational rank (so no object has rank 1/3), while the sequence
seqObj i has rank (1 - (1/4)^i) / 3 converging to 1/3.
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified (HMatEquiv)
open Conjectures.Cuts.DyadicRefute

theorem Conjectures.Cuts.Refutea6fec08df7e001086334a16f : ¬ (Conjectures.Bsd.LowerWaveEV1.OriPDClosureTheory ∧ Conjectures.Bsd.LowerWaveEV1.OrientationSynthesisTheory ∧ Conjectures.Bsd.LowerWaveEV1.GlueOrientationFromAlignAndSynthesis) := by
  intro hAll
  let _ : Sheet.UPTheory := Conjectures.Cuts.Refutea6fec08df7e001086334a16f.upTheory
  obtain ⟨T, -, hL, -, -⟩ :=
    Conjectures.Bsd.ClosureP03TowerExistence.exists_tower Conjectures.Bsd.SeedEC.Curve.aux
  let _ := hL
  let F : ℕ → Conjectures.Bsd.TowerUnified.Pen T D := fun i =>
    { supp := ∅
      dom := Set.univ
      obj := fun _ => seqObj i
      map := fun _ _ _ => (seqObj i).zero (seqObj i)
      map_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  let G : Conjectures.Bsd.TowerUnified.Pen T D :=
    { supp := ∅
      dom := Set.univ
      obj := fun _ => D.zero
      map := fun _ _ _ => D.zero.zero D.zero
      map_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have hmul0 : ∀ i : ℕ, (seqObj i * D.zero).rk = 0 := by
    intro i
    rw [rk_D]
    apply Finset.sum_eq_zero
    intro k _
    exact absurd k.isLt (by change ¬ k.val < (seqObj i).down.dim * 0; simp)
  obtain ⟨A, -, hAp, -⟩ := hAll.1.realize (T := T) (C := D)
    (s := ∅) (t := ∅) (F := F) (G := G)
    (fun _ => rfl) rfl (Finset.disjoint_empty_left ∅)
    (fun _ => (1 / 3 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ _ => tendsto_rk_seqObj)
    (fun _ _ => by
      simp_rw [F, G, hmul0]
      exact tendsto_const_nhds)
  have h0_on : (0 : HMat ℕ).On ∅ := by
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> exact absurd rfl h
  exact rk_ne_one_third (A.obj (HMatEquiv ℕ 0)) (hAp 0 h0_on)
