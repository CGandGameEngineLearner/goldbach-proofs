import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

noncomputable section

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

namespace Farm06ClosureC07Stage

private theorem restrictedDiagonal (M : SeedEcTower.HMat ℕ) (s : Finset ℕ) (i : s) :
    (M.restr s).mat i i = M.mat i.val i.val := by
  rw [SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select,
    SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
  · rw [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply, ite_eq_left rfl,
      star_one, mul_one, SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
    · rw [SeedEcTower.QMat.select_apply, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [SeedEcTower.QMat.select_apply, ite_eq_right (Ne.symm hk), zero_mul]
  · intro k hk
    rw [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply,
      ite_eq_right (Ne.symm hk), star_zero, mul_zero]

/-- The rational-wall rank law is incompatible with a negative diagonal width:
`-diagId s` is a valid diagonal matrix with determinant `-s.card`, so its
packet rank is `-s.card`, contradicting nonnegativity. -/
private lemma false_of_wall {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {E : SeedEcTower.Curve} {q : PacketRF W P E} {s : Finset ℕ} (hs : s.Nonempty)
    (hw : PacketRFExt.wallIsRat q s 1) : False := by
  let A : SeedC03.HMat ℕ := -SeedC03.HMat.diagId s
  have hentry (i j : ℕ) : A.mat i j = -(if i ∈ s ∧ i = j then 1 else 0) := by
    simp only [A, SeedC03.HMat.mat_neg, SeedC03.HMat.mat_diagId,
      SeedC03.QMat.neg_apply, SeedC03.QMat.diagId_apply]
  have hsupp {i j : ℕ} (h : A.mat i j ≠ 0) : i ∈ s ∧ i = j := by
    by_contra hn
    exact h (by rw [hentry, ite_eq_right hn, neg_zero])
  have ha : (SeedC04.WallDom.axes s false).Valid A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact (hsupp hij).1
    · intro i j hij
      obtain ⟨hi, rfl⟩ := hsupp hij
      exact hi
    · intro i j
      change A.mat i j ∈ SeedC04.qRat
      rw [hentry]
      apply neg_mem
      split
      · exact one_mem _
      · exact zero_mem _
  have ht : hmatDetP A s = -(s.card : ℝ) := by
    rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype]
    calc
      _ = ∑ _i : s, (-1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [restrictedDiagonal, TowerUnified.hmatEquiv_mat, TowerUnified.qmatEquiv_apply]
        simp [A, SeedC03.QMat.diagId_apply, i.property]
      _ = -(s.card : ℝ) := by simp
  let _ : (R W P).Length := (rpack W P).length
  have hn := SeedC03.Sheet.Ob.rk_nonneg (q.X A)
  rw [hw.2.2 ha, ht, one_mul] at hn
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  linarith

private lemma axes_four : PhaseV.Axes ({4} : Finset ℕ) := by
  refine ⟨Finset.singleton_nonempty 4, ?_⟩
  intro i hi
  rw [Finset.mem_singleton.mp hi]

end Farm06ClosureC07Stage

open Farm06ClosureC07Stage

theorem Conjectures.Bsd.ClosureC07Stage : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.RadcomMegaC07C08.C07Stage) := by
  intro _
  constructor
  · intro T _ _ _ W _ _ _ _ _ _ P _ Y K h
    exfalso
    obtain ⟨q, _, hq, _⟩ := h.supply ({0} : Finset ℕ) (Finset.singleton_nonempty 0) (by
      intro i hi
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst i
      exact SeedEcTower.color_zero)
    exact false_of_wall (Finset.singleton_nonempty 0) hq.wall
  · intro T _ _ _ P W _ _ _ _ V _ _ _ _ G Y R K h _ f _ _
    exfalso
    obtain ⟨v, hv⟩ := h.primed axes_four
    exact false_of_wall (Finset.singleton_nonempty 4) hv.toValid.full.wall
