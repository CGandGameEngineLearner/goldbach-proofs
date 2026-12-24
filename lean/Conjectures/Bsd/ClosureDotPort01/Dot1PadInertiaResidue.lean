import Conjectures.Bsd.ClosureDotPort01.Dot1PadResidueOrder
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Pad_Transport

/- Adapted from OpenAI/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/ShaFiniteness/Pad/North.lean (Apache-2.0).
   Changes: use algebraic-polynomial residue lift instead of XL/North. -/
noncomputable section
namespace DOT1.S1PadInertia
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open IntermediateField
open scoped OAI.NumberTheory.RankCircuits

theorem residue_fixed_by_ur (p : Nat.Primes) [Fact p.val.Prime]
    (e : Pad p) (g : AutC)
    (hg : Fixes g (padQ e ⊔ IntermediateField.adjoin ℚ {z : ℂ |
      ∃ n : ℕ, ¬p.val ∣ n ∧ z ^ n = 1}))
    (z : ℂ) (ha : IsAlgebraic (Padic p.val) (e z)) (hi : ‖e z‖ ≤ 1) :
    ‖e (g z - z)‖ < 1 := by
  classical
  let B : Amb := IntermediateField.adjoin ℚ {w : ℂ |
    ∃ n : ℕ, ¬p.val ∣ n ∧ w ^ n = 1}
  let U : Amb := padQ e ⊔ B
  change Fixes g U at hg
  have hQ : Fixes g (padQ e) :=
    fun w hw => hg w ((show padQ e ≤ U from le_sup_left) hw)
  have strict (w : ℂ) (hw : w ∈ padAlg e) (hs : ‖e w‖ < 1) :
      ‖e (g w - w)‖ < 1 := by
    rw [map_sub, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [hQ.pad_norm hw, norm_neg, max_self]
    exact hs
  rcases lt_or_eq_of_le hi with hs | hu
  · exact strict z (mem_padAlg.mpr ha) hs
  have hx : e z ∈ PadicComplexInt p.val := by
    change (PadicComplex.valued p.val).v (e z) ≤ 1
    have hh : ‖e z‖ ≤ 1 := hu.le
    rw [PadicComplex.norm_eq_norm] at hh
    exact (Valued.toNormedField.norm_le_one_iff (x := e z)).mp hh
  let x : PadicComplexInt p.val := ⟨e z, hx⟩
  obtain ⟨n, hn, b, hb, hnear⟩ := DOT1.S1PadResidual.residueRootLift p.val x ha hu
  let v : ℂ := e.symm b
  have hev : e v = b := e.apply_symm_apply b
  have hv : v ^ n = 1 := by
    apply e.injective
    rw [map_pow, map_one, hev, hb]
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero _))
  have hvB : v ∈ B := IntermediateField.subset_adjoin _ _ ⟨n, hn, hv⟩
  have hg_v : g v = v := hg v ((show B ≤ U from le_sup_right) hvB)
  have hva : v ∈ padAlg e := by
    apply alg_le_padAlg e
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hnpos (by
      rw [hv]
      exact isAlgebraic_one))
  have hs' : ‖e (z - v)‖ < 1 := by
    rw [map_sub, hev]
    exact hnear
  have hs'' := strict (z - v) (sub_mem (mem_padAlg.mpr ha) hva) hs'
  have heq : g (z - v) - (z - v) = g z - z := by
    rw [map_sub, hg_v, sub_sub_sub_cancel_right]
  rw [heq] at hs''
  exact hs''

end DOT1.S1PadInertia
