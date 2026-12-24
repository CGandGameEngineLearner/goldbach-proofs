import Conjectures.CenterManuscripts.FieldUnitEquation.U03Clear
import Conjectures.CenterManuscripts.UnitIntegralMultiple
import Conjectures.CenterManuscripts.UnitBoundFromAnnihilators
import Conjectures.CenterManuscripts.UnitSolutionsFromBound

/-
SPDX-License-Identifier: Apache-2.0
Effective unit solutions via lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Luke Sernau after Alpöge et al.
with Claude, Copyright 2026 Anthropic, PBC. The shared height and radical
results are used through the verified Merel and Serre modules.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The entry file contains the full Apache 2.0 license and notices.
-/

namespace EffectiveUnits

open FieldPowerCanonicalAux UnitBoxEnumerationAux

theorem discrCost_rec : Primrec discrCost := by
  have h := Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.id (α := ℕ)) (Primrec.const 1))
    Primrec.id
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (RootC.powP.comp Primrec.id (Primrec.const 4)))
    (Primrec.nat_add.comp (Primrec.nat_add.comp h Primrec.id) (Primrec.const 1))

theorem heightCost_rec : Primrec₂ heightCost := by
  have h : Primrec (fun z : ℕ × ℕ ↦ 3 * (z.2 + discrCost z.1)) :=
    Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_add.comp Primrec.snd (discrCost_rec.comp Primrec.fst))
  exact (Primrec.nat_add.comp h (Primrec.nat_mul.comp
    (RootC.powP.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
      (Primrec.const (4096 ^ 9)))
    (RootC.powP.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.fst)
      (Primrec.const (2 ^ 22))))).to₂

theorem capacity_rec : Primrec₂ capacity := by
  have c : Primrec (fun z : ℕ × ℕ ↦ coeffCost z.1 z.2) :=
    RootC.powP.comp (Primrec.const 3) (Primrec.nat_mul.comp Primrec.fst (Primrec.nat_add.comp
      (heightCost_rec.comp Primrec.fst Primrec.snd) (Primrec.const 1)))
  exact (Primrec.nat_add.comp Primrec.fst (Primrec.nat_mul.comp c
    (RootC.powP.comp c (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))).to₂

-- Search for a box already containing the input. A sum of its numerical
-- data witnesses termination. No arithmetic on rational codes is assumed.
theorem input_box : ∃ F : List ℚ →. ℕ, Partrec F ∧ ∀ l, ∃ n ∈ F l, Small n l := by
  classical
  have ex : PrimrecRel (fun w : List (List ℚ) ↦ fun x ↦ ∃ y ∈ w, y = x) :=
    PrimrecRel.exists_mem_list Primrec.eq
  let test (l : List ℚ) (n : ℕ) := decide (l ∈ enumBox n)
  have ct : Primrec₂ test := by
    have mem : PrimrecRel (fun w : List (List ℚ) ↦ fun x ↦ x ∈ w) :=
      ex.of_eq (by intro u v; simp)
    exact (mem.decide.comp (primrec_enumBox.comp Primrec.snd) Primrec.fst).to₂
  refine ⟨fun l ↦ Nat.rfind (fun n ↦ Part.some (test l n)), Partrec.rfind ct.to_comp.partrec₂, ?_⟩
  intro l
  let k := l.length + (l.map (fun q ↦ q.num.natAbs + q.den)).sum
  have inBox : test l k = true := by
    apply decide_eq_true
    apply (mem_enumBox_iff k l).mpr
    refine ⟨Nat.le_add_right _ _, ?_⟩
    intro q hq
    have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q : ℚ ↦ q.num.natAbs + q.den) hq)
    unfold k
    omega
  obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := test l) inBox
  have found : test l j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
  exact ⟨j, hj, (mem_enumBox_iff j l).mp (of_decide_eq_true found)⟩

private theorem bind_two {F : List ℚ →. ℕ} {G : (List ℚ × List ℚ) →. ℕ}
    {q : ℕ → ℕ → ℕ} (cf : Partrec F) (cg : Partrec G) (hq : Computable₂ q) :
    Partrec (fun z ↦ (G z).bind (fun m ↦ (F z.1).map fun n ↦ q n m)) := by
  have cc : Partrec (fun p : (List ℚ × List ℚ) × ℕ ↦ F p.1.1) :=
    cf.comp (Computable.fst.comp Computable.fst)
  have hc : Computable₂ (fun (p : (List ℚ × List ℚ) × ℕ) (n : ℕ) ↦ q n p.2) :=
    (hq.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  exact Partrec.bind (g := fun z m ↦ (F z.1).map fun n ↦ q n m) cg (Partrec.map cc hc).to₂

theorem bounded_program :
    ∃ B : List ℚ × List ℚ →. ℕ, Partrec B ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : List ℚ),
      Generator a l → Polynomial.aeval a (pol b) ≠ 0 →
      IsIntegral ℤ (Polynomial.aeval a (pol b)) →
      ∃ N ∈ B (l,b), ∀ x : K, Localized (Polynomial.aeval a (pol b)) x →
        Localized (Polynomial.aeval a (pol b)) (1-x) → HasEquation x N := by
  obtain ⟨F, cf, hf⟩ := input_box
  obtain ⟨G, cg, hg⟩ := Conjectures.CenterManuscripts.UnitIntegralMultiple
  refine ⟨fun z ↦ (G z).bind (fun m ↦ (F z.1).map fun n ↦ capacity n m), ?_, ?_⟩
  · exact bind_two cf cg capacity_rec.to_comp
  intro K fld nf a l b valid nonzero integral
  obtain ⟨m, hm, mp, hi⟩ := hg K a l b valid nonzero integral
  obtain ⟨n, hn, small⟩ := hf l
  exact ⟨capacity n m, Part.mem_bind_iff.mpr ⟨m, hm, (Part.mem_map_iff _).mpr ⟨n, hn, rfl⟩⟩,
    fun _ hx hy ↦ unit_equation valid small mp nonzero hi hx hy⟩

end EffectiveUnits
