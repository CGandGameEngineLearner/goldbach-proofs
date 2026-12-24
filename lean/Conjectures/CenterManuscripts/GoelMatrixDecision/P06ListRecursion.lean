import Conjectures.CenterManuscripts.GoelMatrixDecision.P05Lists

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Primrec FieldSysCommon

variable {α : Type} [Primcodable α] {d i n : α → ℕ} {l v : α → List ℤ}

theorem sumInt_p (hl : Primrec l) : Primrec fun a ↦ (l a).sum := by
  simp only [List.sum_eq_foldr]
  apply Primrec.list_foldr (h := fun _ p ↦ p.1+p.2) hl (const 0)
  exact (primrec_int_add.comp (fst.comp snd) (snd.comp snd)).to₂

theorem mass_p (hl : Primrec l) : Primrec fun a ↦ mass (l a) :=
  Primrec.list_sum (Primrec.list_map hl (primrec_int_natAbs.comp snd).to₂)

theorem pad_p (hd : Primrec d) (hl : Primrec l) : Primrec fun a ↦ pad (d a) (l a) :=
  Primrec.list_map (list_range.comp hd) ((list_getD 0).comp (hl.comp fst) snd).to₂

theorem rowValue_p (hd : Primrec d) (hl : Primrec l) (hv : Primrec v) (hi : Primrec i) :
    Primrec fun a ↦ rowValue (d a) (l a) (v a) (i a) := by
  apply sumInt_p
  apply Primrec.list_map (list_range.comp hd)
  exact (primrec_int_mul.comp
    ((list_getD 0).comp (hl.comp fst)
      (nat_add.comp ((nat_mul.comp hi hd).comp fst) snd))
    ((list_getD 0).comp (hv.comp fst) snd)).to₂

theorem nextVec_p (hd : Primrec d) (hl : Primrec l) (hv : Primrec v) :
    Primrec fun a ↦ nextVec (d a) (l a) (v a) :=
  Primrec.list_map (list_range.comp hd)
    (rowValue_p (hd.comp fst) (hl.comp fst) (hv.comp fst) snd).to₂

theorem runVec_p (hd : Primrec d) (hl : Primrec l) (hv : Primrec v) (hn : Primrec n) :
    Primrec fun a ↦ runVec (d a) (l a) (v a) (n a) :=
  Primrec.nat_rec' hn (pad_p hd hv)
    (nextVec_p (hd.comp fst) (hl.comp fst) (snd.comp snd)).to₂

theorem height_p : Primrec inputHeight :=
  nat_add.comp (nat_add.comp (nat_add.comp (mass_p (fst.comp snd)) (mass_p (fst.comp (snd.comp snd))))
    (mass_p (fst.comp (snd.comp (snd.comp snd))))) (mass_p (snd.comp (snd.comp (snd.comp snd))))

def cap (t : Input) := orbitBound t.1 (inputHeight t)
theorem cap_p : Primrec cap := p_orbitBound fst height_p
end OrbitMeet
