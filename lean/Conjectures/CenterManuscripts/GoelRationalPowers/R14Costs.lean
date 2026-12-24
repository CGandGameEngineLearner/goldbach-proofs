import Conjectures.CenterManuscripts.GoelRationalPowers.R13Algorithm

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

open Primrec

theorem p_powerCost {α : Type} [Primcodable α] {B k : α → ℕ}
    (hB : Primrec B) (hk : Primrec k) :
    Primrec (fun u ↦ powerCost (B u) (k u)) := by
  have h : Primrec₂ (fun a (p : ℕ × ℕ) ↦ productCost p.2 a) :=
    (product_p.comp (snd.comp snd) fst).to₂
  apply ((nat_rec (const 1) h).comp hB hk).of_eq
  intro u
  induction k u with
  | zero => rfl
  | succ n ih => simp [powerCost,ih]

theorem p_stepCost {α : Type} [Primcodable α] {B d H : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ stepCost (B u) (d u) (H u)) :=
  nat_add.comp hH (product_p.comp (nat_add.comp hB (p_powerCost hH hd))
    (RootC.powP.comp (const 3) hd))

theorem p_iterationCost {α : Type} [Primcodable α] {B d j : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) (hj : Primrec j) :
    Primrec (fun u ↦ iterationCost (B u) (d u) (j u)) := by
  have h : Primrec₂ (fun (a : ℕ × ℕ) (p : ℕ × ℕ) ↦ stepCost a.1 a.2 p.2) :=
    (p_stepCost (fst.comp fst) (snd.comp fst) (snd.comp snd)).to₂
  apply ((nat_rec (const 1) h).comp (hB.pair hd) hj).of_eq
  intro u
  induction j u with
  | zero => rfl
  | succ n ih => simp [iterationCost,ih]

theorem p_traceCost {α : Type} [Primcodable α] {r d H : α → ℕ}
    (hr : Primrec r) (hd : Primrec d) (hH : Primrec H) :
    Primrec (fun u ↦ traceCost (r u) (d u) (H u)) :=
  nat_mul.comp hr (nat_mul.comp hd (nat_add.comp hH (const 2)))

theorem p_discrBound {α : Type} [Primcodable α] {d B : α → ℕ}
    (hd : Primrec d) (hB : Primrec B) :
    Primrec (fun u ↦ discrBound (d u) (B u)) :=
  nat_mul.comp
    (nat_mul.comp (const 4) (RootC.powP.comp hd (const 4)))
    (nat_add.comp hB (const 1))

theorem p_fieldAt {α : Type} [Primcodable α] {r d H B U T : α → ℕ}
    (hr : Primrec r) (hd : Primrec d) (hH : Primrec H) (hB : Primrec B) (hU : Primrec U) (hT : Primrec T) :
    Primrec (fun u ↦ fieldAt (r u) (d u) (H u) (B u) (U u) (T u)) :=
  nat_mul.comp
    (const 2)
    (nat_mul.comp
      (p_subspaceThreshold hr (const 2) hd (nat_mul.comp (const 2) hT))
      (nat_add.comp
        (nat_add.comp (nat_add.comp (const 1) hH) (p_discrBound hd hB))
        (nat_mul.comp (const 2) (nat_mul.comp hU hU))))

theorem p_powAcc {α : Type} [Primcodable α] {d B : α → ℕ}
    (hd : Primrec d) (hB : Primrec B) :
    Primrec (fun u ↦ powAcc (d u) (B u)) :=
  RootC.powP.comp (const 3) (nat_mul.comp hd (nat_add.comp (p_quotientHeight hB) (const 1)))

theorem p_rootCost {α : Type} [Primcodable α] {B M : α → ℕ}
    (hB : Primrec B) (hM : Primrec M) :
    Primrec (fun u ↦ rootCost (B u) (M u)) :=
  nat_mul.comp (nat_add.comp hM (const 1)) (nat_add.comp hB hM)

theorem p_linkSize {α : Type} [Primcodable α] {B M d : α → ℕ}
    (hB : Primrec B) (hM : Primrec M) (hd : Primrec d) :
    Primrec (fun u ↦ linkSize (B u) (M u) (d u)) :=
  nat_add.comp
    (p_traceCost (nat_add.comp hM (const 1)) hd (p_rootCost hB hM))
    (p_traceCost
      (nat_add.comp hM (const 1))
      hd
      (p_relSize (nat_add.comp hM (const 1)) (p_rootCost hB hM)))

theorem p_linkAt {α : Type} [Primcodable α] {B M d : α → ℕ}
    (hB : Primrec B) (hM : Primrec M) (hd : Primrec d) :
    Primrec (fun u ↦ linkAt (B u) (M u) (d u)) :=
  p_fieldAt
    (nat_add.comp hM (const 1))
    hd
    (p_rootCost hB hM)
    hB
    (nat_add.comp hB hM)
    (p_vectorCost hB hM)

theorem p_scale {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ scale (B u) (d u)) :=
  nat_mul.comp (RootC.powP.comp (const 4) hd) hB

theorem p_termCost {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ termCost (B u) (d u)) :=
  product_p.comp
    hB
    (p_iterationCost
      (product_p.comp hB (RootC.powP.comp (const 3) hB))
      hd
      (p_prec (p_scale hB hd) (p_powAcc hd hB)))

theorem p_baseCost {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ baseCost (B u) (d u)) :=
  nat_add.comp
    (nat_add.comp hB (RootC.powP.comp (const 3) (nat_mul.comp hB (nat_mul.comp (const 2) hd))))
    (RootC.powP.comp
      (const 3)
      (nat_add.comp
        hB
        (RootC.powP.comp (const 3) (nat_mul.comp hB (nat_mul.comp (const 2) hd)))))

theorem p_rootModel {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ rootModel (B u) (d u)) :=
  p_collectCost (p_termCost hB hd)

theorem p_rootNormal {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ rootNormal (B u) (d u)) :=
  p_linkSize hB (p_rootModel hB hd) hd

theorem p_rootSize {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ rootSize (B u) (d u)) :=
  p_extracted (p_rootModel hB hd) (p_rootNormal hB hd)

theorem p_rootStart {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ rootStart (B u) (d u)) :=
  nat_add.comp
    (nat_add.comp
      (nat_add.comp (const 1) (p_errStart (p_scale hB hd)))
      (p_linkAt hB (p_rootModel hB hd) hd))
    (p_extractAt (p_rootModel hB hd) (p_rootNormal hB hd))

theorem p_rootCut {α : Type} [Primcodable α] {B d : α → ℕ}
    (hB : Primrec B) (hd : Primrec d) :
    Primrec (fun u ↦ rootCut (B u) (d u)) :=
  nat_add.comp
    (p_rootStart (p_collectCost hB) hd)
    (p_uniqueAt (nat_add.comp hB (p_powerCost (p_rootSize (p_collectCost hB) hd) hd)))
end SparseRat.Power
