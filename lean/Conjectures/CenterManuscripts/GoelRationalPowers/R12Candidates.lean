import Conjectures.CenterManuscripts.GoelRationalPowers.R11Extraction
import Conjectures.CenterManuscripts.GoelRationalQuotients.G37Eval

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

open RootC
variable {x : ℚ} {B d : ℕ} {f : ℕ → ℚ} {l : Terms}

theorem in_ratios (hx : Box B x) : x ∈ ratios B := by
  apply (ratios_iff _ _).mpr
  refine ⟨x.num,x.den,?_,?_,?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hx.1
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hx.2
  · rw [Int.cast_natCast,Rat.num_div_den]

def numCost (x : ℚ) := x.num.natAbs + x.den
def powerTest (d : ℕ) (x : ℚ) :=
  (ratios (3^numCost x)).any (fun y ↦ decide (x = y^d))

theorem powerTest_iff (hd : 0 < d) : powerTest d x = true ↔ ∃ y : ℚ, x = y^d := by
  simp only [powerTest,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,_,e⟩; exact ⟨y,e⟩
  · rintro ⟨y,e⟩
    have h : Box (numCost x) x := ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩
    exact ⟨y,in_ratios (of_height (root_height hd (e ▸ h.height))),e⟩

def posTest (x : ℚ) := decide ((x.num.natAbs:ℤ) = x.num ∧ x.num ≠ 0)
def positive (l : Terms) := ∀ p ∈ l, 0 < p.2
def allPos (l : Terms) := l.all (fun p ↦ posTest p.2)

theorem posTest_iff (x : ℚ) : posTest x = true ↔ 0 < x := by
  rw [posTest,decide_eq_true_eq,← Rat.num_pos]
  constructor
  · rintro ⟨h,k⟩
    omega
  · exact fun h ↦ ⟨Int.natAbs_of_nonneg h.le,h.ne'⟩

theorem allPos_iff : allPos l = true ↔ positive l := by
  simp only [positive,allPos,List.all_eq_true,posTest_iff]

theorem positive.series (hp : positive l) : Series (mass l) (seq l) := by
  refine ⟨Fin l.length,inferInstance,fun i ↦ (l.get i).1,fun i ↦ (l.get i).2,
    ?_,?_,?_,?_,seq_as_sum l⟩
  · rw [Fintype.card_fin]; exact Nat.le_add_right ..
  · exact fun i ↦ (term_box le_rfl (List.get_mem l i)).1
  · exact fun i ↦ (term_box le_rfl (List.get_mem l i)).2
  · exact fun i ↦ hp _ (List.get_mem l i)

def candidates (B : ℕ) := words ((ratios B).product (ratios B)) B

theorem has_candidate (hf : Series B f) :
    ∃ b ∈ candidates B, positive b ∧ ∀ n, f n = seq b n := by
  classical
  obtain ⟨ι,hι,a,b,sz,ha,hb,hp,he⟩ := hf
  let e := (Fintype.equivFin ι).symm
  let w := List.ofFn (fun i ↦ (a (e i),b (e i)))
  refine ⟨w, (words_iff _ _ _).mpr ⟨?_,?_⟩,?_,?_⟩
  · simpa only [w,List.length_ofFn] using sz
  · intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact List.mem_product.mpr ⟨in_ratios (ha _),in_ratios (hb _)⟩
  · intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact hp _
  · intro n
    rw [he,seq]
    simp only [w,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    exact (e.sum_comp (fun i ↦ a i * b i ^ n)).symm

end SparseRat.Power
