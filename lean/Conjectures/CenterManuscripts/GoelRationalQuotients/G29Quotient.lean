import Conjectures.CenterManuscripts.GoelRationalQuotients.G28Extract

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
namespace SparseRat
variable {B n : ℕ} {f g : ℕ → ℚ} {s : List ℕ}

def modelSize (B : ℕ) := collectCost (approximationCost B)
def divisionSize (B : ℕ) := extracted (modelSize B) (normalBound (modelSize B))
def divideAt (B : ℕ) :=
  1 + errStart (collectCost B) + archCut B (modelSize B) +
    extractAt (modelSize B) (normalBound (modelSize B)) +
    uniqueAt (B + productCost B (divisionSize B))

theorem global_quotient (hf : Series B f) (hg : Series B g) (hs : ∀ p ∈ s, p ≤ B)
    (hn : divideAt B ≤ n) (hne : g n ≠ 0) (good : GoodDen s (f n / g n)) :
    ∃ v, Series (divisionSize B) v ∧ ∀ m, f m = g m * v m := by
  have h : g ≠ 0 := fun eq ↦ hne (congrFun eq n)
  have hstart : 1 ≤ n := by unfold divideAt at hn; omega
  have he : errStart (collectCost B) ≤ n := by unfold divideAt at hn; omega
  have h1 : archCut B (modelSize B) ≤ n := by unfold divideAt at hn; omega
  have h2 : extractAt (modelSize B) (normalBound (modelSize B)) ≤ n := by
    unfold divideAt at hn; omega
  have h3 : uniqueAt (B + productCost B (divisionSize B)) ≤ n := by
    unfold divideAt at hn; omega
  obtain ⟨u,hu,cl⟩ := hf.approx hg h
  obtain ⟨ι,_,a,b,⟨size,ca,cb,bp,val⟩,inj⟩ := hu.collect
  have err := cl n he hne
  rw [val n] at err
  obtain ⟨z,hz,rel,small⟩ := arch_relation size ca cb bp hs good h1
    (quotient_height hf hg hstart) err
  obtain ⟨v,hv,hvn⟩ := extract_series size cb bp inj hz rel small h2
  have vi : Series (divisionSize B) v := hv
  have equality : f n = g n * v n := by rw [← hvn, mul_div_cancel₀ _ hne]
  exact ⟨v,vi,fun m ↦ congrFun (hf.eq_of_value (hg.mul vi) h3 equality) m⟩
end SparseRat
