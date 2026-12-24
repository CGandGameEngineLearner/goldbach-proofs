import Conjectures.CenterManuscripts.GoelRationalQuotients.G29Quotient
import Conjectures.CenterManuscripts.GoelRationalQuotients.G31Period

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

variable {B n : ℕ} {s : List ℕ} {f g : ℕ → ℚ}

def denCut (B : ℕ) := collectCost B + primeCut (collectCost B)

theorem Series.den_step (hf : Series B f) (hn : denCut B ≤ n) :
    GoodDen s (f n) ↔ GoodDen s (f (n+(collectCost B).factorial)) := by
  obtain ⟨ι,_,a,b,⟨size,ca,cb,bp,e⟩,inj⟩ := hf.collect
  have hyp (i : ℕ) (hi : n ≤ i) (h : GoodDen s (f i)) :
      GoodDen s (f n) ↔ GoodDen s (f (n+(collectCost B).factorial)) := by
    have l : primeCut (collectCost B) ≤ i := by unfold denCut at hn; omega
    have eq : a ⬝ᵥ b^i = f i := by rw [e]; rfl
    rw [← eq] at h
    have good := good_bases size ca cb bp inj l h
    rw [e,e]
    exact stable_difference (fun j ↦ (ca j).2) good (by unfold denCut at hn; omega)
  exact ⟨fun h ↦ (hyp n le_rfl h).mp h, fun h ↦ (hyp _ (Nat.le_add_right ..) h).mpr h⟩

def hit (s : List ℕ) (f g : ℕ → ℚ) (i : ℕ) := g i ≠ 0 ∧ GoodDen s (f i / g i)

def cutoff (B : ℕ) := divideAt B + uniqueAt B + denCut (divisionSize B)
def period (B : ℕ) := (collectCost (divisionSize B)).factorial

theorem quotient_step (hf : Series B f) (hg : Series B g) (hs : ∀ p ∈ s, p ≤ B)
    (hn : cutoff B ≤ n) : hit s f g n ↔ hit s f g (n + period B) := by
  have hyp (i : ℕ) (hi : n ≤ i) (h : hit s f g i) :
      hit s f g n ↔ hit s f g (n + period B) := by
    have gn : g ≠ 0 := fun e ↦ h.1 (congrFun e i)
    have h1 : divideAt B ≤ i := by unfold cutoff at hn; omega
    have h2 : uniqueAt B ≤ n := by unfold cutoff at hn; omega
    have h3 : denCut (divisionSize B) ≤ n := by unfold cutoff at hn; omega
    obtain ⟨v,hv,he⟩ := global_quotient hf hg hs h1 h.1 h.2
    have equiv (k : ℕ) (hk : n ≤ k) : hit s f g k ↔ GoodDen s (v k) := by
      have nz := hg.nonzero gn (h2.trans hk)
      rw [hit,he,mul_div_cancel_left₀ _ nz,and_iff_right nz]
    rw [equiv n le_rfl, equiv _ (Nat.le_add_right ..)]
    exact hv.den_step h3
  exact ⟨fun h ↦ (hyp n le_rfl h).mp h, fun h ↦ (hyp _ (Nat.le_add_right ..) h).mpr h⟩
end SparseRat
