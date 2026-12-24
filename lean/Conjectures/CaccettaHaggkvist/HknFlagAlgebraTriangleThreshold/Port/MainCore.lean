import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Extremal
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.LowerBound
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovAll
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeEval3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a

open HknPort.CH96a.CertData
open HknPort.CH96a.Coverage
open scoped BigOperators

 
theorem certSym_iso (m d : ℕ) {R₁ R₂ : Fin 6 → Fin 6 → Bool} (σ : Equiv.Perm (Fin 6))
    (hiso : ∀ u v : Fin 6, R₁ (σ u) (σ v) = R₂ u v) :
    certSym m d R₁ = certSym m d R₂ := by
  unfold certSym
  refine (Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun π => certRaw m d (fun u v => R₂ (π u) (π v)))
    (fun π => certRaw m d (fun u v => R₁ (π u) (π v))) fun π => ?_).symm
  have heq : (fun u v => R₂ (π u) (π v)) = (fun u v => R₁ ((σ * π) u) ((σ * π) v)) := by
    funext u v
    exact (hiso (π u) (π v)).symm
  rw [heq]; rfl


 
theorem exists_directed_triangle_of_F6_cert
    (hF6_neg : ∀ j : Fin 6583,
      ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
        (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true)
    (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u := by
  classical
  by_contra hno
  have h3 : ∀ u v w, E u v → E v w → ¬ E w u := fun u v w huv hvw hwu => hno ⟨u, v, w, huv, hvw, hwu⟩
  
  have hdegNat : ∀ v : Fin n, 16933 * n ≤ 50000 * (Finset.univ.filter (fun w => E v w)).card := by
    intro v
    have hset : ({w : Fin n | E v w} : Set (Fin n)) = ↑(Finset.univ.filter (fun w => E v w)) := by
      ext w; simp
    have hnc : {w : Fin n | E v w}.ncard = (Finset.univ.filter (fun w => E v w)).card := by
      rw [hset, Set.ncard_coe_finset]
    have hv := hdeg v
    rw [hnc] at hv
    have hr : (16933 : ℝ) * (n : ℝ) ≤ 50000 * ((Finset.univ.filter (fun w => E v w)).card : ℝ) := by
      linarith
    exact_mod_cast hr
  
  obtain ⟨X, _, _, m, d, E', _, hm_pos, hm_card, hratio, hE', h3', hreg, hext⟩ :=
    exists_extremal_out_regular n hn 16933 50000 (by omega) E hE h3 hdegNat
  
  have hraw_nn : 0 ≤ ∑ φ : Fin 6 → X, certRaw m d (pullback E' φ) :=
    sum_certRaw_nonneg m d hm_card E' hE' h3' hreg hext
  have hsym_nn : 0 ≤ ∑ φ : Fin 6 → X, certSym m d (pullback E' φ) :=
    sum_symmetrized_nonneg E' (certRaw m d) hraw_nn
  
  have hsym_neg : ∀ φ : Fin 6 → X, certSym m d (pullback E' φ) < 0 := by
    intro φ
    have hfree : IsC3Free (pullback E' φ) :=
      ⟨pullback_asymm E' hE' φ, pullback_c3free E' h3' φ⟩
    obtain ⟨j, σ, hiso⟩ := exists_iso_F6 (pullback E' φ) hfree
    have hiso' : ∀ u v : Fin 6, pullback E' φ (σ u) (σ v) = (BasisData.getF6 j.val).toRel u v := hiso
    rw [certSym_iso m d σ hiso']
    have hasymm_j : ∀ u v : Fin 6,
        (BasisData.getF6 j.val).edge u.val v.val = true →
        (BasisData.getF6 j.val).edge v.val u.val = false := by
      intro u v huv
      have h1 : pullback E' φ (σ u) (σ v) = true := (hiso' u v).trans huv
      have h2 := hfree.1 (σ u) (σ v) h1
      exact (hiso' v u).symm.trans h2
    have hc3_j : ∀ u v w : Fin 6,
        (BasisData.getF6 j.val).edge u.val v.val = true →
        (BasisData.getF6 j.val).edge v.val w.val = true →
        (BasisData.getF6 j.val).edge w.val u.val = false := by
      intro u v w huv hvw
      have h1 : pullback E' φ (σ u) (σ v) = true := (hiso' u v).trans huv
      have h2 : pullback E' φ (σ v) (σ w) = true := (hiso' v w).trans hvw
      have h3'' := hfree.2 (σ u) (σ v) (σ w) h1 h2
      exact (hiso' w u).symm.trans h3''
    obtain ⟨dw, hdw, hchk⟩ := hF6_neg j
    rw [certSym_eq_evalF6Graph m d (BasisData.getF6 j.val) hasymm_j hc3_j dw hdw]
    exact ABVal.affine_neg_of_check hchk hm_pos hratio
  
  have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (hm_card.symm ▸ hm_pos)
  obtain ⟨x0⟩ := hX_ne
  have huniv_ne : (Finset.univ : Finset (Fin 6 → X)).Nonempty :=
    ⟨fun _ => x0, Finset.mem_univ _⟩
  have hsum_neg : ∑ φ : Fin 6 → X, certSym m d (pullback E' φ) < 0 := by
    have hlt := Finset.sum_lt_sum_of_nonempty huniv_ne (fun φ _ => hsym_neg φ)
    simpa using hlt
  linarith

end HknPort.CH96a
