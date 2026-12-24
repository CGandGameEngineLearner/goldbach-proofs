import Conjectures.TriangleLogSaving.Ks01.Wit

/- Both positive pairs certified in KS02 for erasure 85 are admissible
   here. A successful singleton has to distinguish both pairs. -/
namespace KSN
open Finset KAO

def Z0 : Finset ℕ := {4,8,10,13,15,17,21,23,25,28,30,31,32,42,44,49,57,58,59,71,86,
  90,92,95,96,98,101,103,104,110,111,113,123,124,126,127,129,133,136,137,138,139,
  147,149,152,154,155,158}

set_option maxRecDepth 4096 in
lemma excludeOther (x : ℕ) (hx : x ∈ Z0)
    (works : ∀ w v : ℕ → ℝ,
      ((∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card) →
      ((∀ i ∈ D, 0 ≤ v i) ∧ 3 ≤ (D.filter fun i => 0 < v i).card) →
      (∀ i ∈ (range 175).erase 85, sc w (r i)^2 = sc v (r i)^2) →
      sc w {x}^2 = sc v {x}^2 → ∀ i ∈ D, w i = v i) :
    x ∈ ({13,95,154} : Finset ℕ) := by
  have admissible (w : ℕ → ℝ) (hw : ∀ i ∈ D, 0 < w i) :
      (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card := by
    refine ⟨fun i hi => (hw i hi).le, ?_⟩
    rw [filter_true_of_mem hw]
    decide
  have separates (T : Finset ℕ)
      (h : T = {4,13,86,95,123,154} ∨ T = {10,13,15,92,95,96,152,154,155}) :
      x ∈ T := by
    obtain ⟨w,v,hw,hv,hne,hrows,hT⟩ :=
      KSW.witness Z0 T (by decide +kernel) Subset.rfl (Or.inr h)
    rw [← hT]
    exact mem_filter.mpr ⟨hx,fun e => hne (works w v (admissible w hw) (admissible v hv) hrows e)⟩
  have common : ({4,13,86,95,123,154} : Finset ℕ) ∩ {10,13,15,92,95,96,152,154,155} ⊆
      ({13,95,154} : Finset ℕ) := by decide
  exact common (mem_inter.mpr ⟨separates _ (Or.inl rfl),separates _ (Or.inr rfl)⟩)

end KSN
