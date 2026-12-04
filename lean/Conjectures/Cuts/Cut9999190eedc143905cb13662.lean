import Mathlib
import PEqualNP.Outside.L_goldbach_skirt_paired_annulus_kernel

set_option maxHeartbeats 2000000

namespace Conjectures.Cuts

open MeasureTheory

noncomputable def wrW (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k:ℝ) else 0

noncomputable def wrE (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

noncomputable def wrS (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ := Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*wrE ((k:ℝ)*t))

def wrQ (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2

noncomputable def wrArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ wrQ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (wrQ n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def wrF (n : ℕ) (t : ℝ) : ℂ := (wrS n wrW t)^2*wrE (-(n:ℝ)*t)

noncomputable def wrQ1 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

noncomputable def wrH (n : ℕ) : ℕ := 256 * wrQ1 n * wrQ n

noncomputable def wrWideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ wrQ1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (wrH n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def wrLowWideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ wrQ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (wrH n:ℝ)/((q:ℝ)*(n:ℝ))}

noncomputable def wrLowPart (n : ℕ) : Set ℝ := wrLowWideArcs n \ wrArcs n

noncomputable def wrRemainder (n : ℕ) : Set ℝ := (wrWideArcs n \ wrArcs n) \ wrLowPart n

noncomputable def wrInner (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ wrQ1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (wrQ n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}

noncomputable def wrJ (n : ℕ) (A : Set ℝ) : ℝ :=
  (intervalIntegral (fun t => A.indicator (wrF n) t) (0:ℝ) 1 MeasureTheory.volume).re

def wrFloor (A : ℕ → Set ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ wrJ n (A n)

lemma measurableSet_arcSet (A : ℕ) (c : ℕ → ℝ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ c q} := by
  have hEq : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ c q}
      = ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ | 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ c q} := by
    ext t
    constructor
    · rintro ⟨q, a, h⟩
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, h⟩⟩
    · intro h
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
      exact ⟨q, a, ha⟩
  rw [hEq]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  by_cases hp : (1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q)
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ c q} = {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ c q} := by
      ext t
      constructor
      · rintro ⟨_, _, _, _, h⟩; exact h
      · intro h; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h⟩
    rw [hset]
    exact measurableSet_le (by fun_prop) measurable_const
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ c q} = ∅ := by
      ext t
      constructor
      · rintro ⟨h1, h2, h3, h4, _⟩
        exact absurd ⟨h1, h2, h3, h4⟩ hp
      · intro h
        simp at h
    rw [hset]
    exact MeasurableSet.empty

lemma indicator_diff_eq {α : Type*} (A B : Set α) (g : α → ℂ) (x : α) :
    ((A \ B).indicator g) x = (A.indicator g) x - ((A ∩ B).indicator g) x := by
  by_cases hA : x ∈ A
  · by_cases hB : x ∈ B
    · have h1 : x ∉ A \ B := fun h => h.2 hB
      have h2 : x ∈ A ∩ B := ⟨hA, hB⟩
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem hA, Set.indicator_of_mem h2]
    · have h1 : x ∈ A \ B := ⟨hA, hB⟩
      have h2 : x ∉ A ∩ B := fun h => hB h.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem hA, Set.indicator_of_notMem h2]
  · have h1 : x ∉ A \ B := fun h => hA h.1
    have h2 : x ∉ A ∩ B := fun h => hA h.1
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, hA]

end Conjectures.Cuts
lemma cut_goldbach_main
    (h₁ : Conjectures.Cuts.wrFloor (fun n => Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n))
    (h₂ : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      Conjectures.Cuts.wrJ n ((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) ∩
        (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n)) ≤ e * (n:ℝ)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n \ inner n)) := by
  show Conjectures.Cuts.wrFloor (fun n => Conjectures.Cuts.wrRemainder n \ Conjectures.Cuts.wrInner n)
  intro e he
  obtain ⟨N₁, h1⟩ := h₁ (e/2) (by linarith)
  obtain ⟨N₂, h2⟩ := h₂ (e/2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have ha := h1 n (le_trans (le_max_left _ _) hn) hEven
  have hb := h2 n (le_trans (le_max_right _ _) hn) hEven
  have hset : Conjectures.Cuts.wrRemainder n \ Conjectures.Cuts.wrInner n
      = (Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) \
        (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n) := by
    ext t
    simp only [Conjectures.Cuts.wrRemainder, Conjectures.Cuts.wrLowPart, Set.mem_diff, Set.mem_union]
    tauto
  dsimp only
  rw [hset]
  have hcont : Continuous (Conjectures.Cuts.wrF n) := by
    unfold Conjectures.Cuts.wrF Conjectures.Cuts.wrS Conjectures.Cuts.wrE
    fun_prop
  have hInt (s : Set ℝ) (hms : MeasurableSet s) :
      IntervalIntegrable (fun t => s.indicator (Conjectures.Cuts.wrF n) t) MeasureTheory.volume 0 1 := by
    exact ⟨(hcont.intervalIntegrable 0 1).1.indicator hms,
      (hcont.intervalIntegrable 0 1).2.indicator hms⟩
  have hmsA : MeasurableSet (Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) :=
    (Conjectures.Cuts.measurableSet_arcSet (Conjectures.Cuts.wrQ1 n) (fun q => ((Conjectures.Cuts.wrH n : ℝ))/((q:ℝ)*(n:ℝ)))).diff
      (Conjectures.Cuts.measurableSet_arcSet (Conjectures.Cuts.wrQ n) (fun q => ((Conjectures.Cuts.wrQ n : ℝ))/((q:ℝ)*(n:ℝ))))
  have hmsL : MeasurableSet (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n) :=
    ((Conjectures.Cuts.measurableSet_arcSet (Conjectures.Cuts.wrQ n) (fun q => ((Conjectures.Cuts.wrH n : ℝ))/((q:ℝ)*(n:ℝ)))).diff
      (Conjectures.Cuts.measurableSet_arcSet (Conjectures.Cuts.wrQ n) (fun q => ((Conjectures.Cuts.wrQ n : ℝ))/((q:ℝ)*(n:ℝ))))).union
      (Conjectures.Cuts.measurableSet_arcSet (Conjectures.Cuts.wrQ1 n) (fun q => ((Conjectures.Cuts.wrQ n : ℝ) * (n:ℝ)^(1/6:ℝ))/((q:ℝ)*(n:ℝ))))
  have hIA := hInt _ hmsA
  have hIB := hInt _ (hmsA.inter hmsL)
  have hcongr : (∫ t in (0:ℝ)..1, (((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) \
        (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n)).indicator (Conjectures.Cuts.wrF n)) t)
      = ∫ t in (0:ℝ)..1, (((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n).indicator (Conjectures.Cuts.wrF n)) t)
        - ((((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) ∩
            (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n)).indicator (Conjectures.Cuts.wrF n)) t) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact Conjectures.Cuts.indicator_diff_eq _ _ _ t
  have hsplit : Conjectures.Cuts.wrJ n ((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) \
        (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n))
      = Conjectures.Cuts.wrJ n (Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n)
        - Conjectures.Cuts.wrJ n ((Conjectures.Cuts.wrWideArcs n \ Conjectures.Cuts.wrArcs n) ∩
            (Conjectures.Cuts.wrLowPart n ∪ Conjectures.Cuts.wrInner n)) := by
    simp only [Conjectures.Cuts.wrJ]
    rw [hcongr, intervalIntegral.integral_sub hIA hIB, Complex.sub_re]
  rw [hsplit]
  linarith
theorem Conjectures.Cuts.Cut9999190eedc143905cb13662
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => wideArcs n \ arcs n))
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      J n ((wideArcs n \ arcs n) ∩ (lowPart n ∪ inner n)) ≤ e * (n:ℝ)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n \ inner n)) :=
  cut_goldbach_main h₁ h₂
