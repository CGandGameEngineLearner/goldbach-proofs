import Mathlib
import Conjectures.CenterManuscripts.HilbertSingularDecision
import Conjectures.CenterManuscripts.PlaneHighDecision
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen
import Conjectures.CenterManuscripts.PlaneTableAssembly
import Conjectures.CenterManuscripts.PlaneRationalFactors
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction

theorem tables_of_genus_one_smooth : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum
  let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}
  let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))
  let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x, y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y
  let K := AlgebraicClosure ℚ
  let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)
  let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l
  let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0
  let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l)
  (∃ F : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec F ∧ ∀ l, one l → ∃ v ∈ F l, (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) →
  M →
  (∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l))) := by
  intro poly Z absq high K par one bad M hOne hM
  obtain ⟨bo, hbo, hbos⟩ :=
    Conjectures.CenterManuscripts.PlaneGenusOneTest
      Conjectures.CenterManuscripts.PlaneRationalityDecision
  obtain ⟨F, hFp, hFs⟩ := hOne
  obtain ⟨Mf, hMp, hMs⟩ := hM
  obtain ⟨hil, hhil, hhils⟩ := Conjectures.CenterManuscripts.HilbertSingularDecision
  obtain ⟨fh, hfh, hfhs⟩ := Conjectures.CenterManuscripts.PlaneHighDecision
  obtain ⟨g0, _, hg0s⟩ := Conjectures.CenterManuscripts.PlaneGenusZeroOpen
  have hAppend : Partrec₂ (fun (l : List (ℤ × ℕ × ℕ)) (v : List (ℚ × ℚ)) =>
      (hil l).map (fun w => v ++ w.2)) :=
    Partrec.map (hhil.comp Computable.fst)
      ((Computable.list_append.comp (Computable.snd.comp Computable.fst)
        (Computable.snd.comp Computable.snd)).to₂)
  have hSing : Partrec (fun l : List (ℤ × ℕ × ℕ) => (hil l).map (fun w => w.2)) :=
    Partrec.map hhil (Computable.snd.comp Computable.snd).to₂
  refine Conjectures.CenterManuscripts.PlaneTableAssembly
    Conjectures.CenterManuscripts.PlaneRationalFactors
    ⟨fun l => cond (bo l) ((F l).bind (fun v => (hil l).map (fun w => v ++ w.2)))
        (cond (fh l) (Mf l) ((hil l).map (fun w => w.2))),
      Partrec.cond hbo (Partrec.bind hFp hAppend) (Partrec.cond hfh hMp hSing),
      fun l hirr => ?_⟩
  obtain ⟨w, hw, hw1, _, hw3, hw4⟩ := hhils l hirr
  by_cases ho : one l
  · have h1 : bo l = true := (hbos l).mpr ho
    obtain ⟨v, hv, hv3, hv4⟩ := hFs l ho
    refine ⟨v ++ w.2, ?_, fun hfin u => ?_⟩
    · simp only [h1, Bool.cond_true]
      exact Part.mem_bind_iff.mpr ⟨v, hv, Part.mem_map _ hw⟩
    · rw [List.mem_append]
      constructor
      · rintro (h | h)
        · exact (hv3 u h).1
        · exact ((hw3 u).mp h).1
      · intro hu
        by_cases hbad : bad l u
        · exact Or.inr ((hw3 u).mpr hbad)
        · exact Or.inl (hv4 hfin u hu hbad)
  · have h1 : bo l = false := by
      cases hc : bo l with
      | false => rfl
      | true => exact absurd ((hbos l).mp hc) ho
    by_cases hh : high l
    · have h2 : fh l = true := (hfhs l).mpr hh
      obtain ⟨v, hv, _, hv2⟩ := hMs l hh
      refine ⟨v, ?_, fun _ u => hv2 u⟩
      simp only [h1, h2, Bool.cond_false, Bool.cond_true]
      exact hv
    · have h2 : fh l = false := by
        cases hc : fh l with
        | false => rfl
        | true => exact absurd ((hfhs l).mp hc) hh
      refine ⟨w.2, ?_, fun hfin u => ⟨fun h => ((hw3 u).mp h).1, fun hu => ?_⟩⟩
      · simp only [h1, h2, Bool.cond_false]
        exact Part.mem_map _ hw
      · by_cases ha : absq l
        · have hp : par l := by
            by_contra hp
            exact ho ⟨ha, hh, hp⟩
          obtain ⟨b, _, hb1, hb2⟩ := hg0s l ha hp
          have hbf : ¬ b = true := fun h => (hb2.mp h) hfin
          have hbad : bad l u := by
            by_contra hnb
            exact hbf (hb1.mpr ⟨u, hu, hnb⟩)
          exact (hw3 u).mpr hbad
        · have hwf : w.1 = false := by
            cases hc : w.1 with
            | false => rfl
            | true => exact absurd (hw1.mp hc) ha
          exact hw4 hwf u hu

end Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction
