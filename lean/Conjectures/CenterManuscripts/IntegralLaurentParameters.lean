import Mathlib
import Conjectures.CenterManuscripts.LaurentOrbitSearch
import Conjectures.CenterManuscripts.LaurentOrbitDeletion
import Conjectures.CenterManuscripts.LaurentOrbitDifferences

/-!
# Proof of `L-center-manuscripts-integral-laurent-parameters`

Composes `LaurentOrbitSearch`, `LaurentOrbitDifferences`, and `LaurentOrbitDeletion`.
-/

theorem Conjectures.CenterManuscripts.IntegralLaurentParameters : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); ∃ f : A × B × List P × B × Option A →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,D,b), answer a {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s} r) := by
  classical
  intro A P pol valid val Z B T S R O ev answer
  obtain ⟨f, hf, hfs⟩ := Conjectures.CenterManuscripts.LaurentOrbitSearch
  obtain ⟨g, hg, hgs⟩ := Conjectures.CenterManuscripts.LaurentOrbitDeletion
  let h : A × B × List P × B × Option A →. (Option B × A) := fun t =>
    (f (t.1, t.2.1, t.2.2.1, t.2.2.2.2)).bind fun r => g (t.1, t.2.2.2.1, r)
  have ch : Partrec h :=
    Partrec.bind
      (hf.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))
      (hg.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))).pair
          Computable.snd)))
  refine ⟨h, ch, ?_⟩
  intro K _ _ a l hv s F D b σ hσ2 hb
  obtain ⟨r, hr_mem, hfin, hinf⟩ := hfs K a l hv s F b σ hσ2 hb
  let Y := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x, x⁻¹) p ∈ O a s}
  obtain ⟨z, hz_mem, hz_ans⟩ := hgs K a l hv D r Y hfin (fun hnone => by
    obtain ⟨hy_in, hinj, hseq, hU⟩ := hinf hnone
    refine ⟨hinj, fun n => ⟨(hseq n).1, (hseq n).2, fun p hp => ?_⟩⟩
    obtain ⟨U, hUok, hUev⟩ := hU p hp
    have hevn : ev a (val a r.2.1 * val a r.2.2 ^ n, (val a r.2.1 * val a r.2.2 ^ n)⁻¹) p =
        (U.map (fun t => t.1 * t.2 ^ n)).sum := hUev n
    dsimp only
    rw [hevn]
    refine Conjectures.CenterManuscripts.LaurentOrbitDifferences K (O a s) U hUok ?_ n
    have h0 : ev a (val a r.2.1 * val a r.2.2 ^ 0, (val a r.2.1 * val a r.2.2 ^ 0)⁻¹) p =
        (U.map (fun t => t.1 * t.2 ^ 0)).sum := hUev 0
    dsimp only
    simp only [pow_zero, mul_one] at h0 ⊢
    rw [← h0]
    exact hy_in.2.2 p hp)
  have hset : {x : K | x ∈ Y ∧ x ∉ D.map (val a)} =
      {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧
        ∀ p ∈ F, ev a (x, x⁻¹) p ∈ O a s} := by
    ext x; simp only [Y, Set.mem_ofPred_eq]; tauto
  rw [hset] at hz_ans
  exact ⟨z, Part.mem_bind_iff.mpr ⟨r, hr_mem, hz_mem⟩, hz_ans⟩
