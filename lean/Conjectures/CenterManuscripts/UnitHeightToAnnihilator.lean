import Mathlib

open Polynomial

namespace UnitAnn

def cap (n : ℕ) := n + 2^n * 3^(n*n)

theorem pexp (b : ℕ) : Primrec fun n : ℕ => b^n := by
  have aux : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2*b) :=
    .mk (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const b))
  exact ((Primrec.nat_rec (Primrec.const 1) aux).comp Primrec.id Primrec.id).of_eq
    (by intro n; change Nat.rec 1 (fun _ r => r*b) n = b^n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ← ih])

theorem prim : Primrec cap :=
  Primrec.nat_add.comp Primrec.id (Primrec.nat_mul.comp (pexp 2)
    ((pexp 3).comp (Primrec.nat_mul.comp Primrec.id Primrec.id)))

theorem height (n : ℕ) (f : Polynomial ℤ) (e) (he : e = f.natDegree) (hle : e ≤ n)
    (c : ℂ) (z : Fin e → ℂ)
    (h : f.map (Int.castRingHom ℂ) = C c * ∏ i, (X - C (z i)))
    (hz : ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ)*n)) (j : ℕ) :
    (f.coeff j).natAbs ≤ cap n := by
  let p := f.map (Int.castRingHom ℂ)
  have hp : p.natDegree ≤ n := natDegree_map_le.trans (he ▸ hle)
  have hc : p.natDegree.choose j ≤ 2^n :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hp)
  have hm : p.mahlerMeasure ≤ (3:ℝ)^(n*n) := by
    have prod (s : Finset (Fin e)) : (∏ i ∈ s, (X - C (z i))).mahlerMeasure =
        ∏ i ∈ s, max 1 ‖z i‖ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul,
          mahlerMeasure_X_sub_C, ih]
    unfold p
    rw [h,mahlerMeasure_mul,mahlerMeasure_const,prod]
    apply hz.trans
    calc
      _ ≤ Real.exp ((n:ℝ)*n) := Real.exp_le_exp.mpr (by gcongr)
      _ = Real.exp 1 ^ (n*n) := by rw [← Real.exp_nat_mul, mul_one, Nat.cast_mul]
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  have hb : ‖p.coeff j‖ ≤ (2:ℝ)^n * 3^(n*n) :=
    (norm_coeff_le_choose_mul_mahlerMeasure _ p).trans
      (mul_le_mul (by exact_mod_cast hc) hm (mahlerMeasure_nonneg _) (by positivity))
  have heq : ‖p.coeff j‖ = ((f.coeff j).natAbs : ℝ) := by
    simp [p,coeff_map,Complex.norm_intCast]
  rw [heq] at hb
  exact (show (f.coeff j).natAbs ≤ 2^n * 3^(n*n) by exact_mod_cast hb).trans
    (Nat.le_add_left _ _)

end UnitAnn

theorem Conjectures.CenterManuscripts.UnitHeightToAnnihilator : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧ e ≤ n ∧ ∃ (c : ℂ) (z : Fin e → ℂ), Polynomial.map (Int.castRingHom ℂ) f = Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * n); let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0; (∃ G : A × A →. ℕ, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ G (l,b), ∀ x : K, U x → U (1-x) → H x n) → (∃ B : A × A →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ B (l,b), ∀ x : K, U x → U (1-x) → roots x n)) := by
  classical
  intro A P pol valid val Z H roots
  rintro ⟨G,hG,hg⟩
  refine ⟨fun p => Part.map UnitAnn.cap (G p), hG.map
    (show Computable₂ (fun (_ : A × A) (n : ℕ) => UnitAnn.cap n) from
      .mk (UnitAnn.prim.to_comp.comp Computable.snd)), ?_⟩
  intro K fld nf a l b hl hn hi U
  obtain ⟨n,hm,hh⟩ := hg K a l b hl hn hi
  refine ⟨UnitAnn.cap n,(Part.mem_map_iff _).mpr ⟨n,hm,rfl⟩,?_⟩
  intro x hx hy
  obtain ⟨f,hf,ha,e,he,hle,c,z,hz,hb⟩ := hh x hx hy
  exact ⟨f,hf,he ▸ hle.trans (Nat.le_add_right _ _),UnitAnn.height n f e he hle c z hz hb,ha⟩
