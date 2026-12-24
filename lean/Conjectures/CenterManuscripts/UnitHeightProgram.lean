import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
-- FieldSysCommon supplies verified removal of trailing zero coefficients.
open FieldSysCommon

theorem Conjectures.CenterManuscripts.UnitHeightProgram : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧ e ≤ n ∧ ∃ (c : ℂ) (z : Fin e → ℂ), Polynomial.map (Int.castRingHom ℂ) f = Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * n); let W := fun {K : Type} [Field K] [NumberField K] (m : ℕ) (x : K) => x ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v (m : K) = 1 → v x = 1; let major := fun (K : Type) [Field K] [NumberField K] (r : ℕ) => 0 < r ∧ (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K ≤ r; let B := fun (d m r : ℕ) => let p := m^d; let s := d+p; let b := r*p; d*(16*d*s)^(2*(s+3))*p*(1+b)*b; (∀ (K : Type) [Field K] [NumberField K], ∀ m : ℕ, 0 < m → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∀ x : K, (U x ↔ W m x)) → (∃ f : A →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∃ r ∈ f l, major K r) → (∀ (K : Type) [Field K] [NumberField K], ∀ (m r : ℕ), 0 < m → major K r → ∀ x : K, W m x → W m (1-x) → Height.logHeight₁ x ≤ (B (Module.finrank ℚ K) m r : ℝ)) → (∀ (K : Type) [Field K] [NumberField K], ∀ (x : K) (n : ℕ), Module.finrank ℚ K ≤ n → Height.logHeight₁ x ≤ (n : ℝ) → H x (2*n)) → (∃ G : A × ℕ →. ℕ, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ m : ℕ, 0 < m → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∃ n ∈ G (l,m), ∀ x : K, U x → U (1-x) → H x n)) := by
  intro A P po valid value Z H W major B crit h height mahler
  obtain ⟨f,cf,sf⟩ := h
  let deg (l : A) := (dropZeros l).length - 1
  have cd : Computable deg := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp dropZerosC) (Computable.const 1)
  let D := ℕ × ℕ × ℕ
  let prog (t : D) := 2*(t.1+B t.1 t.2.1 t.2.2)
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have prim : Primrec prog := by
    have d : Primrec (fun t : D => t.1) := Primrec.fst
    have r : Primrec (fun t : D => t.2.2) := Primrec.snd.comp Primrec.snd
    have p := hp.comp (Primrec.fst.comp Primrec.snd) d
    have s := Primrec.nat_add.comp d p
    have b := Primrec.nat_mul.comp r p
    have a := Primrec.nat_add
    have m := Primrec.nat_mul
    have scale := hp.comp (m.comp (m.comp (Primrec.const 16) d) s)
      (m.comp (Primrec.const 2) (a.comp s (Primrec.const 3)))
    exact m.comp (Primrec.const 2) (a.comp d
      (m.comp (m.comp (m.comp (m.comp d scale) p) (a.comp (Primrec.const 1) b)) b))
  have cv : Computable₂ (fun t : A × ℕ => fun r => prog (deg t.1,t.2,r)) :=
    (prim.to_comp.comp ((cd.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
  refine ⟨_,(cf.comp Computable.fst).map cv,?_⟩
  intro K _ _ a l hl m hm U
  obtain ⟨r,hr,mr⟩ := sf K a l hl
  have nz : pol l ≠ 0 := by rw [← show minpoly ℚ a = pol l from hl.1];exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have rank : deg l = Module.finrank ℚ K := by
    unfold deg
    rw [dropZeros_length nz,Nat.add_sub_cancel,← show minpoly ℚ a = pol l from hl.1]
    apply (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp
    apply top_unique
    have le : Algebra.adjoin ℚ ({a} : Set K) ≤
        (IntermediateField.adjoin ℚ ({a} : Set K)).toSubalgebra :=
      Algebra.adjoin_le (fun _ hx => IntermediateField.subset_adjoin ℚ _ hx)
    rw [hl.2] at le
    exact fun x hx => le hx
  refine ⟨_,Part.mem_map (fun u => prog (deg l,m,u)) hr,?_⟩
  intro x hx hy
  change H x (2*(deg l + B (deg l) m r))
  rw [rank]
  apply mahler K x _ (Nat.le_add_right _ _)
  exact (height K m r hm mr x ((crit K m hm x).mp hx) ((crit K m hm _).mp hy)).trans
    (by exact_mod_cast Nat.le_add_left (B (Module.finrank ℚ K) m r) (Module.finrank ℚ K))
