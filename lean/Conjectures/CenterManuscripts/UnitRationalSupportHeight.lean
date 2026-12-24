import Mathlib
import Conjectures.CenterManuscripts.FieldUnitEquation
import Conjectures.CenterManuscripts.UnitRelativeMahler

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §6, 53bd725dcc.
   We use @quietsmile's FieldUnitEquation (sub_b344fd77bae7ab87e906b04cf6fc90bf)
   for the generator box and effective absolute height estimate, and
   @reaxel's UnitRelativeMahler (sub_39b3e7aa890ebb26be39b56958d7a25f)
   for the passage to an integral polynomial.
   The absolute height formula comes from MerelAllDimensions.M017.
   These modules use Luke Sernau's abc-lean, after Alpöge et al. with Claude,
   https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
   Copyright 2026 Anthropic, PBC, Apache-2.0.
   We scale by the dimension bound and build the required program directly. -/

namespace SupportHeight25

lemma program (cap : ℕ → ℕ → ℕ) (hc : Primrec₂ cap)
    (f : List ℚ →. ℕ) (hf : Partrec f) :
    Partrec (fun z : List ℚ × ℕ => (f z.1).map (fun n => 2 * (n * (cap n z.2 + 1)))) := by
  have c : Primrec (fun z : (List ℚ × ℕ) × ℕ => cap z.2 z.1.2) :=
    hc.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have cp : Computable₂ (fun z : List ℚ × ℕ => fun n : ℕ => 2 * (n * (cap n z.2 + 1))) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.snd
      (Primrec.nat_add.comp c (Primrec.const 1)))).to₂.to_comp
  exact Partrec.map (hf.comp Computable.fst) cp

lemma scale {K : Type} [Field K] [NumberField K] (x : K) (n c : ℕ)
    (h : Module.finrank ℚ K ≤ n)
    (he : NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K)
    (hx : NumberField.absLogHeight₁ x ≤ c) :
    Module.finrank ℚ K ≤ n * (c + 1) ∧ Height.logHeight₁ x ≤ ((n * (c + 1) : ℕ) : ℝ) := by
  have hpos : (0:ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [he, div_le_iff₀ hpos] at hx
  refine ⟨h.trans (Nat.le_mul_of_pos_right n (Nat.succ_pos c)), hx.trans ?_⟩
  exact_mod_cast (show c * Module.finrank ℚ K ≤ n * (c+1) from by
    rw [Nat.mul_comm c]
    exact Nat.mul_le_mul h (Nat.le_succ c))

end SupportHeight25

theorem Conjectures.CenterManuscripts.UnitRationalSupportHeight : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ ∃ e : ℕ, e = f.natDegree ∧ e ≤ n ∧ ∃ (c : ℂ) (z : Fin e → ℂ), Polynomial.map (Int.castRingHom ℂ) f = Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (z i)) ∧ ‖c‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e : ℝ) * n); ∃ G : A × ℕ →. ℕ, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ m : ℕ, 0 < m → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∃ n ∈ G (l,m), ∀ x : K, U x → U (1-x) → H x n) := by
  classical
  intro A P pol valid val Z H
  obtain ⟨F,hF,box⟩ := EffectiveUnits.input_box
  let B := fun n m : ℕ => n * (EffectiveUnits.heightCost n m + 1)
  refine ⟨fun z => (F z.1).map (fun n => 2 * B n z.2),
    SupportHeight25.program _ EffectiveUnits.heightCost_rec F hF, ?_⟩
  intro K fld nf a l hv m hm U
  obtain ⟨n, hn, hl⟩ := box l
  refine ⟨2 * B n m, (Part.mem_map_iff _).mpr ⟨n, hn, rfl⟩, ?_⟩
  intro x hx hy
  have ha : EffectiveUnits.Generator a l := hv
  have hh := EffectiveUnits.unit_height ha hl hm (x := x) hx hy
  obtain ⟨hd, hb⟩ := SupportHeight25.scale x n (EffectiveUnits.heightCost n m)
    (EffectiveUnits.Generator.rank ha hl) (NumberField.absLogHeight₁_eq_logHeight₁_div_finrank x) hh
  exact Conjectures.CenterManuscripts.UnitRelativeMahler K x (B n m) hd hb
