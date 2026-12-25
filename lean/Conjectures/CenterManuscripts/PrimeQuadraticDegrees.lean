import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDegrees.NonSplitAlg

open PrimeQuadraticDegrees

theorem Conjectures.CenterManuscripts.PrimeQuadraticDegrees : (by
  classical
  exact ∀ W : ℕ → Prop, REPred W → Set.Infinite {i | ¬ W i} → ∃ S : Set ℕ, S.Infinite ∧ ComputablePred (fun q => q ∈ S) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧ let L := Algebra.adjoin ℤ ((fun q : ℕ => (q:ℚ)⁻¹) '' S); ∃ b : ℕ → ℕ, Computable b ∧ StrictMono b ∧ (∀ i, Nat.Prime (b i) ∧ b i ∉ S) ∧ (∀ m : ℕ, 0 < m → ((∃ x ∈ L, ∃ y ∈ L, (2+m*x)*y=1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i))) ∧ let q := fun (p : (ℕ × List (ℤ × ℕ × ℕ))) (c : ℚ) (x : Fin p.1 → ℚ) => let y := fun i : ℕ => if i=0 then c else if h : i-1 < p.1 then x ⟨i-1,h⟩ else 0; (p.2.map (fun t => (t.1:ℚ)*y t.2.1*y t.2.2)).sum; let split := fun p : (ℕ × List (ℤ × ℕ × ℕ)) => ∃ a b : Fin p.1 → ℚ, (∃ i j, a i*b j ≠ a j*b i) ∧ ∀ x : Fin p.1 → ℚ, q p 0 x = (∑ i, a i*x i)*(∑ i, b i*x i); let sol := fun p : (ℕ × List (ℤ × ℕ × ℕ)) => ∃ x : Fin p.1 → ℚ, (∀ i, x i ∈ L) ∧ q p 1 x = 0; ComputablePred (fun p => ¬ split p ∧ sol p) ∧ let A := fun p => split p ∧ sol p; (∃ g : ((ℕ × List (ℤ × ℕ × ℕ)) × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : (ℕ × List (ℤ × ℕ × ℕ)), ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ A x))) ∧ (∃ g : (ℕ × Bool × List ((ℕ × List (ℤ × ℕ × ℕ)) × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ A p.1)) ↔ (v = true ↔ W x))) ∧ (∀ n : ℕ, let Q := fun z : Fin (n+1) → ℚ => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; let good := fun m : ℕ => Nat.Prime m ∧ ∃ (z : Fin (n+1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2+m*Q z)*y=1; (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x))) ∧ (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x))))) := by
  classical
  intro W hW _
  obtain ⟨S, inS, b, hinS, hinS_comp, hS_inf, hS, hb_comp, hb_mono, hb_all, hb_no2, hS_pow, hSupplyQ, hOddLift⟩ :=
    exists_stage_construction hW
  have hb_pr : ∀ i, Nat.Prime (b i) := fun i => (hb_all i).1
  have hb_odd : ∀ i, Odd (b i) := fun i => (hb_all i).2.1
  have hb_notS : ∀ i, b i ∉ S := fun i => (hb_all i).2.2
  have hS_comp : ComputablePred (fun q => q ∈ S) :=
    ComputablePred.computable_iff.mpr ⟨inS, hinS_comp, funext fun q => propext (hinS q).symm⟩
  refine ⟨S, hS_inf, hS_comp, hS, ?_⟩
  dsimp only
  let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
  have hsol_iff : ∀ m : ℕ, 0 < m →
      ((∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i)) :=
    fun m hm => sol_two_add_iff hinS hS hb_pr hb_notS hb_no2 hS_pow hSupplyQ m hm
  refine ⟨b, hb_comp, hb_mono, fun i => ⟨hb_pr i, hb_notS i⟩, hsol_iff, ?_⟩
  refine ⟨clause_A_nonSplit_decidable hinS hinS_comp hS hOddLift,
    clause_A_le_W hinS hinS_comp hS hb_comp hb_mono hb_pr hS_pow hSupplyQ,
    clause_W_le_A hinS hS hb_comp hb_mono hb_pr hb_odd hb_notS hb_no2 hS_pow hSupplyQ,
    fun n => clause_C_oracle_equiv hb_comp hb_mono hb_pr hb_odd hsol_iff n⟩
