import Conjectures.GeneralizedRamanujan.PerfectAnnulusIdempotents.Proof1

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem constant_norm {a : k} (ha : a ≠ 0) : ‖j a‖ = 1 := by
  let _ := Fintype.ofFinite k
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.sub_ne_zero_of_lt h)).mp
  rw [← norm_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one, norm_one, one_pow]
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]

theorem finite_constant (j : AlgebraicClosure k →+* K)
    {x : AlgebraicClosure k} (hx : x ≠ 0) : ‖j x‖ = 1 := by
  let E := IntermediateField.adjoin k ({x} : Set (AlgebraicClosure k))
  let _ : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let _ : Finite E := Module.finite_of_finite k
  let y : E := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  exact constant_norm (j.comp E.subtype) hy

theorem separated (j : AlgebraicClosure k →+* K) {x y : AlgebraicClosure k}
    (h : x ≠ y) (t : K) : ‖t * j x - t * j y‖ = ‖t‖ := by
  rw [← mul_sub,← map_sub,norm_mul,finite_constant j (sub_ne_zero.mpr h),mul_one]
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]

theorem avoid (j : AlgebraicClosure k →+* K) (t : K) (S : Finset K) :
    ∃ u : K, ‖u‖ = ‖t‖ ∧ ∀ z ∈ S, ‖t‖ ≤ ‖u - z‖ := by
  let B (z : K) := {x : AlgebraicClosure k | ‖t * j x - z‖ < ‖t‖}
  have small (z : K) : (B z).Subsingleton := by
    intro x hx y hy
    by_contra h
    have hl : ‖(t * j x - z) - (t * j y - z)‖ < ‖t‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
      rw [norm_neg]
      exact max_lt hx hy
    rw [sub_sub_sub_cancel_right,separated j h] at hl
    exact (lt_irrefl _) hl
  have hs := (S.finite_toSet.biUnion (fun z _ => (small z).finite)).insert 0
  obtain ⟨x,hx⟩ := hs.exists_notMem
  have h0 : x ≠ 0 := fun h => hx (Or.inl h)
  refine ⟨t * j x,by rw [norm_mul,finite_constant j h0,mul_one],?_⟩
  intro z hz
  by_contra! h
  exact hx (Or.inr (Set.mem_iUnion₂.mpr ⟨z,hz,h⟩))
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]


theorem eval_bound (p : K[X]) (u : K) :
    ‖p.eval u‖ ≤ gaussNorm (NormedField.toAbsoluteValue K) ‖u‖ p := by
  rw [eval_eq_sum,Polynomial.sum_def]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (gaussNorm_nonneg (NormedField.toAbsoluteValue K) p (norm_nonneg u))
  intro i _
  rw [norm_mul,norm_pow]
  exact le_gaussNorm (NormedField.toAbsoluteValue K) p (norm_nonneg u) i

theorem linear_max (u z : K) (h : ‖u‖ ≤ ‖u-z‖) :
    ‖(X - C z).eval u‖ = gaussNorm (NormedField.toAbsoluteValue K) ‖u‖ (X - C z) := by
  apply le_antisymm (eval_bound _ _)
  have hz : ‖z‖ ≤ ‖u - z‖ := by
    have hl := IsUltrametricDist.norm_add_le_max u (-(u-z))
    rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at hl
    exact hl.trans (max_le h le_rfl)
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue K) ‖u‖ (X - C z)
  rw [hi,eval_sub,eval_X,eval_C,coeff_sub,coeff_X,coeff_C]
  change ‖(if 1 = i then (1 : K) else 0) - (if i = 0 then z else 0)‖ * _ ≤ _
  by_cases h0 : i = 0
  · simpa [h0]
  by_cases h1 : 1 = i
  · simpa [← h1]
  simp [h0,h1]
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]


theorem root_max (u : K) (hu : 0 < ‖u‖) (S : Multiset K)
    (h : ∀ z ∈ S, ‖u‖ ≤ ‖u-z‖) :
    let p := (S.map fun z => X - C z).prod
    ‖p.eval u‖ = gaussNorm (NormedField.toAbsoluteValue K) ‖u‖ p := by
  dsimp only
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,eval_one,norm_one]
    simpa using (gaussNorm_C (NormedField.toAbsoluteValue K) ‖u‖ (1 : K)).symm
  | cons a s ih =>
    have hn : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,norm_mul,gaussNorm_mul hn hu,
      linear_max u a (h a (by simp)),ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))]

theorem circle_max [IsAlgClosed K] (j : AlgebraicClosure k →+* K)
    (p : K[X]) (t : K) (ht : 0 < ‖t‖) :
    ∃ u : K, ‖u‖ = ‖t‖ ∧ ‖p.eval u‖ = gaussNorm (NormedField.toAbsoluteValue K) ‖t‖ p := by
  classical
  obtain ⟨u,hu,h⟩ := avoid j t p.roots.toFinset
  refine ⟨u,hu,?_⟩
  have hp : 0 < ‖u‖ := hu.symm ▸ ht
  have hn : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hr := root_max u hp p.roots (fun z hz => hu.le.trans (h z (Multiset.mem_toFinset.mpr hz)))
  rw [← hu,(IsAlgClosed.splits p).eq_prod_roots,eval_mul,norm_mul,eval_C,
    gaussNorm_mul hn hp,gaussNorm_C,hr]
  rfl
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus

namespace ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]


def region (K : Type) [NormedField K] (a b : ℝ) := {u : K | ‖u‖ ∈ Set.Icc a b}

def fraction (p : K[X]) (n : ℕ) (u : K) := p.eval u / u ^ n

theorem upper {a b : ℝ} (ha : 0 < a) (p : K[X]) (n : ℕ)
    {u : K} (hu : u ∈ region K a b) :
    ‖fraction p n u‖ ≤ boundary (NormedField.toAbsoluteValue K) a b p n := by
  rw [fraction,norm_div,norm_pow]
  exact (div_le_div_of_nonneg_right (eval_bound p u) (by positivity)).trans
    (gauss_bound (NormedField.toAbsoluteValue K) p n ha hu)

variable [IsAlgClosed K] (j : k →+* K)
include j in
theorem lower (p : K[X]) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ea : ∃ t : K, ‖t‖ = a) (eb : ∃ t : K, ‖t‖ = b) :
    ∃ u ∈ region K a b, ‖fraction p n u‖ = boundary (NormedField.toAbsoluteValue K) a b p n := by
  let _ := j.toAlgebra
  let i : AlgebraicClosure k →+* K := (IsAlgClosed.lift (R := k)).toRingHom
  have attain (r : ℝ) (hr : r ∈ Set.Icc a b) (e : ∃ t : K, ‖t‖ = r) :
      ∃ u ∈ region K a b, ‖fraction p n u‖ = gauss (NormedField.toAbsoluteValue K) p n r := by
    obtain ⟨t,rfl⟩ := e
    obtain ⟨u,hu,h⟩ := circle_max i p t (ha.trans_le hr.1)
    exact ⟨u,show ‖u‖ ∈ Set.Icc a b from hu.symm ▸ hr,by
      rw [fraction,norm_div,norm_pow,h,hu,gauss]⟩
  unfold boundary
  rcases le_total (gauss (NormedField.toAbsoluteValue K) p n a) (gauss (NormedField.toAbsoluteValue K) p n b) with h|h
  · rw [max_eq_right h]
    exact attain b ⟨hab,le_rfl⟩ eb
  rw [max_eq_left h]
  exact attain a ⟨le_rfl,hab⟩ ea
end
end ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
