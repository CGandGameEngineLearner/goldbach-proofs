import Mathlib

namespace Liuxiv.E6OppositionRootLattice

/-!
# E6 opposition root-lattice arithmetic

Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1, §13, proof of Theorem 13.2, p. 427 (torus/centre and
dual-kernel paragraphs; rational-graph root order). The graph opposition
σ = (0 5)(2 4) acts on the coweight lattice P = Z^6; the coroot lattice is
Q = range A for the E6 Cartan matrix A (det A = 3). σ acts as negation on
P/Q, its fixed fundamental coweights and ρ∨ lie in Q, and root differences
in a σ-orbit have square length 4(x² − xy + y²), never 6.
-/

def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, -1, 0, 0, 0;
     0, 2, 0, -1, 0, 0;
     -1, 0, 2, -1, 0, 0;
     0, -1, -1, 2, -1, 0;
     0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, -1, 2]

set_option maxRecDepth 20000 in
theorem cartanE6_det : cartanE6.det = 3 := by decide

def oppIndex : Fin 6 → Fin 6 := ![5, 1, 4, 3, 2, 0]

theorem oppIndex_involutive : Function.Involutive oppIndex := by
  intro x; fin_cases x <;> rfl

def opp (v : Fin 6 → ℤ) : Fin 6 → ℤ := fun i => v (oppIndex i)

theorem opp_involutive : Function.Involutive opp := by
  intro v; funext i; exact congrArg v (oppIndex_involutive i)

theorem opp_add (u v : Fin 6 → ℤ) : opp (u + v) = opp u + opp v := by
  funext i; simp [opp]

theorem opp_smul (k : ℤ) (u : Fin 6 → ℤ) : opp (k • u) = k • opp u := by
  funext i; simp [opp]

def oppLinearEquiv : (Fin 6 → ℤ) ≃ₗ[ℤ] (Fin 6 → ℤ) where
  toFun := opp
  invFun := opp
  left_inv := opp_involutive
  right_inv := opp_involutive
  map_add' := opp_add
  map_smul' := fun r x => by simpa using opp_smul r x

def rootPair (u v : Fin 6 → ℤ) : ℤ := dotProduct u (cartanE6.mulVec v)

private def sigmaEquiv : Equiv.Perm (Fin 6) where
  toFun := oppIndex
  invFun := oppIndex
  left_inv := oppIndex_involutive
  right_inv := oppIndex_involutive

private theorem cartanE6_oppIndex_invariant (a b : Fin 6) :
    cartanE6 (oppIndex a) (oppIndex b) = cartanE6 a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem cartanE6_symm (i j : Fin 6) : cartanE6 i j = cartanE6 j i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem oppIndex_involutive_eq (x : Fin 6) : oppIndex (oppIndex x) = x :=
  oppIndex_involutive x

private theorem sum_pair_eq_nested (f : Fin 6 × Fin 6 → ℤ) :
    ∑ p : Fin 6 × Fin 6, f p = ∑ i : Fin 6, ∑ j : Fin 6, f (i, j) := by
  have huniv : (Finset.univ : Finset (Fin 6 × Fin 6)) = Finset.univ ×ˢ Finset.univ := by
    ext ⟨a, b⟩
    simp
  rw [huniv, Finset.sum_product]

private theorem rootPair_eq_sum_pair (u v : Fin 6 → ℤ) :
    rootPair u v = ∑ p : Fin 6 × Fin 6, u p.1 * (cartanE6 p.1 p.2 * v p.2) := by
  simp only [rootPair, Matrix.mulVec, dotProduct]
  have h1 : ∑ i : Fin 6, u i * ∑ j : Fin 6, cartanE6 i j * v j
      = ∑ i : Fin 6, ∑ j : Fin 6, u i * (cartanE6 i j * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h2 : ∑ p : Fin 6 × Fin 6, u p.1 * (cartanE6 p.1 p.2 * v p.2)
      = ∑ i : Fin 6, ∑ j : Fin 6, u i * (cartanE6 i j * v j) := by
    have := sum_pair_eq_nested (fun p => u p.1 * (cartanE6 p.1 p.2 * v p.2))
    simpa using this
  rw [h1, h2]

private def swapEquiv : Equiv.Perm (Fin 6 × Fin 6) where
  toFun := fun p => (p.2, p.1)
  invFun := fun p => (p.2, p.1)
  left_inv := fun ⟨_a, _b⟩ => rfl
  right_inv := fun ⟨_a, _b⟩ => rfl

private def sigmaPairEquiv : Equiv.Perm (Fin 6 × Fin 6) where
  toFun := fun p => (oppIndex p.1, oppIndex p.2)
  invFun := fun p => (oppIndex p.1, oppIndex p.2)
  left_inv := fun ⟨_a, _b⟩ => by simp [oppIndex_involutive_eq]
  right_inv := fun ⟨_a, _b⟩ => by simp [oppIndex_involutive_eq]

private theorem rootPair_symm (u v : Fin 6 → ℤ) : rootPair u v = rootPair v u := by
  rw [rootPair_eq_sum_pair, rootPair_eq_sum_pair]
  have hre : ∑ p : Fin 6 × Fin 6, v p.1 * (cartanE6 p.1 p.2 * u p.2)
      = ∑ p : Fin 6 × Fin 6, v p.2 * (cartanE6 p.2 p.1 * u p.1) := by
    have := (Equiv.sum_comp swapEquiv
      (fun p => v p.1 * (cartanE6 p.1 p.2 * u p.2))).symm
    simpa [swapEquiv] using this
  rw [hre]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cartanE6_symm p.2 p.1]
  ring

theorem rootPair_opp (u v : Fin 6 → ℤ) : rootPair (opp u) (opp v) = rootPair u v := by
  have hL : rootPair (opp u) (opp v)
      = ∑ q : Fin 6 × Fin 6, u (oppIndex q.1) * (cartanE6 q.1 q.2 * v (oppIndex q.2)) := by
    have := rootPair_eq_sum_pair (opp u) (opp v)
    simpa [opp] using this
  have hR : rootPair u v = ∑ q : Fin 6 × Fin 6, u q.1 * (cartanE6 q.1 q.2 * v q.2) :=
    rootPair_eq_sum_pair u v
  rw [hL, hR]
  have hmid : ∑ q : Fin 6 × Fin 6, u (oppIndex q.1) * (cartanE6 q.1 q.2 * v (oppIndex q.2))
      = ∑ q : Fin 6 × Fin 6, u q.1 * (cartanE6 (oppIndex q.1) (oppIndex q.2) * v q.2) := by
    have := Equiv.sum_comp sigmaPairEquiv
      (fun q => u q.1 * (cartanE6 (oppIndex q.1) (oppIndex q.2) * v q.2))
    simpa [sigmaPairEquiv, oppIndex_involutive_eq] using this
  rw [hmid]
  simp_rw [cartanE6_oppIndex_invariant]

private theorem rootPair_add_left (u u' v : Fin 6 → ℤ) :
    rootPair (u + u') v = rootPair u v + rootPair u' v := by
  simp only [rootPair, Matrix.mulVec, dotProduct, Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

private theorem rootPair_smul_left (a : ℤ) (u v : Fin 6 → ℤ) :
    rootPair (a • u) v = a * rootPair u v := by
  simp only [rootPair, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]

private theorem rootPair_add_right (u v v' : Fin 6 → ℤ) :
    rootPair u (v + v') = rootPair u v + rootPair u v' := by
  simp only [rootPair, Matrix.mulVec, dotProduct, Pi.add_apply]
  have hterm : ∀ i : Fin 6, u i * ∑ j : Fin 6, cartanE6 i j * (v j + v' j)
      = u i * ∑ j : Fin 6, cartanE6 i j * v j + u i * ∑ j : Fin 6, cartanE6 i j * v' j := by
    intro i
    have h1 : ∑ j : Fin 6, cartanE6 i j * (v j + v' j)
        = ∑ j : Fin 6, cartanE6 i j * v j + ∑ j : Fin 6, cartanE6 i j * v' j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, mul_add]
  have hsum : ∑ i : Fin 6, u i * ∑ j : Fin 6, cartanE6 i j * (v j + v' j)
      = ∑ i : Fin 6, (u i * ∑ j : Fin 6, cartanE6 i j * v j
          + u i * ∑ j : Fin 6, cartanE6 i j * v' j) :=
    Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum, Finset.sum_add_distrib]

private theorem rootPair_smul_right (a : ℤ) (u v : Fin 6 → ℤ) :
    rootPair u (a • v) = a * rootPair u v := by
  simp only [rootPair, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin 6, u i * ∑ j : Fin 6, cartanE6 i j * (a * v j)
      = a * (u i * ∑ j : Fin 6, cartanE6 i j * v j) := by
    intro i
    have h1 : ∑ j : Fin 6, cartanE6 i j * (a * v j)
        = a * ∑ j : Fin 6, cartanE6 i j * v j := by
      have h2 : ∑ j : Fin 6, cartanE6 i j * (a * v j)
          = ∑ j : Fin 6, a * (cartanE6 i j * v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h2, ← Finset.mul_sum]
    rw [h1]
    ring
  have hsum : ∑ i : Fin 6, u i * ∑ j : Fin 6, cartanE6 i j * (a * v j)
      = ∑ i : Fin 6, a * (u i * ∑ j : Fin 6, cartanE6 i j * v j) :=
    Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum, ← Finset.mul_sum]

theorem rootPair_add_add (u v : Fin 6 → ℤ) :
    rootPair (u + v) (u + v) = rootPair u u + 2 * rootPair u v + rootPair v v := by
  rw [rootPair_add_left u v (u + v)]
  simp_rw [rootPair_add_right, rootPair_symm]
  ring

theorem rootPair_sub_sub (u v : Fin 6 → ℤ) :
    rootPair (u - v) (u - v) = rootPair u u - 2 * rootPair u v + rootPair v v := by
  have hneg : (u - v : Fin 6 → ℤ) = u + (-v) := sub_eq_add_neg u v
  have hL : ∀ w z : Fin 6 → ℤ, rootPair (-w) z = -rootPair w z := by
    intro w z
    have : (-w : Fin 6 → ℤ) = (-1 : ℤ) • w := by ext i; simp
    rw [this, rootPair_smul_left]
    simp
  have hR : ∀ w z : Fin 6 → ℤ, rootPair w (-z) = -rootPair w z := by
    intro w z
    have : (-z : Fin 6 → ℤ) = (-1 : ℤ) • z := by ext i; simp
    rw [this, rootPair_smul_right]
    simp
  rw [hneg, rootPair_add_left u (-v) (u + -v),
    rootPair_add_right u u (-v), rootPair_add_right (-v) u (-v)]
  simp_rw [hR, hL, rootPair_symm v u]
  ring

def corootLattice : Submodule ℤ (Fin 6 → ℤ) := LinearMap.range (Matrix.mulVecLin cartanE6)

theorem mem_corootLattice_iff {m : Fin 6 → ℤ} : m ∈ corootLattice ↔ ∃ c, cartanE6.mulVec c = m := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc⟩

def adjE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 3, 5, 6, 4, 2;
     3, 6, 6, 9, 6, 3;
     5, 6, 10, 12, 8, 4;
     6, 9, 12, 18, 12, 6;
     4, 6, 8, 12, 10, 5;
     2, 3, 4, 6, 5, 4]

theorem adjE6_mul_cartanE6 : adjE6 * cartanE6 = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

private theorem cartanE6_mul_adjE6 : cartanE6 * adjE6 = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

theorem adjE6_mulVec_mulVec (c : Fin 6 → ℤ) :
    adjE6.mulVec (cartanE6.mulVec c) = (3 : ℤ) • c := by
  have h := congrArg (fun M => M.mulVec c) adjE6_mul_cartanE6
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h

private theorem cartanE6_mulVec_adjE6_mulVec (m : Fin 6 → ℤ) :
    cartanE6.mulVec (adjE6.mulVec m) = (3 : ℤ) • m := by
  have h := congrArg (fun M => M.mulVec m) cartanE6_mul_adjE6
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h

theorem mem_corootLattice_of_two_mem {m : Fin 6 → ℤ} (h : (2 : ℤ) • m ∈ corootLattice) :
    m ∈ corootLattice := by
  have h3m : (3 : ℤ) • m ∈ corootLattice := by
    rw [mem_corootLattice_iff]
    exact ⟨adjE6.mulVec m, cartanE6_mulVec_adjE6_mulVec m⟩
  have h4m : (4 : ℤ) • m ∈ corootLattice := by
    have hsm : (4 : ℤ) • m = (2 : ℤ) • ((2 : ℤ) • m) := by
      rw [smul_smul]
      norm_num
    rw [hsm]
    exact Submodule.smul_mem _ _ h
  have hdecomp : m = (4 : ℤ) • m - (3 : ℤ) • m := by
    ext i
    simp
    ring
  rw [hdecomp]
  apply Submodule.sub_mem
  · exact h4m
  · exact h3m

def liftSumE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 2, 3, 4, 3, 2;
     2, 4, 4, 6, 4, 2;
     3, 4, 6, 8, 6, 3;
     4, 6, 8, 12, 8, 4;
     3, 4, 6, 8, 6, 3;
     2, 2, 3, 4, 3, 2]

private def permIndexMat : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if oppIndex i = j then 1 else 0

theorem cartanE6_mulVec_liftSum (m : Fin 6 → ℤ) :
    cartanE6.mulVec (liftSumE6.mulVec m) = m + opp m := by
  have h : cartanE6 * liftSumE6 = 1 + permIndexMat := by decide
  have h2 : permIndexMat.mulVec m = opp m := by
    funext i
    simp only [permIndexMat, Matrix.mulVec, dotProduct, opp]
    rw [Finset.sum_eq_single (oppIndex i)
      (fun b _ hbne => by
        by_cases h : oppIndex i = b
        · exact (hbne h.symm).elim
        · simp [h])
      (fun hh => absurd (Finset.mem_univ (oppIndex i)) hh)]
    simp
  calc cartanE6.mulVec (liftSumE6.mulVec m)
      = (cartanE6 * liftSumE6).mulVec m := Matrix.mulVec_mulVec m cartanE6 liftSumE6
    _ = (1 + permIndexMat).mulVec m := by rw [h]
    _ = (1 : Matrix (Fin 6) (Fin 6) ℤ).mulVec m + permIndexMat.mulVec m := by
      rw [Matrix.add_mulVec]
    _ = m + permIndexMat.mulVec m := by rw [Matrix.one_mulVec]
    _ = m + opp m := by rw [h2]

theorem add_opp_mem_corootLattice (m : Fin 6 → ℤ) : m + opp m ∈ corootLattice := by
  rw [mem_corootLattice_iff]
  exact ⟨liftSumE6.mulVec m, cartanE6_mulVec_liftSum m⟩

theorem quotient_opp_eq_neg (m : Fin 6 → ℤ) :
    (Submodule.Quotient.mk (opp m) : (Fin 6 → ℤ) ⧸ corootLattice) =
      Submodule.Quotient.mk (-m) := by
  have h : opp m - (-m) ∈ corootLattice := by
    have h1 : opp m - (-m) = opp m + m := by simp [sub_eq_add_neg]
    have h2 : opp m + m = m + opp m := add_comm _ _
    rw [h1, h2]
    exact add_opp_mem_corootLattice m
  exact (Submodule.Quotient.eq corootLattice).mpr h

theorem fixed_opp_class_mem_corootLattice {m : Fin 6 → ℤ}
    (hfix : (Submodule.Quotient.mk (opp m) : (Fin 6 → ℤ) ⧸ corootLattice) =
      Submodule.Quotient.mk m) : m ∈ corootLattice := by
  have hneg : (Submodule.Quotient.mk (-m) : (Fin 6 → ℤ) ⧸ corootLattice) =
      (Submodule.Quotient.mk m : (Fin 6 → ℤ) ⧸ corootLattice) := by
    rw [← quotient_opp_eq_neg, hfix]
  have h1 : (-m) - m ∈ corootLattice := (Submodule.Quotient.eq corootLattice).mp hneg
  have h2 : (2 : ℤ) • m ∈ corootLattice := by
    have hneg' : -(2 • m) ∈ corootLattice := by
      have heq : -(2 • m) = (-m) - m := by
        ext i
        simp
        ring
      rw [heq]
      exact h1
    have heq2 : (2 : ℤ) • m = (0 : Fin 6 → ℤ) - (-(2 • m)) := by
      ext i
      simp
    have hzero : (0 : Fin 6 → ℤ) ∈ corootLattice := by
      rw [mem_corootLattice_iff]
      exact ⟨0, by simp⟩
    rw [heq2]
    apply Submodule.sub_mem
    · exact hzero
    · exact hneg'
  exact mem_corootLattice_of_two_mem h2

theorem fundCoweight2_mem_corootLattice : (![0, 1, 0, 0, 0, 0] : Fin 6 → ℤ) ∈ corootLattice := by
  rw [mem_corootLattice_iff]
  exact ⟨![1, 2, 2, 3, 2, 1], by decide⟩

theorem fundCoweight4_mem_corootLattice : (![0, 0, 0, 1, 0, 0] : Fin 6 → ℤ) ∈ corootLattice := by
  rw [mem_corootLattice_iff]
  exact ⟨![2, 3, 4, 6, 4, 2], by decide⟩

def rhoV : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 1]

theorem opp_rhoV : opp rhoV = rhoV := by
  funext i; fin_cases i <;> simp [rhoV, opp, oppIndex]

theorem rhoV_mem_corootLattice : rhoV ∈ corootLattice := by
  rw [mem_corootLattice_iff]
  exact ⟨![8, 11, 15, 21, 15, 8], by decide⟩

def diffGen1 : Fin 6 → ℤ := ![1, 0, 0, 0, 0, -1]

def diffGen2 : Fin 6 → ℤ := ![0, 0, 1, 0, -1, 0]

theorem sub_opp_eq_comb (v : Fin 6 → ℤ) :
    v - opp v = (v 0 - v 5) • diffGen1 + (v 2 - v 4) • diffGen2 := by
  funext i
  fin_cases i <;> simp [opp, oppIndex, diffGen1, diffGen2]

theorem sub_opp_mem_span (v : Fin 6 → ℤ) :
    v - opp v ∈ Submodule.span ℤ ({diffGen1, diffGen2} : Set (Fin 6 → ℤ)) := by
  rw [sub_opp_eq_comb]
  have h1 : (v 0 - v 5) • diffGen1 ∈ Submodule.span ℤ ({diffGen1, diffGen2} : Set (Fin 6 → ℤ)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  have h2 : (v 2 - v 4) • diffGen2 ∈ Submodule.span ℤ ({diffGen1, diffGen2} : Set (Fin 6 → ℤ)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  apply Submodule.add_mem
  · exact h1
  · exact h2

theorem rootPair_sub_opp (v : Fin 6 → ℤ) :
    rootPair (v - opp v) (v - opp v) =
      4 * ((v 0 - v 5) ^ 2 - (v 0 - v 5) * (v 2 - v 4) + (v 2 - v 4) ^ 2) := by
  have h11 : rootPair diffGen1 diffGen1 = 4 := by decide
  have h12 : rootPair diffGen1 diffGen2 = -2 := by decide
  have h21 : rootPair diffGen2 diffGen1 = -2 := by decide
  have h22 : rootPair diffGen2 diffGen2 = 4 := by decide
  rw [sub_opp_eq_comb]
  simp_rw [rootPair_add_left, rootPair_add_right, rootPair_smul_left, rootPair_smul_right,
    h11, h12, h21, h22]
  ring

theorem not_rootPair_sub_opp_eq_six (v : Fin 6 → ℤ) :
    rootPair (v - opp v) (v - opp v) ≠ 6 := by
  intro h
  rw [rootPair_sub_opp] at h
  omega

theorem not_sum_orbit_length_two {r : Fin 6 → ℤ} (hr : rootPair r r = 2)
    (hsum : rootPair (r + opp r) (r + opp r) = 2) : False := by
  have h1 := rootPair_add_add r (opp r)
  have h2 := rootPair_sub_sub r (opp r)
  have hro := rootPair_opp r r
  rw [hr] at h1 h2 hro
  have hx : rootPair r (opp r) = -1 := by linarith
  have h6 : rootPair (r - opp r) (r - opp r) = 6 := by linarith
  exact not_rootPair_sub_opp_eq_six r h6

def alpha1 : Fin 6 → ℤ := ![1, 0, 0, 0, 0, 0]

theorem alpha1_opp_ne_self : alpha1 ≠ opp alpha1 := by
  intro h
  have hc := congrFun h 0
  simp [alpha1, opp, oppIndex] at hc

theorem alpha1_opp_orthogonal : rootPair alpha1 (opp alpha1) = 0 := by
  decide

theorem alpha1_add_opp_length_four : rootPair (alpha1 + opp alpha1) (alpha1 + opp alpha1) = 4 := by
  decide

end Liuxiv.E6OppositionRootLattice