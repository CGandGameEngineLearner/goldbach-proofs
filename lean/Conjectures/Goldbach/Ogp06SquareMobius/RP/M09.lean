import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M04
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M08

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M09.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.TraceW
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem trace_mapQ_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] (p : Submodule ℂ M)
    (F F' : M →ₗ[ℂ] M) (h : F = F') (hF : p ≤ p.comap F) (hF' : p ≤ p.comap F') :
    LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F hF) = LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F' hF') := by
  subst h; rfl
theorem trace_opV_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        bdryTr N w s m +
        if w = 0 then (ArithmeticFunction.sigma 1 m : ℂ) - ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (WN N w) := Submodule.finiteDimensional_of_le (WN_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hC : ∀ Φ ∈ CN N w, f Φ ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hr := restrictOp_eq_trw (WN N w) f hW
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) f) := by
    rw [hr]; exact fun x hx => hC x.1 hx
  have hle' : CNW N w ≤ (CNW N w).comap (f.restrict hW) := fun x hx => hC x.1 hx
  have hop : LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') := by
    unfold opV
    rw [dite_eq_left hle]
    exact trace_mapQ_congr_trw _ _ _ hr _ _
  have hsplit := trace_eq_restrict_add_mapQ (CNW N w) (f.restrict hW) hle'
  have hCNW := trace_comap_eq_trw (CN_le_WN N w hw) f hW hC
  have hWN := trace_WN_eq_trw N w hw m hm s hs ξ hS hB
  have hCN := trace_CN_eq_trw N w hw m hm1 hm s hs ξ hS hA
  rw [restrictOp_eq_trw _ f hW] at hWN
  rw [restrictOp_eq_trw _ f hC] at hCN
  rw [hop]
  have e : LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) -
        LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') := by
    rw [hsplit]; ring
  rw [e]
  have e2 : LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') =
      LinearMap.trace ℂ (CN N w) (f.restrict hC) := hCNW
  rw [e2, hWN, hCN]
  have hcs : ((coeffSum_trw ξ : ℚ) : ℂ) = ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) := by
    simp [coeffSum_trw]
  by_cases hw0 : w = 0
  · rw [ite_eq_left hw0, ite_eq_left hw0, ite_eq_left hw0, hcs]; ring
  · rw [ite_eq_right hw0, ite_eq_right hw0, ite_eq_right hw0]; ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceW
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
theorem trace_opVParity_eq (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (VNParity N w)
          (restrictOp (VNParity N w)
            (algActN N w (hk (pScal s) * ξ))) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (WNParity N w) :=
    Submodule.finiteDimensional_of_le (WNParity_le_VNParity N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hW : ∀ Φ ∈ WNParity N w, f Φ ∈ WNParity N w :=
    scal_mem_WNParity N w m hm s hs ξ hS hB
  have hC : ∀ Φ ∈ CNParity N w, f Φ ∈ CNParity N w :=
    scal_mem_CNParity N w m hm1 hm s hs ξ hS hA
  have hr := restrictOp_eq_trw (WNParity N w) f hW
  have hle : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) f) := by
    rw [hr]
    exact fun x hx => hC x.1 hx
  have hle' : CNWParity N w ≤
      (CNWParity N w).comap (f.restrict hW) :=
    fun x hx => hC x.1 hx
  have hop :
      LinearMap.trace ℂ (VModParity N w)
          (opVParity N w (hk (pScal s) * ξ)) =
        LinearMap.trace ℂ (WNParity N w ⧸ CNWParity N w)
          ((CNWParity N w).mapQ (CNWParity N w)
            (f.restrict hW) hle') := by
    unfold opVParity
    rw [dite_eq_left hle]
    exact trace_mapQ_congr_trw _ _ _ hr _ _
  have hsplit :=
    trace_eq_restrict_add_mapQ (CNWParity N w) (f.restrict hW) hle'
  have hCNW := trace_comap_eq_trw (CNParity_le_WNParity N w) f hW hC
  have hWN := trace_WNParity_eq N w m hm s hs ξ hS hB
  have hCN := trace_CNParity_eq N w m hm1 hm s hs ξ hS hA
  rw [restrictOp_eq_trw _ f hW] at hWN
  rw [restrictOp_eq_trw _ f hC] at hCN
  rw [hop]
  have he :
      LinearMap.trace ℂ (WNParity N w ⧸ CNWParity N w)
          ((CNWParity N w).mapQ (CNWParity N w)
            (f.restrict hW) hle') =
        LinearMap.trace ℂ (WNParity N w) (f.restrict hW) -
          LinearMap.trace ℂ (CNWParity N w)
            ((f.restrict hW).restrict hle') := by
    rw [hsplit]
    ring
  rw [he]
  have he2 :
      LinearMap.trace ℂ (CNWParity N w)
          ((f.restrict hW).restrict hle') =
        LinearMap.trace ℂ (CNParity N w) (f.restrict hC) := hCNW
  rw [he2, hWN, hCN]
  have hcs : ((coeffSum_trw ξ : ℚ) : ℂ) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) := by
    simp [coeffSum_trw]
  by_cases hw0 : w = 0
  · rw [ite_eq_left hw0, ite_eq_left hw0, ite_eq_left hw0, hcs]
    ring
  · rw [ite_eq_right hw0, ite_eq_right hw0, ite_eq_right hw0]
    ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.PolyTrace
section
section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
noncomputable def rho (w : ℕ) (a b c d : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, C_mul,
      RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring
lemma polyActW_eq_rho (w : ℕ) (M : Mat2) :
    polyActW w M = rho w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ) := rfl
lemma rho_X_pow (w : ℕ) (a b c d : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a b c d (X ^ i) = (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i) := by
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
lemma natDegree_lin_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le
lemma natDegree_lin_pow_mul_le (a b c d : ℂ) (w i : ℕ) (hi : i ≤ w) :
    ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)).natDegree ≤ w := by
  refine (natDegree_mul_le).trans ?_
  have h1 := (natDegree_pow_le (p := C a * X + C b) (n := i)).trans
    (Nat.mul_le_mul_left i (natDegree_lin_le a b))
  have h2 := (natDegree_pow_le (p := C c * X + C d) (n := w - i)).trans
    (Nat.mul_le_mul_left (w - i) (natDegree_lin_le c d))
  omega
lemma mem_degreeLT_of_natDegree_le {w : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ w) :
    p ∈ degreeLT ℂ (w + 1) := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt (degree_le_of_natDegree_le h) (by exact_mod_cast Nat.lt_succ_self w)
lemma natDegree_le_of_mem_degreeLT {w : ℕ} {p : ℂ[X]} (h : p ∈ degreeLT ℂ (w + 1)) :
    p.natDegree ≤ w := by
  rw [mem_degreeLT] at h
  by_cases hp : p = 0
  · simp [hp]
  · have := (natDegree_lt_iff_degree_lt hp).2 h
    omega
lemma rho_mem (w : ℕ) (a b c d : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a b c d P ∈ degreeLT ℂ (w + 1) := by
  apply mem_degreeLT_of_natDegree_le
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_lin_pow_mul_le a b c d w i hi'
lemma eq_sum_of_mem_degreeLT {w : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' (w + 1) (by
    have := natDegree_le_of_mem_degreeLT hP
    omega)]
  simp [C_mul_X_pow_eq_monomial]
lemma rho_mul_poly (w₁ w₂ : ℕ) (a b c d : ℂ) {P Q : ℂ[X]} (hP : P ∈ degreeLT ℂ (w₁ + 1))
    (hQ : Q ∈ degreeLT ℂ (w₂ + 1)) :
    rho (w₁ + w₂) a b c d (P * Q) = rho w₁ a b c d P * rho w₂ a b c d Q := by
  rw [eq_sum_of_mem_degreeLT hP, eq_sum_of_mem_degreeLT hQ]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have e : (C (P.coeff j) * X ^ j) * (C (Q.coeff i) * X ^ i) =
      C (P.coeff j * Q.coeff i) * X ^ (j + i) := by rw [C_mul, pow_add]; ring
  have rC : ∀ (w : ℕ) (c' : ℂ) (k : ℕ), rho w a b c d (C c' * X ^ k) = C c' * rho w a b c d (X ^ k) := by
    intro w c' k; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  rw [e, rC, rC, rC, rho_X_pow _ _ _ _ _ _ (by omega), rho_X_pow _ _ _ _ _ _ (by omega),
    rho_X_pow _ _ _ _ _ _ (by omega), C_mul, show w₁ + w₂ - (j + i) = (w₁ - j) + (w₂ - i) by omega,
    pow_add, pow_add]
  ring
lemma rho_zero_one (a b c d : ℂ) : rho 0 a b c d 1 = 1 := by
  simp [rho]
lemma rho_pow (a b c d : ℂ) {Q : ℂ[X]} (hQ : Q ∈ degreeLT ℂ (1 + 1)) (n : ℕ) :
    rho n a b c d (Q ^ n) = (rho 1 a b c d Q) ^ n := by
  induction n with
  | zero => simpa using rho_zero_one a b c d
  | succ n ih =>
    have hQn : Q ^ n ∈ degreeLT ℂ (n + 1) := by
      apply mem_degreeLT_of_natDegree_le
      have := natDegree_le_of_mem_degreeLT hQ
      exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n this |>.trans (by omega))
    rw [pow_succ, rho_mul_poly n 1 a b c d hQn hQ, ih, pow_succ]
lemma rho_one_lin (a b a' b' c' d' : ℂ) :
    rho 1 a' b' c' d' (C a * X + C b) =
      C (a * a' + b * c') * X + C (a * b' + b * d') := by
  have h0 : (C a * X + C b).coeff 0 = b := by simp
  have h1 : (C a * X + C b).coeff 1 = a := by simp
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, h0, h1]
  simp only [C_add, C_mul]
  ring
lemma rho_lin_pow_mul (w : ℕ) (a b c d : ℂ) (a' b' c' d' : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a' b' c' d' ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)) =
      (C (a * a' + b * c') * X + C (a * b' + b * d')) ^ i *
        (C (c * a' + d * c') * X + C (c * b' + d * d')) ^ (w - i) := by
  have hL : ∀ x y : ℂ, C x * X + C y ∈ degreeLT ℂ (1 + 1) := fun x y =>
    mem_degreeLT_of_natDegree_le (natDegree_lin_le x y)
  have hLp : ∀ (x y : ℂ) (n : ℕ), (C x * X + C y) ^ n ∈ degreeLT ℂ (n + 1) := fun x y n => by
    apply mem_degreeLT_of_natDegree_le
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n (natDegree_lin_le x y)|>.trans (by omega))
  have := rho_mul_poly i (w - i) a' b' c' d' (hLp a b i) (hLp c d (w - i))
  rw [show i + (w - i) = w by omega] at this
  rw [this, rho_pow a' b' c' d' (hL a b), rho_pow a' b' c' d' (hL c d), rho_one_lin,
    rho_one_lin]
lemma rho_rho (w : ℕ) (a b c d a' b' c' d' : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a' b' c' d' (rho w a b c d P) =
      rho w (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') P := by
  have rC : ∀ (w : ℕ) (a b c d : ℂ) (c' : ℂ) (Q : ℂ[X]), rho w a b c d (C c' * Q) =
      C c' * rho w a b c d Q := by
    intro w a b c d c' Q; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  conv_lhs => rw [eq_sum_of_mem_degreeLT hP]
  conv_rhs => rw [eq_sum_of_mem_degreeLT hP]
  simp only [map_sum, rC]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi', rho_lin_pow_mul _ _ _ _ _ _ _ _ _ _ hi',
    rho_X_pow _ _ _ _ _ _ hi']
noncomputable def rhoE (w : ℕ) (a b c d : ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  (rho w a b c d).restrict (fun _ hP => rho_mem w a b c d hP)
lemma rhoE_apply (w : ℕ) (a b c d : ℂ) (P : degreeLT ℂ (w + 1)) :
    ((rhoE w a b c d P : degreeLT ℂ (w + 1)) : ℂ[X]) = rho w a b c d P := rfl
noncomputable def rhoM (w : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  rhoE w (A 0 0) (A 0 1) (A 1 0) (A 1 1)
lemma rhoM_mul (w : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoM w (A * B) = rhoM w B * rhoM w A := by
  ext P : 2
  simp only [rhoM, Module.End.mul_apply, rhoE_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact (rho_rho w _ _ _ _ _ _ _ _ P.2).symm
lemma rhoM_one (w : ℕ) : rhoM w 1 = 1 := by
  ext P : 2
  simp only [rhoM, rhoE_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.isValue,
    ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true, Module.End.one_apply]
  conv_rhs => rw [eq_sum_of_mem_degreeLT P.2]
  simp [rho]
lemma trace_rhoM_conj (w : ℕ) (A B g g' : Matrix (Fin 2) (Fin 2) ℂ) (h : A * g = g * B)
    (h1 : g' * g = 1) (h2 : g * g' = 1) :
    LinearMap.trace ℂ _ (rhoM w A) = LinearMap.trace ℂ _ (rhoM w B) := by
  have hA : A = g * (B * g') := by
    calc A = A * (g * g') := by rw [h2, Matrix.mul_one]
      _ = (A * g) * g' := by rw [Matrix.mul_assoc]
      _ = g * (B * g') := by rw [h, Matrix.mul_assoc]
  have : rhoM w A = rhoM w g' * (rhoM w B * rhoM w g) := by
    rw [hA, rhoM_mul, rhoM_mul]; simp [mul_assoc]
  rw [this, LinearMap.trace_mul_comm, mul_assoc, ← rhoM_mul, h1, rhoM_one, mul_one]
noncomputable def degLTbasis (w : ℕ) : Module.Basis (Fin (w + 1)) ℂ (degreeLT ℂ (w + 1)) :=
  (Pi.basisFun ℂ (Fin (w + 1))).map (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
lemma degLTbasis_coe (w : ℕ) (i : Fin (w + 1)) : (degLTbasis w i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [degLTbasis, Module.Basis.map_apply]
  show (∑ j : Fin (w + 1), monomial (j : ℕ) (Pi.basisFun ℂ (Fin (w + 1)) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]
lemma degLTbasis_repr (w : ℕ) (p : degreeLT ℂ (w + 1)) (i : Fin (w + 1)) :
    (degLTbasis w).repr p i = (p : ℂ[X]).coeff i := by
  simp [degLTbasis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]
lemma trace_rhoE_eq_sum (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) =
      ∑ i : Fin (w + 1), (rho w a b c d (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (degLTbasis w), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, degLTbasis_repr, rhoE_apply, degLTbasis_coe]
lemma coeff_lin_pow' (a b : ℂ) (m : ℕ) : ((C a * X + C b) ^ m).coeff m = a ^ m := by
  have := coeff_pow_of_natDegree_le (p := C a * X + C b) (n := 1) (m := m) (natDegree_lin_le a b)
  simpa using this
noncomputable def symTraceC : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTraceC (k + 1) a q - q * symTraceC k a q
lemma symTrace_cast (w : ℕ) (a q : ℤ) : ((symTrace w a q : ℤ) : ℂ) = symTraceC w a q := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTrace, symTraceC]
  | one => simp [symTrace, symTraceC]
  | more k ih1 ih2 => simp [symTrace, symTraceC, ih1, ih2]
lemma geom_two_succ (α β : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), α ^ i * β ^ (n + 1 - i) =
      β * ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) + α ^ (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
  · simp
lemma geom_two_succ' (α β : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), α ^ i * β ^ (n + 1 - i) =
      α * ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) + β ^ (n + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - (i + 1) = n - i by omega, pow_succ]; ring
lemma geom_two_eq (α β : ℂ) (w : ℕ) :
    ∑ i ∈ Finset.range (w + 1), α ^ i * β ^ (w - i) = symTraceC w (α + β) (α * β) := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTraceC]
  | one => simp [symTraceC, Finset.sum_range_succ]; ring
  | more k ih1 ih2 =>
    rw [symTraceC, ← ih1, ← ih2]
    have h1 := geom_two_succ α β (k + 1)
    have h2 := geom_two_succ α β k
    linear_combination h1 - α * h2
lemma trace_rhoE_upper (w : ℕ) (α e β : ℂ) :
    LinearMap.trace ℂ _ (rhoE w α e 0 β) = symTraceC w (α + β) (α * β) := by
  rw [trace_rhoE_eq_sum, Fin.sum_univ_eq_sum_range (fun i => (rho w α e 0 β (X ^ i)).coeff i)
    (w + 1), ← geom_two_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi']
  simp only [map_zero, zero_mul, zero_add, ← C_pow, coeff_mul_C, coeff_lin_pow']
lemma exists_triangular (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (α β e : ℂ) (g g' : Matrix (Fin 2) (Fin 2) ℂ), A * g = g * !![α, e; 0, β] ∧
      g' * g = 1 ∧ g * g' = 1 ∧ α + β = A 0 0 + A 1 1 ∧ α * β = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  by_cases hc : c = 0
  · refine ⟨a, d, b, 1, 1, ?_, by simp, by simp, rfl, by simp [hc]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hc]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * (b * c))
      (by norm_num : 0 < 2)
    obtain ⟨α, hα⟩ : ∃ α : ℂ, α = (a + d + s) / 2 := ⟨_, rfl⟩
    have hroot : α ^ 2 - (a + d) * α + (a * d - b * c) = 0 := by
      rw [hα]; linear_combination (1 / 4 : ℂ) * hs
    refine ⟨α, a + d - α, 1, !![α - d, 1; c, 0], !![0, 1 / c; 1, -(α - d) / c], ?_, ?_, ?_,
      by show α + (a + d - α) = a + d; ring,
      by show α * (a + d - α) = a * d - b * c; linear_combination -hroot⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hroot | linear_combination -hroot
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)
theorem trace_rhoE (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) = symTraceC w (a + d) (a * d - b * c) := by
  obtain ⟨α, β, e, g, g', h, h1, h2, h3, h4⟩ := exists_triangular !![a, b; c, d]
  have := trace_rhoM_conj w _ _ g g' h h1 h2
  simp only [rhoM] at this
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at this h3 h4
  rw [this, trace_rhoE_upper, h3, h4]
theorem trace_polyActW (w : ℕ) (M : Mat2) :
    LinearMap.trace ℂ (degreeLT ℂ (w + 1))
      ((polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP)) =
      (symTrace w M.trace M.det : ℂ) := by
  rw [symTrace_cast]
  have e : (polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP) =
      rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ) := rfl
  rw [e, trace_rhoE, Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast; rfl
end RamanujanPeterssonGeneral.TrVN
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BlockTrace
section
noncomputable section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
abbrev Vw (w : ℕ) := degreeLT ℂ (w + 1)
def blockOp {ι : Type*} [Fintype ι] (w : ℕ) (R : Module.End ℂ (Vw w)) (K : ι → ι → ℂ) :
    Module.End ℂ (ι → Vw w) where
  toFun Ψ y := ∑ x, K y x • R (Ψ x)
  map_add' Ψ Φ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Ψ := by
    ext1 y; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
theorem trace_blockOp {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) (R : Module.End ℂ (Vw w))
    (K : ι → ι → ℂ) :
    LinearMap.trace ℂ _ (blockOp w R K) = (∑ y, K y y) * LinearMap.trace ℂ _ R := by
  let b := degLTbasis w
  let B := Pi.basis (fun _ : ι => b)
  rw [LinearMap.trace_eq_matrix_trace ℂ B, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B ⟨y, i⟩ = Pi.single y (b i) := by simp [B, Pi.basis_apply]
  have hrepr : ∀ z : ι → Vw w, B.repr z ⟨y, i⟩ = b.repr (z y) i := fun z => by
    simp [B, Pi.basis_repr]
  have : blockOp w R K (Pi.single y (b i)) y = K y y • R (b i) := by
    simp only [blockOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hB, hrepr, this]
  simp
end RamanujanPeterssonGeneral.TrVN
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceVNAux
section
noncomputable section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
variable (N : ℕ) [NeZero N] (w : ℕ)
def iV : VN N w →ₗ[ℂ] (PVec N → Vw w) where
  toFun Φ v := ⟨Φ.1 v, (Φ.2 v).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rV : (PVec N → Vw w) →ₗ[ℂ] VN N w where
  toFun Ψ := ⟨fun v => if addOrderOf v = N then
      (((1 / 2 : ℂ) • (Ψ v + Ψ (-v)) : Vw w) : ℂ[X]) else 0, by
    intro v
    refine ⟨?_, fun h => by simp [h], ?_⟩
    · show (if addOrderOf v = N then _ else 0) ∈ _
      split_ifs
      · exact Subtype.property _
      · exact zero_mem _
    · simp only [addOrderOf_neg, neg_neg, add_comm (Ψ (-v))]⟩
  map_add' Ψ Φ := by
    ext1; funext v
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs
    · simp only [Pi.add_apply, Submodule.coe_smul, Submodule.coe_add, smul_add]; abel
    · simp
  map_smul' c Ψ := by
    ext1; funext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [Pi.smul_apply, Submodule.coe_smul, Submodule.coe_add, smul_add, smul_comm c]
    · simp
lemma rV_iV : rV N w ∘ₗ iV N w = LinearMap.id := by
  ext1 Φ
  apply Subtype.ext; funext v
  by_cases h : addOrderOf v = N
  · simp only [rV, iV, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      LinearMap.id_apply, ite_eq_left h, Submodule.coe_smul, Submodule.coe_add]
    rw [(Φ.2 v).2.2]
    rw [← two_smul ℂ (Φ.1 v), smul_smul]; norm_num
  · simp [rV, iV, h, (Φ.2 v).2.1 h]
lemma iV_injective : Function.Injective (iV N w) := by
  intro Φ Ψ h
  apply Subtype.ext; funext v
  have := congrFun h v
  exact congrArg Subtype.val this
instance : Module.Finite ℂ (Vw w) := Module.Finite.of_basis (degLTbasis w)
instance : Module.Finite ℂ (VN N w) := Module.Finite.of_injective (iV N w) (iV_injective N w)
def RM (w : ℕ) (M : Mat2) : Module.End ℂ (Vw w) :=
  rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ)
lemma RM_coe (M : Mat2) (P : Vw w) : ((RM w M P : Vw w) : ℂ[X]) = polyActW w M P := rfl
def K1 (M : Mat2) (y x : PVec N) : ℂ := if rowAct N x M = y then 1 else 0
def Kfull (M : Mat2) (y x : PVec N) : ℂ :=
  if addOrderOf y = N then
    ((if rowAct N x M = y then 1 else 0) + (if rowAct N x M = -y then 1 else 0)) / 2 else 0
lemma key (M : Mat2) (y : PVec N) (Ψ : PVec N → Vw w) :
    (if addOrderOf y = N then (1 / 2 : ℂ) • (∑ x, K1 N M y x • RM w M (Ψ x) +
        ∑ x, K1 N M (-y) x • RM w M (Ψ x)) else 0 : Vw w) =
      ∑ x, Kfull N M y x • RM w M (Ψ x) := by
  split_ifs with h
  · rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    simp only [K1, Kfull, ite_eq_left h]
    ring
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [Kfull, h]
lemma iV_rV_blockOp (M : Mat2) :
    iV N w ∘ₗ rV N w ∘ₗ blockOp w (RM w M) (K1 N M) = blockOp w (RM w M) (Kfull N M) := by
  refine LinearMap.ext fun Ψ => ?_
  funext y
  apply Subtype.ext
  show _ = ((∑ x, Kfull N M y x • RM w M (Ψ x) : Vw w) : ℂ[X])
  rw [← key N w M y Ψ]
  simp only [LinearMap.coe_comp, Function.comp_apply, iV, rV, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [blockOp]
lemma iV_restrict (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) (Φ : VN N w) :
    iV N w ((actN N w M).restrict h Φ) = blockOp w (RM w M) (K1 N M) (iV N w Φ) := by
  funext y
  apply Subtype.ext
  show (actN N w M Φ.1) y = ((∑ x, K1 N M y x • RM w M (iV N w Φ x) : Vw w) : ℂ[X])
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : rowAct N x M = y <;> simp [K1, hx, RM_coe, iV]
lemma restrict_eq (hw : Even w) (M : Mat2) (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    (actN N w M).restrict h = rV N w ∘ₗ blockOp w (RM w M) (K1 N M) ∘ₗ iV N w := by
  refine LinearMap.ext fun Φ => ?_
  have := congrArg (rV N w) (iV_restrict N w hw M hM h Φ)
  rw [← LinearMap.comp_apply (rV N w) (iV N w), rV_iV] at this
  simpa using this
lemma trace_restrict_actN (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) :
    LinearMap.trace ℂ (VN N w) ((actN N w M).restrict h) =
      (∑ y, Kfull N M y y) * (symTrace w M.trace M.det : ℂ) := by
  rw [restrict_eq N w hw M h hM, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (iV N w) (rV N w ∘ₗ blockOp w (RM w M) (K1 N M)),
    iV_rV_blockOp, trace_blockOp]
  congr 1
  exact trace_polyActW w M
lemma rowAct_neg (M : Mat2) (v : PVec N) : rowAct N (-v) M = -rowAct N v M := by
  simp [rowAct, Matrix.neg_vecMul]
lemma ne_neg_of_prim (hN : 3 ≤ N) {v : PVec N} (hv : addOrderOf v = N) : v ≠ -v := by
  intro h
  have h2 : (2 : ℕ) • v = 0 := by
    rw [two_nsmul]; nth_rewrite 1 [h]; exact neg_add_cancel v
  have := (addOrderOf_dvd_iff_nsmul_eq_zero).2 h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
def fixSet (M : Mat2) : Finset (PVec N) :=
  {v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)}
lemma even_card_fixSet (hN : 3 ≤ N) (M : Mat2) : Even (fixSet N M).card := by
  have h : ∑ v ∈ fixSet N M, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun v _ => -v) (fun v _ => by
      rw [← two_mul]; exact (by decide : (2 : ZMod 2) = 0) ▸ zero_mul _) (fun v hv _ => ?_)
      (fun v hv => ?_) (fun v _ => neg_neg v)
    · intro h
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ne_neg_of_prim N hN hv.1 h.symm
    · simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨by rw [addOrderOf_neg]; exact hv.1, ?_⟩
      rw [rowAct_neg]
      rcases hv.2 with h | h
      · left; simp [h]
      · right; simp [h]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h
lemma sum_Kfull (hN : 3 ≤ N) (M : Mat2) : ∑ y, Kfull N M y y = (fixN N M : ℂ) := by
  have hfix : fixN N M = (fixSet N M).card / 2 := rfl
  obtain ⟨k, hk⟩ := even_card_fixSet N hN M
  have hk2 : (fixSet N M).card / 2 = k := by omega
  have e1 : ∀ y, Kfull N M y y = if y ∈ fixSet N M then (1 / 2 : ℂ) else 0 := by
    intro y
    by_cases hy : addOrderOf y = N
    · have h3 := ne_neg_of_prim N hN hy
      by_cases h1 : rowAct N y M = y
      · have h2 : rowAct N y M ≠ -y := fun h => ne_neg_of_prim N hN hy (h1.symm.trans h)
        simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
      · by_cases h2 : rowAct N y M = -y
        · simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
        · simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
    · simp [Kfull, fixSet, hy]
  simp only [e1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hfix, hk2, hk]
  push_cast; ring
end RamanujanPeterssonGeneral.TrVN
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceVN
section
noncomputable section
namespace RamanujanPeterssonNebentypus.ParityTrVN
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.TrVN
open RamanujanPeterssonNebentypus
variable (N : ℕ) [NeZero N] (w : ℕ)
def iVParity : VNParity N w →ₗ[ℂ] (PVec N → Vw w) where
  toFun Φ v := ⟨Φ.1 v, (Φ.2 v).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rVParity : (PVec N → Vw w) →ₗ[ℂ] VNParity N w where
  toFun Ψ := ⟨fun v => if addOrderOf v = N then
      (((1 / 2 : ℂ) • (Ψ v + centralScalar w • Ψ (-v)) : Vw w) : ℂ[X])
    else 0, by
    intro v
    refine ⟨?_, fun h => by simp [h], ?_⟩
    · show (if addOrderOf v = N then _ else 0) ∈ degreeLT ℂ (w + 1)
      split_ifs
      · exact Subtype.property _
      · exact zero_mem _
    · by_cases h : addOrderOf v = N
      · simp only [addOrderOf_neg, h, ite_eq_left, neg_neg,
          Submodule.coe_smul, Submodule.coe_add]
        calc
          (1 / 2 : ℂ) •
                ((Ψ (-v) : ℂ[X]) + centralScalar w • (Ψ v : ℂ[X])) =
              (1 / 2 : ℂ) •
                (centralScalar w •
                  ((Ψ v : ℂ[X]) + centralScalar w • (Ψ (-v) : ℂ[X]))) := by
            congr 1
            rw [smul_add, smul_smul, centralScalar_mul_self, one_smul]
            exact add_comm _ _
          _ = centralScalar w •
                ((1 / 2 : ℂ) •
                  ((Ψ v : ℂ[X]) + centralScalar w • (Ψ (-v) : ℂ[X]))) := by
            rw [smul_comm]
      · simp [h, addOrderOf_neg]
    ⟩
  map_add' Ψ Φ := by
    ext1
    funext v
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs
    · simp only [Pi.add_apply, Submodule.coe_smul, Submodule.coe_add, smul_add]
      abel
    · simp
  map_smul' c Ψ := by
    ext1
    funext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [Pi.smul_apply, Submodule.coe_smul, Submodule.coe_add, smul_add,
        smul_comm c]
    · simp
lemma rVParity_iVParity :
    rVParity N w ∘ₗ iVParity N w = LinearMap.id := by
  ext1 Φ
  apply Subtype.ext
  funext v
  by_cases h : addOrderOf v = N
  · simp only [rVParity, iVParity, LinearMap.coe_comp, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, LinearMap.id_apply, ite_eq_left h,
      Submodule.coe_smul, Submodule.coe_add]
    rw [(Φ.2 v).2.2, smul_smul, centralScalar_mul_self, one_smul]
    rw [← two_smul ℂ (Φ.1 v), smul_smul]
    norm_num
  · simp [rVParity, iVParity, h, (Φ.2 v).2.1 h]
lemma iVParity_injective : Function.Injective (iVParity N w) := by
  intro Φ Ψ h
  apply Subtype.ext
  funext v
  have hv := congrFun h v
  exact congrArg Subtype.val hv
instance : Module.Finite ℂ (VNParity N w) :=
  Module.Finite.of_injective (iVParity N w) (iVParity_injective N w)
def KfullParity (M : Mat2) (y x : PVec N) : ℂ :=
  if addOrderOf y = N then
    ((if rowAct N x M = y then 1 else 0) +
      centralScalar w * (if rowAct N x M = -y then 1 else 0)) / 2
  else 0
lemma keyParity (M : Mat2) (y : PVec N) (Ψ : PVec N → Vw w) :
    (if addOrderOf y = N then
      (1 / 2 : ℂ) •
        (∑ x, K1 N M y x • RM w M (Ψ x) +
          centralScalar w • ∑ x, K1 N M (-y) x • RM w M (Ψ x))
    else 0 : Vw w) =
      ∑ x, KfullParity N w M y x • RM w M (Ψ x) := by
  split_ifs with h
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, ← add_smul, smul_smul]
    congr 1
    simp only [K1, KfullParity, ite_eq_left h]
    ring
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [KfullParity, h]
lemma iVParity_rVParity_blockOp (M : Mat2) :
    iVParity N w ∘ₗ rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M) =
      blockOp w (RM w M) (KfullParity N w M) := by
  refine LinearMap.ext fun Ψ => ?_
  funext y
  apply Subtype.ext
  show _ = ((∑ x, KfullParity N w M y x • RM w M (Ψ x) : Vw w) : ℂ[X])
  rw [← keyParity N w M y Ψ]
  simp only [LinearMap.coe_comp, Function.comp_apply, iVParity, rVParity,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [blockOp]
lemma iVParity_restrict (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w)
    (Φ : VNParity N w) :
    iVParity N w ((actN N w M).restrict h Φ) =
      blockOp w (RM w M) (K1 N M) (iVParity N w Φ) := by
  funext y
  apply Subtype.ext
  show (actN N w M Φ.1) y =
    ((∑ x, K1 N M y x • RM w M (iVParity N w Φ x) : Vw w) : ℂ[X])
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : rowAct N x M = y <;>
    simp [K1, hx, RM_coe, iVParity]
lemma restrict_eq_parity (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w) :
    (actN N w M).restrict h =
      rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M) ∘ₗ iVParity N w := by
  refine LinearMap.ext fun Φ => ?_
  have hi := congrArg (rVParity N w) (iVParity_restrict N w M h Φ)
  rw [← LinearMap.comp_apply (rVParity N w) (iVParity N w),
    rVParity_iVParity] at hi
  simpa using hi
theorem trace_restrict_actNParity (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w) :
    LinearMap.trace ℂ (VNParity N w) ((actN N w M).restrict h) =
      (∑ y, KfullParity N w M y y) *
        (symTrace w M.trace M.det : ℂ) := by
  rw [restrict_eq_parity N w M h, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (iVParity N w)
      (rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M)),
    iVParity_rVParity_blockOp, trace_blockOp]
  congr 1
  exact trace_polyActW w M
theorem trace_restrict_VNParity (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) :
    LinearMap.trace ℂ (VNParity N w)
      (restrictOp (VNParity N w) (algActN N w ξ)) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) *
          ((∑ y, KfullParity N w M y y) *
            (symTrace w M.trace M.det : ℂ)) := by
  have hunit : ∀ M ∈ ξ.coeff.support,
      IsUnit ((M.det : ℤ) : ZMod N) := by
    intro M hM
    rw [hS M hM, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime m N).2 hm
  have hM : ∀ M ∈ ξ.coeff.support, ∀ x ∈ VNParity N w,
      actN N w M x ∈ VNParity N w :=
    fun M hMs x hx => actN_mem_VNParity N w M (hunit M hMs) x hx
  have hξ : ∀ x ∈ VNParity N w,
      algActN N w ξ x ∈ VNParity N w := by
    intro x hx
    simp only [algActN, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun M hMs =>
      Submodule.smul_mem _ _ (hM M hMs x hx)
  have happ : ∀ (f : FunN N →ₗ[ℂ] FunN N)
      (h : ∀ x ∈ VNParity N w, f x ∈ VNParity N w)
      (x : VNParity N w),
      ((restrictOp (VNParity N w) f x : VNParity N w) : FunN N) = f x := by
    intro f h x
    simp [restrictOp, dite_eq_left h]
  have hres : restrictOp (VNParity N w) (algActN N w ξ) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) • restrictOp (VNParity N w) (actN N w M) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [happ _ hξ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul, algActN]
    refine Finset.sum_congr rfl fun M hMs => ?_
    rw [happ _ (hM M hMs)]
  rw [hres, map_sum]
  refine Finset.sum_congr rfl fun M hMs => ?_
  rw [map_smul, restrictOp, dite_eq_left (hM M hMs),
    trace_restrict_actNParity N w M _, smul_eq_mul]
end RamanujanPeterssonNebentypus.ParityTrVN
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
lemma pScal_mul (s : ℕ) (M : Mat2) : pScal s * M = (s : ℤ) • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two]
lemma coeff_hk_pScal_mul_smul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (M : Mat2) :
    (hk (pScal s) * ξ).coeff ((s : ℤ) • M) = ξ.coeff M := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_eq_mul_coeff M, one_mul]
  intro m' _
  rw [pScal_mul]
  exact ⟨fun h => smul_right_injective _ hs0 h, fun h => by rw [h]⟩
lemma coeff_hk_pScal_mul_of_not (s : ℕ) (ξ : HeckeAlg) (M' : Mat2)
    (h : ¬ ∃ M : Mat2, M' = (s : ℤ) • M) : (hk (pScal s) * ξ).coeff M' = 0 := by
  rw [hk, MonoidAlgebra.of_apply]
  exact MonoidAlgebra.single_mul_apply_of_not_exists_mul _ _ (by
    rintro ⟨d, hd⟩; exact h ⟨d, by rw [hd, pScal_mul]⟩)
lemma support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) :
    (hk (pScal s) * ξ).coeff.support = ξ.coeff.support.image (fun M => (s : ℤ) • M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  ext M'
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro h
    by_cases hex : ∃ M : Mat2, M' = (s : ℤ) • M
    · obtain ⟨M, rfl⟩ := hex
      exact ⟨M, by rwa [← coeff_hk_pScal_mul_smul s hs], rfl⟩
    · exact absurd (coeff_hk_pScal_mul_of_not s ξ M' hex) h
  · rintro ⟨M, hM, rfl⟩
    rwa [coeff_hk_pScal_mul_smul s hs]
lemma supportedDet_hk_pScal_mul (s m : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (h : SupportedDet m ξ) :
    SupportedDet (s ^ 2 * m) (hk (pScal s) * ξ) := by
  intro M' hM'
  rw [support_hk_pScal_mul s hs, Finset.mem_image] at hM'
  obtain ⟨M, hM, rfl⟩ := hM'
  rw [Matrix.det_fin_two] at *
  have := h M hM
  rw [Matrix.det_fin_two] at this
  push_cast
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← this]; ring
lemma sum_support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) {α : Type*} [AddCommMonoid α]
    (f : Mat2 → ℚ → α) :
    ∑ M' ∈ (hk (pScal s) * ξ).coeff.support, f M' ((hk (pScal s) * ξ).coeff M') =
      ∑ M ∈ ξ.coeff.support, f ((s : ℤ) • M) (ξ.coeff M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [support_hk_pScal_mul s hs, Finset.sum_image (fun a _ b _ h => smul_right_injective _ hs0 h)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [coeff_hk_pScal_mul_smul s hs]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceRaw
section
section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open ParityTrVN
theorem trace_opVParity_raw
    (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) *
          ((∑ y, KfullParity N w ((s : ℤ) • M) y y) *
            (symTrace w ((s : ℤ) • M).trace
              ((s : ℤ) • M).det : ℂ))) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  have hsm : (s ^ 2 * m).Coprime N :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hs) hm
  have hS' :=
    supportedDet_hk_pScal_mul s m hs1 ξ hS
  rw [trace_opVParity_eq N w m hm1 hm s hs ξ hS hA hB,
    trace_restrict_VNParity N w (s ^ 2 * m) hsm _ hS',
    sum_support_hk_pScal_mul s hs1 ξ
      (fun M' c =>
        (c : ℂ) *
          ((∑ y, KfullParity N w M' y y) *
            (symTrace w M'.trace M'.det : ℂ)))]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.FixN
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
lemma matN_mul_fx (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  simpa [matN] using (Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom (ZMod N)))
lemma matN_neg_fx (N : ℕ) (A : Mat2) : matN N (-A) = -matN N A := by
  ext i j; simp [matN]
lemma matN_one_fx (N : ℕ) : matN N (1 : Mat2) = 1 := by
  ext i j; simp [matN, Matrix.one_apply]
lemma rowAct_mul_fx (N : ℕ) (v : PVec N) (A B : Mat2) :
    rowAct N (rowAct N v A) B = rowAct N v (A * B) := by
  simp [rowAct, matN_mul_fx, Matrix.vecMul_vecMul]
lemma rowAct_one_fx (N : ℕ) (v : PVec N) : rowAct N v 1 = v := by
  simp [rowAct, matN_one_fx]
lemma rowAct_neg_left (N : ℕ) (v : PVec N) (A : Mat2) :
    rowAct N (-v) A = -rowAct N v A := by
  simp [rowAct, Matrix.neg_vecMul]
lemma rowAct_neg_right (N : ℕ) (v : PVec N) (A : Mat2) :
    rowAct N v (-A) = -rowAct N v A := by
  simp [rowAct, matN_neg_fx, Matrix.vecMul_neg]
def rowActHom (N : ℕ) (A : Mat2) : PVec N →+ PVec N where
  toFun v := rowAct N v A
  map_zero' := by simp [rowAct]
  map_add' v w := by simp [rowAct, Matrix.add_vecMul]
lemma rowAct_inv_left (N : ℕ) (v : PVec N) (A B : Mat2) (h : A * B = 1) :
    rowAct N (rowAct N v A) B = v := by
  rw [rowAct_mul_fx, h, rowAct_one_fx]
lemma addOrderOf_rowAct (N : ℕ) (v : PVec N) (A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    addOrderOf (rowAct N v A) = addOrderOf v := by
  have hinj : Function.Injective (rowActHom N A) := fun x y hxy => by
    have := congrArg (fun z => rowAct N z B) hxy
    change rowAct N (rowAct N x A) B = rowAct N (rowAct N y A) B at this
    simpa only [rowAct_inv_left N _ A B h1] using this
  exact addOrderOf_injective (rowActHom N A) hinj v
open Classical in
lemma fixN_conj_aux (N : ℕ) [NeZero N] (M A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    #{v : PVec N | addOrderOf v = N ∧
        (rowAct N v (B * M * A) = v ∨ rowAct N v (B * M * A) = -v)} =
      #{v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} := by
  have key : ∀ u : PVec N, (rowAct N (rowAct N u A) (B * M * A) = rowAct N u A ∨
      rowAct N (rowAct N u A) (B * M * A) = -rowAct N u A) ↔
      (rowAct N u M = u ∨ rowAct N u M = -u) := by
    intro u
    have e : rowAct N (rowAct N u A) (B * M * A) = rowAct N (rowAct N u M) A := by
      rw [rowAct_mul_fx, rowAct_mul_fx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have inj : ∀ x y : PVec N, rowAct N x A = rowAct N y A → x = y := fun x y hxy => by
      have := congrArg (fun z => rowAct N z B) hxy
      simpa [rowAct_inv_left N _ A B h1] using this
    rw [e]
    constructor
    · rintro (h | h)
      · exact Or.inl (inj _ _ h)
      · exact Or.inr (inj _ _ (by rw [h, rowAct_neg_left]))
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, rowAct_neg_left])
  refine Finset.card_nbij' (fun v => rowAct N v B) (fun v => rowAct N v A) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨by rw [addOrderOf_rowAct N v B A h2 h1]; exact hv.1, ?_⟩
    rw [← key, rowAct_inv_left N v B A h2]
    exact hv.2
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    refine ⟨by rw [addOrderOf_rowAct N u A B h1 h2]; exact hu.1, ?_⟩
    rw [key]
    exact hu.2
  · intro v _
    exact rowAct_inv_left N v B A h2
  · intro u _
    exact rowAct_inv_left N u A B h1
open Classical in
lemma fixN_conj (N : ℕ) [NeZero N] (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixN N ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) = fixN N M := by
  unfold fixN
  rw [fixN_conj_aux N M γ.1 (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 (sl_mul_inv γ)
    (sl_inv_mul γ)]
open Classical in
lemma fixN_neg (N : ℕ) [NeZero N] (M : Mat2) : fixN N (-M) = fixN N M := by
  unfold fixN
  congr 1
  refine congrArg _ (Finset.filter_congr fun v _ => ?_)
  rw [rowAct_neg_right]
  constructor
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inr (neg_eq_iff_eq_neg.1 h)⟩
    · exact ⟨h0, Or.inl (neg_inj.1 h)⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inr (by rw [h])⟩
    · exact ⟨h0, Or.inl (by rw [h, neg_neg])⟩
lemma smul_conj (s : ℤ) (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    s • ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) =
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * (s • M) * γ.1 := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
lemma fixN_smul_pmConj (N : ℕ) [NeZero N] (s : ℤ) {M M' : Mat2} (h : PMConj M M') :
    fixN N (s • M') = fixN N (s • M) := by
  obtain ⟨γ, h | h⟩ := h
  · rw [h, smul_conj, fixN_conj]
  · rw [h, smul_neg, smul_conj, fixN_neg, fixN_conj]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityClassKernel
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Finset
open RamanujanPeterssonGeneral
open ParityTrVN
def fixNDir (N : ℕ) [NeZero N] (negative : Bool) (M : Mat2) : ℕ :=
  #{v : PVec N |
    addOrderOf v = N ∧
      rowAct N v M = if negative then -v else v}
abbrev fixNPos (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  fixNDir N false M
abbrev fixNNeg (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  fixNDir N true M
def fixNParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : ℂ :=
  ((fixNPos N M : ℂ) + centralScalar w * (fixNNeg N M : ℂ)) / 2
theorem sum_KfullParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    ∑ y, KfullParity N w M y y = fixNParity N w M := by
  classical
  have hpoint : ∀ y : PVec N,
      KfullParity N w M y y =
        ((if addOrderOf y = N ∧ rowAct N y M = y then 1 else 0) +
          centralScalar w *
            (if addOrderOf y = N ∧ rowAct N y M = -y then 1 else 0)) / 2 := by
    intro y
    by_cases hy : addOrderOf y = N <;>
      simp [KfullParity, hy]
  rw [show (∑ y, KfullParity N w M y y) =
      ∑ y,
        ((if addOrderOf y = N ∧ rowAct N y M = y then 1 else 0) +
          centralScalar w *
            (if addOrderOf y = N ∧ rowAct N y M = -y then 1 else 0)) / 2 by
      exact Finset.sum_congr rfl fun y _ => hpoint y]
  unfold fixNParity fixNPos fixNNeg fixNDir
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_boole
        (R := ℂ)
        (fun x : PVec N => addOrderOf x = N ∧ rowAct N x M = x)
        Finset.univ)
  · rw [← Finset.mul_sum]
    congr 1
    simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_boole
        (R := ℂ)
        (fun x : PVec N => addOrderOf x = N ∧ rowAct N x M = -x)
        Finset.univ)
theorem fixNDir_conj_aux (N : ℕ) [NeZero N] (negative : Bool)
    (M A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    fixNDir N negative (B * M * A) = fixNDir N negative M := by
  classical
  have hinj : ∀ x y : PVec N, rowAct N x A = rowAct N y A → x = y :=
    fun x y hxy => by
      have h := congrArg (fun z => rowAct N z B) hxy
      simpa [rowAct_inv_left N _ A B h1] using h
  have key : ∀ u : PVec N,
      (rowAct N (rowAct N u A) (B * M * A) =
          if negative then -(rowAct N u A) else rowAct N u A) ↔
        (rowAct N u M = if negative then -u else u) := by
    intro u
    have e :
        rowAct N (rowAct N u A) (B * M * A) =
          rowAct N (rowAct N u M) A := by
      rw [rowAct_mul_fx, rowAct_mul_fx, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [e]
    constructor
    · intro h
      apply hinj
      rw [h]
      cases negative <;> simp [rowAct_neg_left]
    · intro h
      rw [h]
      cases negative <;> simp [rowAct_neg_left]
  unfold fixNDir
  refine Finset.card_nbij' (fun v => rowAct N v B)
    (fun v => rowAct N v A) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hv ⊢
    refine ⟨by
      rw [addOrderOf_rowAct N v B A h2 h1]
      exact hv.1, ?_⟩
    rw [← key, rowAct_inv_left N v B A h2]
    exact hv.2
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu ⊢
    refine ⟨by
      rw [addOrderOf_rowAct N u A B h1 h2]
      exact hu.1, ?_⟩
    rw [key]
    exact hu.2
  · intro v _
    exact rowAct_inv_left N v B A h2
  · intro u _
    exact rowAct_inv_left N u A B h1
theorem fixNPos_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNPos N (-M) = fixNNeg N M := by
  classical
  unfold fixNPos fixNNeg fixNDir
  congr 1
  apply Finset.filter_congr
  intro v _
  simp [rowAct_neg_mat, neg_eq_iff_eq_neg]
theorem fixNNeg_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNNeg N (-M) = fixNPos N M := by
  classical
  unfold fixNPos fixNNeg fixNDir
  congr 1
  apply Finset.filter_congr
  intro v _
  simp [rowAct_neg_mat]
theorem fixNParity_neg (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    fixNParity N w (-M) = centralScalar w * fixNParity N w M := by
  unfold fixNParity
  rw [fixNPos_neg, fixNNeg_neg]
  field_simp
  calc
    (fixNNeg N M : ℂ) + centralScalar w * (fixNPos N M : ℂ) =
        centralScalar w * (fixNPos N M : ℂ) + (fixNNeg N M : ℂ) := by ring
    _ = centralScalar w * (fixNPos N M : ℂ) +
          (fixNNeg N M : ℂ) * (centralScalar w * centralScalar w) := by
            rw [centralScalar_mul_self, mul_one]
    _ = centralScalar w *
          ((fixNPos N M : ℂ) + (fixNNeg N M : ℂ) * centralScalar w) := by ring
theorem fixNParity_conj (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) =
      fixNParity N w M := by
  unfold fixNParity fixNPos fixNNeg
  rw [fixNDir_conj_aux N false M γ.1
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      (sl_mul_inv γ) (sl_inv_mul γ),
    fixNDir_conj_aux N true M γ.1
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      (sl_mul_inv γ) (sl_inv_mul γ)]
theorem fixNParity_smul_conj (N : ℕ) [NeZero N] (w : ℕ) (s : ℤ)
    (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        (s • ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1)) =
      fixNParity N w (s • M) := by
  rw [smul_conj, fixNParity_conj]
theorem fixNParity_smul_neg_conj (N : ℕ) [NeZero N] (w : ℕ) (s : ℤ)
    (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        (s • (-((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1))) =
      centralScalar w * fixNParity N w (s • M) := by
  rw [smul_neg, smul_conj, fixNParity_neg, fixNParity_conj]
theorem symTrace_neg_parity (w : ℕ) (a q : ℤ) :
    (symTrace w (-a) q : ℂ) =
      centralScalar w * (symTrace w a q : ℂ) := by
  have h : symTrace w (-a) q = (-1 : ℤ) ^ w * symTrace w a q := by
    induction w using Nat.twoStepInduction with
    | zero => simp [symTrace]
    | one => simp [symTrace]
    | more w ih1 ih2 =>
      simp only [symTrace]
      rw [ih1, ih2]
      ring
  rw [h]
  simp [centralScalar]
def gfunParity (N : ℕ) [NeZero N] (w m s : ℕ) (M : Mat2) : ℂ :=
  (symTrace w M.trace m : ℂ) *
    fixNParity N w ((s : ℤ) • M)
theorem gfunParity_pmConj (N : ℕ) [NeZero N] (w m s : ℕ)
    {M M' : Mat2} (h : PMConj M M') :
    gfunParity N w m s M' = gfunParity N w m s M := by
  unfold gfunParity
  obtain ⟨γ, hpos | hneg⟩ := h
  · rw [hpos, trace_conj, fixNParity_smul_conj]
  · rw [hneg, Matrix.trace_neg, trace_conj, symTrace_neg_parity,
      fixNParity_smul_neg_conj, mul_mul_mul_comm,
      centralScalar_mul_self, one_mul]
theorem trace_opVParity_class_raw
    (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w *
          ∑ M ∈ ξ.coeff.support,
            (ξ.coeff M : ℂ) * gfunParity N w m s M -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  rw [trace_opVParity_raw N w m hm1 hm s hs1 hs ξ hS hA hB]
  have key :
      ∑ M ∈ ξ.coeff.support,
          (ξ.coeff M : ℂ) *
            (fixNParity N w ((s : ℤ) • M) *
              (symTrace w ((s : ℤ) • M).trace
                ((s : ℤ) • M).det : ℂ)) =
        (s : ℂ) ^ w *
          ∑ M ∈ ξ.coeff.support,
            (ξ.coeff M : ℂ) * gfunParity N w m s M := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hd :
        ((s : ℤ) • M).det = ((s : ℤ) ^ 2 * m : ℤ) := by
      rw [Matrix.det_smul, hS M hM]
      simp
    have ht :
        ((s : ℤ) • M).trace = (s : ℤ) * M.trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    rw [hd, ht, symTrace_mul_sq]
    simp only [gfunParity]
    push_cast
    ring
  simp_rw [sum_KfullParity]
  rw [key]
end RamanujanPeterssonNebentypus
end
end
