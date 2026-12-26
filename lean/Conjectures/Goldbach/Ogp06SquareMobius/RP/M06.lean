import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M03
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M04
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M05

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M06.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeRelAlg
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem hk_mul_hk_hr (A B : Mat2) : hk A * hk B = hk (A * B) := by
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
theorem pmSpan_mul_left_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : a * x ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [mul_sub, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.mul_neg]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
theorem pmSpan_mul_right_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : x * a ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [sub_mul, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.neg_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
theorem PMEq.refl' (x : HeckeAlg) : PMEq x x := by simp [PMEq]
theorem PMEq.of_eq {x y : HeckeAlg} (h : x = y) : PMEq x y := by simp [PMEq, h]
theorem PMEq.symm' {x y : HeckeAlg} (h : PMEq x y) : PMEq y x := by
  have := neg_mem h; simpa [PMEq] using this
theorem PMEq.trans' {x y z : HeckeAlg} (h : PMEq x y) (h' : PMEq y z) : PMEq x z := by
  have := add_mem h h'; simpa [PMEq] using this
theorem PMEq.add' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x + x') (y + y') := by
  have := add_mem h h'; unfold PMEq; convert this using 1; abel
theorem PMEq.sub' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x - x') (y - y') := by
  have := sub_mem h h'; unfold PMEq; convert this using 1; abel
theorem PMEq.mul_left' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (a * x) (a * y) := by
  have := pmSpan_mul_left_hr a h; simpa [PMEq, mul_sub] using this
theorem PMEq.mul_right' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (x * a) (y * a) := by
  have := pmSpan_mul_right_hr a h; simpa [PMEq, sub_mul] using this
theorem PMEq.smul' (c : ℚ) {x y : HeckeAlg} (h : PMEq x y) : PMEq (c • x) (c • y) := by
  have := Submodule.smul_mem _ c h; simpa [PMEq, smul_sub] using this
theorem pScal_mul_comm (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem hk_pScal_comm (s : ℕ) (x : HeckeAlg) : hk (pScal s) * x = x * hk (pScal s) := by
  induction x using MonoidAlgebra.induction_on with
  | of A => rw [hk_mul_hk_hr, hk_mul_hk_hr, pScal_mul_comm]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
theorem propA_iff (n : ℕ) (ξ : HeckeAlg) :
    PropA n ξ ↔ ∃ etaVar : HeckeAlg,
      PMEq ((1 - hk matS) * ξ) (heckeInfty n * (1 - hk matS) + (1 - hk matT) * etaVar) := by
  unfold PropA PMEq
  refine exists_congr fun etaVar => ?_
  have : (1 - hk matS) * ξ - (heckeInfty n * (1 - hk matS) + (1 - hk matT) * etaVar) =
      (1 - hk matS) * ξ - heckeInfty n * (1 - hk matS) - (1 - hk matT) * etaVar := by abel
  rw [this]
theorem propA_mul_aux {T₁ T₂ ξ₁ ξ₂ : HeckeAlg}
    (h₁ : ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * ξ₁) (T₁ * (1 - hk matS) + (1 - hk matT) * etaVar))
    (h₂ : ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * ξ₂) (T₂ * (1 - hk matS) + (1 - hk matT) * etaVar))
    (hT : ∃ θ : HeckeAlg, PMEq (T₁ * (1 - hk matT)) ((1 - hk matT) * θ)) :
    ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * (ξ₁ * ξ₂))
      (T₁ * T₂ * (1 - hk matS) + (1 - hk matT) * etaVar) := by
  obtain ⟨η₁, h₁⟩ := h₁
  obtain ⟨η₂, h₂⟩ := h₂
  obtain ⟨θ, hθ⟩ := hT
  refine ⟨θ * η₂ + η₁ * ξ₂, ?_⟩
  have e1 := PMEq.mul_right' ξ₂ h₁
  have e2 := (PMEq.mul_left' T₁ h₂)
  have e3 := PMEq.mul_right' η₂ hθ
  refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * ξ₁ * ξ₂) (by noncomm_ring)) ?_
  refine PMEq.trans' e1 ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * ((1 - hk matS) * ξ₂) + (1 - hk matT) * (η₁ * ξ₂))
    (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' e2 (PMEq.refl' _)) ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * T₂ * (1 - hk matS) + T₁ * (1 - hk matT) * η₂
    + (1 - hk matT) * (η₁ * ξ₂)) (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' (PMEq.add' (PMEq.refl' _) e3) (PMEq.refl' _)) ?_
  exact PMEq.of_eq (by noncomm_ring)
theorem pzT_of_pos {n : ℕ} (hn : 1 ≤ n) : pzT n = pzElem n hn := by simp [pzT, hn]
theorem pzT_supported {n : ℕ} (hn : 1 ≤ n) : SupportedDet n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_supported n hn
theorem pzT_propA {n : ℕ} (hn : 1 ≤ n) : PropA n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propA n hn
theorem pzT_propB {n : ℕ} (hn : 1 ≤ n) : PropB (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propB n hn
theorem supportedDet_mul {a b : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet b y) : SupportedDet (a * b) (x * y) := by
  classical
  intro M hM
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hM
  unfold Finsupp.sum at hM
  obtain ⟨A, hA, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  obtain ⟨B, hB, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  by_cases hAB : A * B = M
  · subst hAB
    rw [Matrix.det_mul, hx A hA, hy B hB]; push_cast; rfl
  · simp [hAB] at h3
theorem supportedDet_sub_hr {a : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet a y) : SupportedDet a (x - y) := by
  classical
  intro M hM
  rw [MonoidAlgebra.coeff_sub] at hM
  rcases Finset.mem_union.1 (Finsupp.support_sub hM) with h | h
  exacts [hx M h, hy M h]
theorem supportedDet_smul {a : ℕ} (c : ℚ) {x : HeckeAlg} (hx : SupportedDet a x) :
    SupportedDet a (c • x) := fun M hM => hx M (by rw [MonoidAlgebra.coeff_smul] at hM; exact Finsupp.support_smul hM)
theorem supportedDet_hk_pScal (s : ℕ) : SupportedDet (s * s) (hk (pScal s)) := by
  intro M hM
  have : M = pScal s := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hM
  subst this
  simp [pScal, Matrix.det_fin_two]
theorem pzT_pow_zeta (p : ℕ) [Fact p.Prime] (m : ℕ) :
    SupportedDet (p ^ (m + 2)) (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) ∧
    ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m)))) ((1 - hk matT) * etaVar) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∀ k, 1 ≤ p ^ k := fun k => Nat.one_le_pow _ _ hp.pos
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨?_, ?_⟩
  · refine supportedDet_sub_hr (supportedDet_sub_hr ?_ (pzT_supported (h1 _))) ?_
    · have := supportedDet_mul (pzT_supported (h1 (m + 1))) (pzT_supported hp1)
      convert this using 1; ring
    · refine supportedDet_smul _ ?_
      have := supportedDet_mul (supportedDet_hk_pScal p) (pzT_supported (h1 m))
      convert this using 1; ring
  · obtain ⟨a1, hA1⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 1)))
    obtain ⟨a2, hA2⟩ := (propA_iff _ _).1 (pzT_propA hp1)
    obtain ⟨a3, hA3⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 2)))
    obtain ⟨a4, hA4⟩ := (propA_iff _ _).1 (pzT_propA (h1 m))
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T (p ^ (m + 1)) (h1 _)
    obtain ⟨b, hb⟩ := propA_mul_aux ⟨a1, hA1⟩ ⟨a2, hA2⟩ ⟨θ, hθ⟩
    obtain ⟨c, hc⟩ := heckeInfty_prime_pow_mul p m
    have hb' := PMEq.mul_right' (1 - hk matS) hc
    have hcen : (1 - hk matS) * (hk (pScal p) * pzT (p ^ m)) =
        hk (pScal p) * ((1 - hk matS) * pzT (p ^ m)) := by
      have hc1 : (1 - hk matS) * hk (pScal p) = hk (pScal p) * (1 - hk matS) := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
      rw [← mul_assoc, hc1, mul_assoc]
    have e4 := PMEq.mul_left' (hk (pScal p)) hA4
    refine ⟨b - a3 - (p : ℚ) • (hk (pScal p) * a4) + c * (1 - hk matS), ?_⟩
    have f1 := PMEq.sub' (PMEq.sub' hb hA3) (PMEq.smul' (p : ℚ) (PMEq.trans' (PMEq.of_eq hcen) e4))
    have hv : hk (pScal p) * (1 - hk matT) = (1 - hk matT) * hk (pScal p) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p) -
      (1 - hk matS) * pzT (p ^ (m + 2)) - (p : ℚ) • ((1 - hk matS) * (hk (pScal p) * pzT (p ^ m))))
      (by rw [mul_sub, mul_sub, mul_smul_comm])) ?_
    refine PMEq.trans' f1 ?_
    have g1 := PMEq.mul_right' (1 - hk matS) hc
    have g2 := PMEq.sub' (PMEq.sub' (PMEq.add' g1 (PMEq.refl' ((1 - hk matT) * b)))
      (PMEq.refl' (heckeInfty (p ^ (m + 2)) * (1 - hk matS) + (1 - hk matT) * a3)))
      (PMEq.refl' ((p : ℚ) • (hk (pScal p) * (heckeInfty (p ^ m) * (1 - hk matS) +
        (1 - hk matT) * a4))))
    refine PMEq.trans' g2 (PMEq.of_eq ?_)
    have hh : hk (pScal p) * ((1 - hk matT) * a4) = (1 - hk matT) * (hk (pScal p) * a4) := by
      rw [← mul_assoc, hv, mul_assoc]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_sub, ← mul_assoc, mul_one, one_mul] at hh ⊢
    rw [sub_right_inj.1 hh]
    abel
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeRelOp
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def Pres (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : Prop :=
  (∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w) ∧ (∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w)
theorem WN_le_VN (N : ℕ) [NeZero N] (w : ℕ) : WN N w ≤ VN N w :=
  le_trans inf_le_left inf_le_left
namespace Pres
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem mul (hw : Even w) {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w etaVar) :
    Pres N w (ξ * etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_mul N w ξ etaVar Φ (WN_le_VN N w hΦ)]; exact hη.1 _ (hξ.1 _ hΦ)
  · have h1 := CN_le_WN N w hw hΦ
    rw [algActN_mul N w ξ etaVar Φ (WN_le_VN N w h1)]; exact hη.2 _ (hξ.2 _ hΦ)
theorem add {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w etaVar) : Pres N w (ξ + etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_add, LinearMap.add_apply]; exact add_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_add, LinearMap.add_apply]; exact add_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)
theorem smul (c : ℚ) {ξ : HeckeAlg} (hξ : Pres N w ξ) : Pres N w (c • ξ) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.1 _ hΦ)
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.2 _ hΦ)
theorem sub {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w etaVar) : Pres N w (ξ - etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)
end Pres
theorem opV_mk {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg} (h : Pres N w ξ)
    (Φ : WN N w) :
    opV N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk (p := CNW N w) ⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ := by
  classical
  have hW : ∀ x ∈ WN N w, algActN N w ξ x ∈ WN N w := h.1
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) := by
    intro x hx
    simp only [restrictOp, dite_eq_left hW, Submodule.mem_comap, LinearMap.restrict_apply]
    exact h.2 _ hx
  unfold opV
  rw [dite_eq_left hle, Submodule.mapQ_apply]
  simp only [restrictOp, dite_eq_left hW]
  rfl
theorem opV_eq_zero_of_kill {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg}
    (h : Pres N w ξ) (hk : ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0) : opV N w ξ = 0 := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw h]
  have : (⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ : WN N w) = 0 := Subtype.ext (hk Φ Φ.2)
  rw [this]; rfl
theorem opV_mul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w etaVar) : opV N w (ξ * etaVar) = opV N w etaVar ∘ₗ opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.mul hw hη)]
  simp only [LinearMap.comp_apply]
  rw [opV_mk hw hξ, opV_mk hw hη]
  congr 1
  exact Subtype.ext (algActN_mul N w ξ etaVar Φ (WN_le_VN N w Φ.2))
theorem opV_add {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w etaVar) : opV N w (ξ + etaVar) = opV N w ξ + opV N w etaVar := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.add hη), LinearMap.add_apply, opV_mk hw hξ, opV_mk hw hη,
    ← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (by simp [algActN_add])
theorem opV_smul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) (c : ℚ) {ξ : HeckeAlg}
    (hξ : Pres N w ξ) : opV N w (c • ξ) = (c : ℂ) • opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.smul c), LinearMap.smul_apply, opV_mk hw hξ, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])
theorem opV_sub {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ etaVar : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w etaVar) : opV N w (ξ - etaVar) = opV N w ξ - opV N w etaVar := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.sub hη), LinearMap.sub_apply, opV_mk hw hξ, opV_mk hw hη,
    ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp [algActN_sub])
theorem opV_congr {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ etaVar : HeckeAlg}
    (hξ : Pres N w ξ) (hη : Pres N w etaVar) (h : ∀ Φ ∈ WN N w, algActN N w ξ Φ = algActN N w etaVar Φ) :
    opV N w ξ = opV N w etaVar := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw hξ, opV_mk hw hη]
  congr 1
  exact Subtype.ext (h Φ Φ.2)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeRelRec
section
section
namespace RamanujanPeterssonGeneral
theorem heckeRec_abstract {A : Type*} [Ring A] [Algebra ℂ A] (p : ℂ) (q : ℕ → A) (c : A)
    (H : ℕ → A) (hq0 : q 0 = 1) (hcomm : q 1 * c = c * q 1)
    (hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + p • (c * q j))
    (H0 : H 0 = (2 : ℂ) • 1) (H1 : H 1 = q 1)
    (Hrec : ∀ j, H (j + 2) = q 1 * H (j + 1) - p • (c * H j)) :
    ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) := by
  have key : ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) ∧
      H (n + 3) = q (n + 3) - p • (c * q (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have k0 : q 1 * q 1 = q 2 + p • (c * q 0) := hK 0
      have k1 : q 1 * q 2 = q 3 + p • (c * q 1) := hK 1
      have h2 : H 2 = q 2 - p • (c * q 0) := by
        rw [Hrec 0, H1, H0, hq0]
        rw [hq0] at k0
        simp only [mul_smul_comm, mul_one] at k0 ⊢
        rw [k0]
        module
      refine ⟨h2, ?_⟩
      show H 3 = q 3 - p • (c * q 1)
      rw [Hrec 1, H1, h2, hq0]
      simp only [mul_sub, mul_smul_comm, mul_one, hcomm]
      rw [k1]
      module
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show H (n + 4) = q (n + 4) - p • (c * q (n + 2))
      have e1 := ih.1
      have e2 := ih.2
      have k1 : q 1 * q (n + 3) = q (n + 4) + p • (c * q (n + 2)) := hK (n + 2)
      have k0 : q 1 * q (n + 1) = q (n + 2) + p • (c * q n) := hK n
      have h4 : H (n + 4) = q 1 * H (n + 3) - p • (c * H (n + 2)) := Hrec (n + 2)
      have : q 1 * (c * q (n + 1)) = c * q (n + 2) + p • (c * (c * q n)) := by
        rw [← mul_assoc, hcomm, mul_assoc, k0, mul_add, mul_smul_comm]
      rw [h4, e1, e2]
      simp only [mul_sub, mul_smul_comm]
      rw [k1, this]
      module
  exact fun n => (key n).1
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeRel
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section aux
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem pres_pzT_pow (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    Pres N w (pzT (p ^ j)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ j).Coprime N := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact ⟨algActN_mem_WN N w hw _ hc _ (pzT_supported h1) (pzT_propB h1),
    algActN_mem_CN N w hw _ h1 hc _ (pzT_supported h1) (pzT_propA h1)⟩
theorem pres_pScal (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Pres N w (hk (pScal p)) := by
  have hc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  exact ⟨algActN_pScal_mem_WN N w hw p hc, algActN_pScal_mem_CN N w hw p hc⟩
theorem supportedDet_hk {M : Mat2} {n : ℕ} (h : M.det = n) : SupportedDet n (hk M) := by
  intro A hA
  have : A = M := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hA
  rw [this]; exact h
theorem pzT_one_act (hw : Even w) : ∀ Φ ∈ WN N w, algActN N w (pzT 1) Φ = Φ := by
  intro Φ hΦ
  have h1 : (1 : ℕ) ≥ 1 := le_rfl
  obtain ⟨a, ha⟩ := (propA_iff _ _).1 (pzT_propA (le_refl 1))
  rw [heckeInfty_one] at ha
  have hS : SupportedDet 1 (pzT 1 - 1) := by
    refine supportedDet_sub_hr (pzT_supported (le_refl 1)) ?_
    have : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
    rw [this]; exact supportedDet_hk (by simp)
  have hη : ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * (pzT 1 - 1)) ((1 - hk matT) * etaVar) := by
    refine ⟨a, ?_⟩
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * pzT 1 - (1 - hk matS)) (by noncomm_ring)) ?_
    have := PMEq.sub' ha (PMEq.refl' (1 * (1 - hk matS)))
    refine PMEq.trans' (PMEq.sub' ha (PMEq.refl' (1 - hk matS))) (PMEq.of_eq ?_)
    noncomm_ring
  have := algActN_eq_zero_of_one_sub_S N w hw 1 le_rfl (Nat.coprime_one_left N) _ hS hη Φ hΦ
  rw [algActN_sub, LinearMap.sub_apply, algActN_one N w Φ (WN_le_VN N w hΦ)] at this
  exact sub_eq_zero.1 this
theorem pzT_zeta_kill (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    ∀ Φ ∈ WN N w, algActN N w (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) Φ = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hS, hη⟩ := pzT_pow_zeta p m
  have hc : (p ^ (m + 2)).Coprime N :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact algActN_eq_zero_of_one_sub_S N w hw _ (Nat.one_le_pow _ _ hp.pos) hc _ hS hη
end aux
section main
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem opV_pzT_one (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    opV N w (pzT (p ^ 0)) = LinearMap.id := by
  rw [pow_zero]
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  have h1 : Pres N w (pzT 1) := by simpa using pres_pzT_pow hw p hpN 0
  rw [opV_mk hw h1]
  have : (⟨algActN N w (pzT 1) Φ, h1.1 Φ Φ.2⟩ : WN N w) = Φ := Subtype.ext (pzT_one_act (N := N) hw Φ Φ.2)
  rw [this]; rfl
theorem opV_hk_mul (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    opV N w (hk (pScal p) * pzT (p ^ j)) = opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) ∧
    opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) =
      opV N w (pzT (p ^ j)) * opV N w (hk (pScal p)) := by
  have h1 := pres_pScal (N := N) (w := w) hw p hpN
  have h2 := pres_pzT_pow (N := N) hw p hpN j
  have e1 := opV_mul hw h2 h1
  have e2 := opV_mul hw h1 h2
  rw [← Module.End.mul_eq_comp] at e1 e2
  rw [hk_pScal_comm] at e2
  exact ⟨by rw [hk_pScal_comm]; exact e1, e1.symm.trans e2⟩
theorem opV_K (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    opV N w (pzT p) * opV N w (pzT (p ^ (m + 1))) =
      opV N w (pzT (p ^ (m + 2))) + (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ m)) := by
  have hA := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 1)
  have hB : Pres N w (pzT p) := by simpa using pres_pzT_pow (N := N) (w := w) hw p hpN 1
  have hC := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 2)
  have hD := (pres_pScal (N := N) (w := w) hw p hpN).mul hw (pres_pzT_pow hw p hpN m)
  have hAB := hA.mul hw hB
  have hz := opV_eq_zero_of_kill hw ((hAB.sub hC).sub (hD.smul (p : ℚ))) (pzT_zeta_kill hw p hpN m)
  rw [opV_sub hw (hAB.sub hC) (hD.smul (p : ℚ)), opV_sub hw hAB hC, opV_smul hw _ hD,
    opV_mul hw hA hB, Rat.cast_natCast, sub_sub, sub_eq_zero] at hz
  rw [Module.End.mul_eq_comp]; exact hz
theorem heckeSeq_eq (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set q : ℕ → Module.End ℂ (VMod N w) := fun j => opV N w (pzT (p ^ j)) with hq
  set c : Module.End ℂ (VMod N w) := opV N w (hk (pScal p)) with hc
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • c := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  have hX : ∀ j, opV N w (hk (pScal p) * pzT (p ^ j)) = c * q j := fun j =>
    (opV_hk_mul hw p hpN j).1
  have hcomm : ∀ j, q j * c = c * q j := fun j => ((opV_hk_mul hw p hpN j).2).symm
  have hq1 : opV N w (pzT p) = q 1 := by simp only [hq, pow_one]
  have hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + (p : ℂ) • (c * q j) := by
    intro j
    have := opV_K hw p hpN j
    rw [hX j, hq1] at this
    exact this
  have hk1 : ((p : ℂ) ^ (((w : ℤ) + 2) - 1)) * ((p : ℂ) ^ w)⁻¹ = p := by
    have : ((w : ℤ) + 2) - 1 = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, pow_succ]
    field_simp
  have Hrec : ∀ j, heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 2) =
      q 1 * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 1) -
        (p : ℂ) • (c * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) j) := by
    intro j
    rw [heckeSeq, hD, hq1, LinearMap.smul_comp, smul_smul, hk1]
    rfl
  have key := heckeRec_abstract (A := Module.End ℂ (VMod N w)) (p : ℂ) q c
    (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2))
    (opV_pzT_one hw p hpN) (hcomm 1) hK
    (by simp [heckeSeq]; rfl) (by simp [heckeSeq, hq1]) Hrec j
  rw [key, hX]
end main
theorem heckeSeq_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) :=
  heckeSeq_eq hw p hpN n hn
theorem commute_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) : Commute (opV N w (pzT p)) (opV N w (Dalg p w)) := by
  have h := (opV_hk_mul hw p hpN 1).2
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • opV N w (hk (pScal p)) := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  rw [hD]
  refine Commute.smul_right ?_ _
  rw [pow_one] at h
  exact h.symm
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.EichlerGamma1Eigen
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
private theorem posDet_oneSubS_gamma1_eigen : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
theorem Pfam₁_eigen {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (hN : 5 ≤ N) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAtχ f p c)
    (ξ : HeckeAlg) (hS : SupportedDet p ξ) (hA : PropA p ξ) :
    algActN N w ξ (Pfam₁ w f) =
      ((χ p)⁻¹ * c) • Pfam₁ w f := by
  obtain ⟨etaVar, hη⟩ := hA
  have hξ : PosDet ξ := PosDet.of_supportedDet
    (Fact.out : p.Prime).one_lt.le hS
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam₁_algActN w f ξ hξ y z hz]
  have step : algActF N w ((1 - hk matS) * ξ) (Fm₁ f) y z =
      algActF N w (heckeInfty p * (1 - hk matS)) (Fm₁ f) y z := by
    have h1 := algActF_pmEq_of_centralParity N w hη (Fm₁ f)
      (Fm₁_centralParity f hχ) y z
    rw [algActF_sub,
      algActF_one_sub_T_mul N w etaVar _ (Fm₁_T f) (Fm₁_zero f)] at h1
    linear_combination h1
  rw [step, algActF_mul N w _ _ _ y z
    (posDet_oneSubS_gamma1_eigen.jj hz)]
  have hs : algActF N w (1 - hk matS)
      (algActF N w (heckeInfty p) (Fm₁ f)) y z =
      algActF N w (1 - hk matS)
        (fun x t => ((χ p)⁻¹ * c) * Fm₁ f x t) y z :=
    algActF_congr N w _ _ _ y z
      (fun M hM x => Fm₁_hecke f hN p hpN c he x _)
  rw [hs, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f y z hz]
theorem chi_unitOfCoprime_inv {N p : ℕ} (χ : DirichletCharacter ℂ N)
    (hcop : p.Coprime N) :
    χ (((ZMod.unitOfCoprime p hcop)⁻¹ : (ZMod N)ˣ) : ZMod N) =
      (χ p)⁻¹ := by
  simp [Units.val_inv_eq_inv_val, ZMod.coe_unitOfCoprime, map_inv₀]
theorem Pfam₁_diamond {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    algActN N w (hk (pScal p)) (Pfam₁ w f) =
      ((p : ℂ) ^ w * (χ p)⁻¹) • Pfam₁ w f := by
  have hξ : PosDet (hk (pScal p)) :=
    PosDet.hk (by
      rw [det_pScal]
      have := (Fact.out : p.Prime).pos
      positivity)
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam₁_algActN w f _ hξ y z hz]
  have e : (1 - hk matS) * hk (pScal p) =
      hk (pScal p) * (1 - hk matS) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, pScal_commute]
  rw [e, algActF_mul N w _ _ _ y z
    (posDet_oneSubS_gamma1_eigen.jj hz)]
  let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹
  have hu : χ (u : ZMod N) = (χ p)⁻¹ := by
    exact chi_unitOfCoprime_inv χ hcop
  have hs : algActF N w (1 - hk matS)
      (algActF N w (hk (pScal p)) (Fm₁ f)) y z =
      algActF N w (1 - hk matS)
        (fun x t => ((p : ℂ) ^ w * (χ p)⁻¹) * Fm₁ f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => by
      rw [algActF_hk, Fm₁_pScal p hpN f x]
      rw [hu])
  rw [hs, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f y z hz]
theorem opVParity_mk (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w)
    (hC : ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w)
    (Φ : WNParity N w) :
    opVParity N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk
        (⟨algActN N w ξ Φ, hW Φ Φ.2⟩ : WNParity N w) := by
  have hres : restrictOp (WNParity N w) (algActN N w ξ) =
      (algActN N w ξ).restrict hW := by
    unfold restrictOp
    rw [dite_eq_left hW]
  have hle : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) (algActN N w ξ)) := by
    intro Φ' hΦ'
    rw [Submodule.mem_comap, hres]
    exact hC _ hΦ'
  unfold opVParity
  rw [dite_eq_left hle, Submodule.mapQ_apply, hres]
  rfl
private theorem opVParity_smul (N : ℕ) [NeZero N] (w : ℕ)
    (r : ℚ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w)
    (hC : ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w) :
    opVParity N w (r • ξ) = (r : ℂ) • opVParity N w ξ := by
  have hWr : ∀ Φ ∈ WNParity N w,
      algActN N w (r • ξ) Φ ∈ WNParity N w := by
    intro Φ hΦ
    rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hW Φ hΦ)
  have hCr : ∀ Φ ∈ CNParity N w,
      algActN N w (r • ξ) Φ ∈ CNParity N w := by
    intro Φ hΦ
    rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hC Φ hΦ)
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ hWr hCr, LinearMap.smul_apply,
    opVParity_mk N w ξ hW hC, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])
theorem commute_opVParity (N : ℕ) [NeZero N] (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Commute (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  have hS := pzT_supported hp1
  have hA := pzT_propA hp1
  have hB := pzT_propB hp1
  have hWp := algActN_mem_WNParity N w p hcop (pzT p) hS hB
  have hCp := algActN_mem_CNParity N w p hp1 hcop (pzT p) hS hA
  have hWs := algActN_pScal_mem_WNParity N w p hcop
  have hCs := algActN_pScal_mem_CNParity N w p hcop
  have hraw : Commute (opVParity N w (pzT p))
      (opVParity N w (hk (pScal p))) := by
    rw [commute_iff_eq]
    change (opVParity N w (pzT p)).comp
        (opVParity N w (hk (pScal p))) =
      (opVParity N w (hk (pScal p))).comp
        (opVParity N w (pzT p))
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      opVParity_mk N w _ hWs hCs, opVParity_mk N w _ hWp hCp,
      opVParity_mk N w _ hWp hCp, opVParity_mk N w _ hWs hCs]
    congr 1
    exact Subtype.ext
      (algActN_comm_pScal_parity N w p (pzT p) Φ Φ.2.1.1).symm
  have hD : opVParity N w (Dalg p w) =
      (((p : ℂ) ^ w)⁻¹) • opVParity N w (hk (pScal p)) := by
    have hs := opVParity_smul N w (((p : ℚ) ^ w)⁻¹)
      (hk (pScal p)) hWs hCs
    rw [Dalg, hs]
    push_cast
    rfl
  rw [hD]
  exact hraw.smul_right _
theorem exists_eigen_opVParity (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) {χ : DirichletCharacter ℂ N}
    (hχ : χ (-1) = centralScalar w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (hf : f.toCuspForm ≠ 0) (he : IsHeckeEigenformAtχ f p c) :
    ∃ v : VModParity N w, v ≠ 0 ∧
      opVParity N w (pzT p) v = ((χ p)⁻¹ * c) • v ∧
      opVParity N w (Dalg p w) v = (χ p)⁻¹ • v := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  let Φ : WNParity N w := ⟨Pfam₁ w f, Pfam₁_mem_WNParity w f hχ⟩
  refine ⟨Submodule.Quotient.mk Φ, ?_, ?_, ?_⟩
  · intro hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact Pfam₁_not_mem_CNParity N hN w f hf hz
  · have hS := pzT_supported hp1
    have hA := pzT_propA hp1
    have hB := pzT_propB hp1
    rw [opVParity_mk N w _
      (algActN_mem_WNParity N w p hcop _ hS hB)
      (algActN_mem_CNParity N w p hp1 hcop _ hS hA),
      ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (Pfam₁_eigen f hχ hN p hpN c he _ hS hA)
  · have hW := algActN_pScal_mem_WNParity N w p hcop
    have hC := algActN_pScal_mem_CNParity N w p hcop
    have hD : opVParity N w (Dalg p w) =
        (((p : ℂ) ^ w)⁻¹) • opVParity N w (hk (pScal p)) := by
      have hs := opVParity_smul N w (((p : ℚ) ^ w)⁻¹)
        (hk (pScal p)) hW hC
      rw [Dalg, hs]
      push_cast
      rfl
    rw [hD, LinearMap.smul_apply, opVParity_mk N w _ hW hC,
      ← Submodule.Quotient.mk_smul]
    congr 1
    refine Subtype.ext ?_
    change (((p : ℂ) ^ w)⁻¹) •
        algActN N w (hk (pScal p)) (Pfam₁ w f) =
      (χ p)⁻¹ • Pfam₁ w f
    rw [Pfam₁_diamond f hχ p hpN, smul_smul]
    have hp0 : (p : ℂ) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWLinAlg
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Module LinearMap
theorem trace_comap_eq_trw {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Submodule ℂ E}
    (hAB : A ≤ B) (f : E →ₗ[ℂ] E) (hB : ∀ x ∈ B, f x ∈ B) (hA : ∀ x ∈ A, f x ∈ A) :
    LinearMap.trace ℂ (A.comap B.subtype)
        ((f.restrict hB).restrict (p := A.comap B.subtype) (q := A.comap B.subtype)
          (fun x hx => hA x hx)) =
      LinearMap.trace ℂ A (f.restrict hA) := by
  let e : (A.comap B.subtype) ≃ₗ[ℂ] A := Submodule.comapSubtypeEquivOfLe hAB
  rw [← LinearMap.trace_conj' _ e]
  congr 1
theorem trace_eq_inf_add_quot_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (A B : Submodule ℂ M) (f : M →ₗ[ℂ] M)
    (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ x ∈ B, f x ∈ A)
    (hK : A ⊔ B ≤ (A ⊔ B).comap f) (hC : ∀ x ∈ A ⊓ B, f x ∈ A ⊓ B) :
    LinearMap.trace ℂ M f =
      LinearMap.trace ℂ (A ⊓ B : Submodule ℂ M) (f.restrict hC) +
        LinearMap.trace ℂ (M ⧸ (A ⊔ B)) ((A ⊔ B).mapQ (A ⊔ B) f hK) := by
  rw [trace_eq_restrict_add_mapQ (A ⊔ B) f hK]
  congr 1
  set K := A ⊔ B with hKdef
  let A' : Submodule ℂ K := A.comap K.subtype
  let B' : Submodule ℂ K := B.comap K.subtype
  have hK' : ∀ x ∈ K, f x ∈ K := fun x hx => hK hx
  have hAB' : ∀ x ∈ A', f.restrict hK' x ∈ B' := fun x hx => hAB x hx
  have hBA' : ∀ x ∈ B', f.restrict hK' x ∈ A' := fun x hx => hBA x hx
  have htop : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    have : (⟨x, hx⟩ : K) = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem_sup (show (⟨a, _⟩ : K) ∈ A' from ha) (show (⟨b, _⟩ : K) ∈ B' from hb)
  have hC' : ∀ x ∈ A' ⊓ B', f.restrict hK' x ∈ A' ⊓ B' := fun x hx => hC x hx
  have key := trace_inf_eq_trace A' B' (f.restrict hK') hAB' hBA' htop hC'
  have hle : A ⊓ B ≤ K := fun x hx => Submodule.mem_sup_left hx.1
  have hcomap : A' ⊓ B' = (A ⊓ B).comap K.subtype := by
    ext x; rfl
  rw [← key]
  let e : (A' ⊓ B' : Submodule ℂ K) ≃ₗ[ℂ] (A ⊓ B : Submodule ℂ M) :=
    (LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)
  rw [← LinearMap.trace_conj' ((f.restrict hK').restrict hC') e]
  congr 1
theorem trace_mapQ_of_functional_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (h : LinearMap.ker l ≤ (LinearMap.ker l).comap f) :
    LinearMap.trace ℂ (M ⧸ LinearMap.ker l) ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) = c := by
  let e : (M ⧸ LinearMap.ker l) ≃ₗ[ℂ] ℂ := l.quotKerEquivOfSurjective hl
  rw [← LinearMap.trace_conj' _ e]
  have : (e : (M ⧸ LinearMap.ker l) →ₗ[ℂ] ℂ) ∘ₗ ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) ∘ₗ
      (e.symm : ℂ →ₗ[ℂ] (M ⧸ LinearMap.ker l)) = c • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, hx⟩ := hl z
    subst hx
    have : e.symm (l x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [this, e, hf]
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, this]
  simp
theorem trace_mapQ_of_functional_ker_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (K : Submodule ℂ M) (hKe : K = LinearMap.ker l)
    (h : K ≤ K.comap f) : LinearMap.trace ℂ (M ⧸ K) (K.mapQ K f h) = c := by
  subst hKe
  exact trace_mapQ_of_functional_trw l hl f c hf h
theorem trace_restrict_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] {p q : Submodule ℂ M}
    (h : p = q) (T : M →ₗ[ℂ] M) (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    LinearMap.trace ℂ p (T.restrict hp) = LinearMap.trace ℂ q (T.restrict hq) := by
  subst h; rfl
theorem trace_eq_ker_add_trw {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (ψ : M →ₗ[ℂ] N) (hψ : Function.Surjective ψ) (g : M →ₗ[ℂ] M)
    (f : N →ₗ[ℂ] N) (h : ∀ x, ψ (g x) = f (ψ x)) :
    LinearMap.trace ℂ M g =
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict (p := LinearMap.ker ψ) (q := LinearMap.ker ψ)
        (fun x hx => by
          simp only [LinearMap.mem_ker] at hx ⊢
          rw [h, hx, map_zero])) +
      LinearMap.trace ℂ N f := by
  have hk : LinearMap.ker ψ ≤ (LinearMap.ker ψ).comap g := fun x hx => by
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    rw [h, hx, map_zero]
  rw [trace_eq_restrict_add_mapQ (LinearMap.ker ψ) g hk]
  congr 1
  let e : (M ⧸ LinearMap.ker ψ) ≃ₗ[ℂ] N := ψ.quotKerEquivOfSurjective hψ
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := hψ z
  have : e.symm (ψ x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [e, LinearEquiv.conj_apply, this, h]
theorem trace_of_subsingleton_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [Subsingleton M]
    (f : M →ₗ[ℂ] M) : LinearMap.trace ℂ M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWAlg
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section PM
theorem mul_mem_pmSpan_trw (c x : HeckeAlg) (hx : x ∈ pmSpan) : c * x ∈ pmSpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, rfl⟩ := hx
    induction c using MonoidAlgebra.induction_on with
    | of L =>
      refine Submodule.subset_span ⟨L * M, ?_⟩
      rw [mul_sub, ← map_mul, ← map_mul, mul_neg]
    | add a b ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
theorem PMEq.mul_left_trw {x y : HeckeAlg} (c : HeckeAlg) (h : PMEq x y) : PMEq (c * x) (c * y) := by
  unfold PMEq at *
  rw [← mul_sub]
  exact mul_mem_pmSpan_trw c _ h
theorem pScal_mul_comm_trw (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem hk_pScal_mul_comm_trw (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M => rw [← map_mul, ← map_mul, pScal_mul_comm_trw]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
end PM
section Alg
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem algActN_zero_trw : algActN N w 0 = 0 := by
  simp [algActN]
theorem algActN_neg_trw (ξ : HeckeAlg) : algActN N w (-ξ) = -algActN N w ξ := by
  have : -ξ = (-1 : ℚ) • ξ := by simp
  rw [this, algActN_smul, Rat.cast_neg, Rat.cast_one]
  exact neg_one_smul ℂ (algActN N w ξ)
theorem algActN_sub_trw (ξ etaVar : HeckeAlg) :
    algActN N w (ξ - etaVar) = algActN N w ξ - algActN N w etaVar := by
  rw [sub_eq_add_neg, algActN_add, algActN_neg_trw, sub_eq_add_neg]
theorem algActN_of_pmEq_zero_trw (hw : Even w) {ξ : HeckeAlg} (h : PMEq ξ 0) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = 0 := by
  rw [algActN_pmEq N w hw h Φ hΦ, algActN_zero_trw]; rfl
theorem algActN_one_sub_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) (M : Mat2) :
    algActN N w (1 - hk M) Φ = Φ - actN N w M Φ := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_one N w Φ hΦ, algActN_hk]
theorem algActN_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ ∈ VN N w := by
  unfold algActN
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (actN_mem_VN N w hw M ?_ Φ hΦ)
  rw [hS M hM]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm
theorem actN_pScal_mem_VN_trw (hw : Even w) (s : ℕ) (hs : s.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w (pScal s) Φ ∈ VN N w := by
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have : (pScal s).det = (s : ℤ) * s := by simp [pScal, Matrix.det_fin_two]
  rw [this]
  have hu := (ZMod.isUnit_iff_coprime s N).2 hs
  simpa using hu.mul hu
theorem algActN_scal_mul_trw (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ = algActN N w ξ (actN N w (pScal s) Φ) := by
  rw [algActN_mul N w _ _ Φ hΦ, algActN_hk]
end Alg
def coeffSum_trw (ξ : HeckeAlg) : ℚ := ∑ M ∈ ξ.coeff.support, ξ.coeff M
noncomputable def epsHom_trw : HeckeAlg →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Mat2 1
theorem epsHom_eq_trw (ξ : HeckeAlg) : epsHom_trw ξ = coeffSum_trw ξ := by
  unfold epsHom_trw coeffSum_trw
  rw [MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]
theorem polyActW_zero_coeff_trw (M : Mat2) (P : ℂ[X]) :
    polyActW 0 M P = C (P.coeff 0) := by
  simp [polyActW]
noncomputable def lamN_trw (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] ℂ where
  toFun Φ := ∑ x : PVec N, (Φ x).coeff 0
  map_add' Φ Ψ := by simp [Finset.sum_add_distrib]
  map_smul' c Φ := by simp [Finset.mul_sum]
theorem lamN_actN_trw (N : ℕ) [NeZero N] (M : Mat2) (Φ : FunN N) :
    lamN_trw N (actN N 0 M Φ) = lamN_trw N Φ := by
  change (∑ x : PVec N, (∑ y with rowAct N y M = x, polyActW 0 M (Φ y)).coeff 0) = ∑ x : PVec N, (Φ x).coeff 0
  simp only [finsetSum_coeff, polyActW_zero_coeff_trw,
    coeff_C_zero]
  exact Finset.sum_fiberwise (Finset.univ) (fun x => rowAct N x M) (fun x => (Φ x).coeff 0)
theorem lamN_algActN_trw (N : ℕ) [NeZero N] (ξ : HeckeAlg) (Φ : FunN N) :
    lamN_trw N (algActN N 0 ξ Φ) = (coeffSum_trw ξ : ℂ) * lamN_trw N Φ := by
  unfold algActN
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, lamN_actN_trw, smul_eq_mul, coeffSum_trw]
  push_cast
  rw [Finset.sum_mul]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWAlg
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem algActN_of_pmEq_zero_parity {ξ : HeckeAlg} (h : PMEq ξ 0)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ = 0 := by
  rw [algActN_pmEq_parity N w h Φ hΦ,
    algActN_zero_trw]
  rfl
theorem algActN_one_sub_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w)
    (M : Mat2) :
    algActN N w (1 - hk M) Φ = Φ - actN N w M Φ := by
  rw [algActN_sub_trw, LinearMap.sub_apply,
    algActN_one_parity N w Φ hΦ, algActN_hk]
theorem algActN_mem_VNParity_trw (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ ∈ VNParity N w :=
  algActN_mem_VNParity_of_supp N w m hm ξ hS Φ hΦ
theorem actN_pScal_mem_VNParity_trw (s : ℕ) (hs : s.Coprime N)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w (pScal s) Φ ∈ VNParity N w := by
  refine actN_mem_VNParity N w _ ?_ Φ hΦ
  have hd : (pScal s).det = (s : ℤ) * s := by
    simp [pScal, Matrix.det_fin_two]
  rw [hd]
  have hu := (ZMod.isUnit_iff_coprime s N).2 hs
  simpa using hu.mul hu
theorem algActN_scal_mul_parity (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ =
      algActN N w ξ (actN N w (pScal s) Φ) := by
  rw [algActN_mul_parity N w _ _ Φ hΦ, algActN_hk]
end RamanujanPeterssonNebentypus
end
end
