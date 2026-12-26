import Conjectures.Goldbach.Ogp06SquareMobius.RP.M05
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M07

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M08.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

theorem trIdGroupOgp (M : Type) [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] :
    LinearMap.trace ℂ M LinearMap.id = (Module.finrank ℂ M : ℂ) := LinearMap.trace_id (R:=ℂ) (M:=M)

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWZero
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem epsHom_hk_trw (M : Mat2) : epsHom_trw (hk M) = 1 := by
  simp [epsHom_trw, hk]
theorem coeffSum_hk_trw (M : Mat2) : coeffSum_trw (hk M) = 1 := by
  rw [← epsHom_eq_trw, epsHom_hk_trw]
theorem coeffSum_add_trw (ξ etaVar : HeckeAlg) : coeffSum_trw (ξ + etaVar) = coeffSum_trw ξ + coeffSum_trw etaVar := by
  simp [← epsHom_eq_trw]
theorem coeffSum_one_trw : coeffSum_trw 1 = 1 := by
  simp [← epsHom_eq_trw]
theorem coeffSum_mul_trw (ξ etaVar : HeckeAlg) : coeffSum_trw (ξ * etaVar) = coeffSum_trw ξ * coeffSum_trw etaVar := by
  simp [← epsHom_eq_trw]
section Zero
variable (N : ℕ) [NeZero N]
theorem lamN_eL_trw (x : PVec N) (P : ℂ[X]) : lamN_trw N (eL_trw N x P) = 2 * P.coeff 0 := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by
    funext v; simp [eL_apply_trw]
  rw [this, map_add]
  have h : ∀ y : PVec N, lamN_trw N (Pi.single y P) = P.coeff 0 := by
    intro y
    change (∑ z : PVec N, ((Pi.single y P : FunN N) z).coeff 0) = P.coeff 0
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_apply, hz]
    · simp
  rw [h, h]; ring
theorem Asp_le_ker_lam_trw : Asp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw] at h
  have : (2 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this
theorem Bsp_le_ker_lam_trw : Bsp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw, coeffSum_hk_trw] at h
  have : (3 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this
theorem eL_zero_one_sub_mem_trw (x : PVec N) (hx : addOrderOf x = N) (c : ℂ) :
    eL_trw N ![0, 1] (C c) - eL_trw N x (C c) ∈ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  obtain ⟨g, hg⟩ := exists_sl2_rowAct_trw N x hx
  have hΦ := eL_mem_VN_trw N 0 ![0, 1] (addOrderOf_zero_one_trw N) (C c) (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))
  have h := sub_actN_mem_sup_trw N 0 ⟨0, by simp⟩ g _ hΦ
  rw [actN_eL_trw, hg] at h
  simpa [polyActW_zero_coeff_trw] using h
theorem ker_lam_le_sup_trw : VN N 0 ⊓ LinearMap.ker (lamN_trw N) ≤ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  rintro Φ ⟨hΦ, hl⟩
  set K := Asp_trw N 0 ⊔ Bsp_trw N 0 with hK
  have hc : ∀ x, Φ x = C ((Φ x).coeff 0) := by
    intro x
    have := (hΦ x).1
    rw [mem_degreeLT] at this
    exact eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using this))
  have h1 : ∀ x : PVec N, eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x) ∈ K := by
    intro x
    by_cases hx : addOrderOf x = N
    · rw [hc x]
      exact (neg_sub (eL_trw N ![0,1] (C ((Φ x).coeff 0))) _ ▸ neg_mem
        (eL_zero_one_sub_mem_trw N x hx ((Φ x).coeff 0)))
    · rw [(hΦ x).2.1 hx]; simp
  have h2 : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) ∈ K := by
    have e : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) =
        (1 / 2 : ℂ) • ∑ x : PVec N, (eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, smul_sub, ← eL_sum_trw N 0 Φ hΦ]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => h1 x)
  have h3 : ∑ x, Φ x = 0 := by
    have : ∑ x, Φ x = C (∑ x, (Φ x).coeff 0) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hc x
    rw [this]
    have : ∑ x, (Φ x).coeff 0 = 0 := hl
    rw [this]; simp
  rw [h3, map_zero, smul_zero, sub_zero] at h2
  exact h2
end Zero
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWZero
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N]
@[simp]
theorem centralScalar_zero : centralScalar 0 = 1 := by
  simp [centralScalar]
theorem eLParity_zero_eq (x : PVec N) :
    eLParity N 0 x = eL_trw N x := by
  simp [eLParity, eL_trw, centralScalar]
theorem AParity_zero_eq : AParity N 0 = Asp_trw N 0 := by
  simp only [AParity, Asp_trw,
    VNParity_eq_VN N 0 ⟨0, rfl⟩]
theorem BParity_zero_eq : BParity N 0 = Bsp_trw N 0 := by
  simp only [BParity, Bsp_trw,
    VNParity_eq_VN N 0 ⟨0, rfl⟩]
theorem lamN_eLParity_zero (x : PVec N) (P : ℂ[X]) :
    lamN_trw N (eLParity N 0 x P) = 2 * P.coeff 0 := by
  rw [eLParity_zero_eq]
  exact lamN_eL_trw N x P
theorem AParity_le_ker_lam_zero :
    AParity N 0 ≤ LinearMap.ker (lamN_trw N) := by
  rw [AParity_zero_eq]
  exact Asp_le_ker_lam_trw N
theorem BParity_le_ker_lam_zero :
    BParity N 0 ≤ LinearMap.ker (lamN_trw N) := by
  rw [BParity_zero_eq]
  exact Bsp_le_ker_lam_trw N
theorem eLParity_zero_one_sub_mem (x : PVec N)
    (hx : addOrderOf x = N) (c : ℂ) :
    eLParity N 0 ![0, 1] (C c) - eLParity N 0 x (C c) ∈
      AParity N 0 ⊔ BParity N 0 := by
  rw [eLParity_zero_eq, eLParity_zero_eq,
    AParity_zero_eq, BParity_zero_eq]
  exact eL_zero_one_sub_mem_trw N x hx c
theorem ker_lam_le_sup_parity_zero :
    VNParity N 0 ⊓ LinearMap.ker (lamN_trw N) ≤
      AParity N 0 ⊔ BParity N 0 := by
  rw [VNParity_eq_VN N 0 ⟨0, rfl⟩,
    AParity_zero_eq, BParity_zero_eq]
  exact ker_lam_le_sup_trw N
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWWN
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem restrictOp_eq_trw {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N)
    (h : ∀ x ∈ W, f x ∈ W) : restrictOp W f = f.restrict h := by
  unfold restrictOp
  exact dite_eq_left h
theorem PropB.scal_trw (s : ℕ) {ξ : HeckeAlg} (h : PropB ξ) : PropB (hk (pScal s) * ξ) := by
  obtain ⟨⟨η1, h1⟩, ⟨η2, h2⟩⟩ := h
  refine ⟨⟨hk (pScal s) * η1, ?_⟩, ⟨hk (pScal s) * η2, ?_⟩⟩
  · have := PMEq.mul_left_trw (hk (pScal s)) h1
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matU + hk (matU * matU))] at this
    simpa only [mul_assoc] using this
  · have := PMEq.mul_left_trw (hk (pScal s)) h2
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matS)] at this
    simpa only [mul_assoc] using this
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem scal_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ hΦ]
  exact algActN_mem_VN_trw N w hw m hm ξ hS _ (actN_pScal_mem_VN_trw N w hw s hs Φ hΦ)
theorem scal_A_to_B_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Asp_trw N w) :
    algActN N w ξ' Φ ∈ Bsp_trw N w := by
  obtain ⟨etaVar, hη⟩ := hB.2
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matS) Φ = 0 := hΦ.2
  rw [this, map_zero]
theorem scal_B_to_A_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Bsp_trw N w) :
    algActN N w ξ' Φ ∈ Asp_trw N w := by
  obtain ⟨etaVar, hη⟩ := hB.1
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [this, map_zero]
theorem finiteDimensional_VN_trw : FiniteDimensional ℂ (VN N w) := by
  haveI : ∀ _ : PVec N, Module.Finite ℂ (degreeLT ℂ (w + 1)) := fun _ =>
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (w + 1)).symm
  let φ : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun v => LinearMap.codRestrict (degreeLT ℂ (w + 1))
      ((LinearMap.proj v).comp (VN N w).subtype) (fun Φ => (Φ.2 v).1)
  have hinj : Function.Injective φ := by
    intro Φ Ψ h
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v : ℂ[X])) h
  exact Module.Finite.of_injective φ hinj
theorem mem_sup_comap_trw (x : VN N w) (hx : (x : FunN N) ∈ Asp_trw N w ⊔ Bsp_trw N w) :
    x ∈ (Asp_trw N w).comap (VN N w).subtype ⊔ (Bsp_trw N w).comap (VN N w).subtype := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have : x = (⟨a, ha.1⟩ : VN N w) + ⟨b, hb.1⟩ := Subtype.ext hab.symm
  rw [this]
  exact Submodule.add_mem_sup (show (⟨a, ha.1⟩ : VN N w) ∈ _ from ha)
    (show (⟨b, hb.1⟩ : VN N w) ∈ _ from hb)
theorem scal_mem_WN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) (Φ : FunN N) (hΦ : Φ ∈ WN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ WN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w hΦ)]
  refine algActN_mem_WN N w hw m hm ξ hS hB _ ?_
  have := algActN_pScal_mem_WN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this
theorem scal_mem_CN_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) (Φ : FunN N)
    (hΦ : Φ ∈ CN N w) : algActN N w (hk (pScal s) * ξ) Φ ∈ CN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w (CN_le_WN N w hw hΦ))]
  refine algActN_mem_CN N w hw m hm1 hm ξ hS hA _ ?_
  have := algActN_pScal_mem_CN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this
theorem trace_WN_eq_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (WN N w) (restrictOp (WN N w) (algActN N w (hk (pScal s) * ξ))) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
  haveI := finiteDimensional_VN_trw N w
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hV : ∀ Φ ∈ VN N w, f Φ ∈ VN N w := scal_mem_VN_trw N w hw m hm s hs ξ hS
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hB' := PropB.scal_trw s hB
  rw [restrictOp_eq_trw _ f hV, restrictOp_eq_trw _ f hW]
  set fV := f.restrict hV with hfV
  let AV : Submodule ℂ (VN N w) := (Asp_trw N w).comap (VN N w).subtype
  let BV : Submodule ℂ (VN N w) := (Bsp_trw N w).comap (VN N w).subtype
  have hAB : ∀ x ∈ AV, fV x ∈ BV := fun x hx => scal_A_to_B_trw N w hw hB' hV x hx
  have hBA : ∀ x ∈ BV, fV x ∈ AV := fun x hx => scal_B_to_A_trw N w hw hB' hV x hx
  have hK : AV ⊔ BV ≤ (AV ⊔ BV).comap fV := sup_le
    (fun x hx => Submodule.mem_sup_right (hAB x hx))
    (fun x hx => Submodule.mem_sup_left (hBA x hx))
  have hC : ∀ x ∈ AV ⊓ BV, fV x ∈ AV ⊓ BV := fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_eq_inf_add_quot_trw AV BV fV hAB hBA hK hC
  have heq : AV ⊓ BV = (WN N w).comap (VN N w).subtype := by
    ext x
    rw [WN_eq_inf_trw]
    rfl
  have hcomap : ∀ x ∈ (WN N w).comap (VN N w).subtype, fV x ∈ (WN N w).comap (VN N w).subtype :=
    fun x hx => hW x hx
  have step1 : LinearMap.trace ℂ (AV ⊓ BV : Submodule ℂ (VN N w)) (fV.restrict hC) =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) := by
    rw [trace_restrict_congr_trw heq fV hC hcomap]
    exact trace_comap_eq_trw (WN_le_VN_trw N w) f hV hW
  rw [step1] at key
  have hq : LinearMap.trace ℂ (VN N w ⧸ (AV ⊔ BV)) ((AV ⊔ BV).mapQ (AV ⊔ BV) fV hK) =
      if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      let lV : VN N 0 →ₗ[ℂ] ℂ := (lamN_trw N).comp (VN N 0).subtype
      have hsurj : Function.Surjective lV := by
        intro c
        refine ⟨⟨eL_trw N ![0, 1] (C (c / 2)),
          eL_mem_VN_trw N 0 _ (addOrderOf_zero_one_trw N) _
            (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))⟩, ?_⟩
        show lamN_trw N (eL_trw N ![0, 1] (C (c / 2))) = c
        rw [lamN_eL_trw]; simp; ring
      have hfl : ∀ x, lV (fV x) = (coeffSum_trw ξ : ℂ) * lV x := by
        intro x
        show lamN_trw N (f x) = _
        have e : lV x = lamN_trw N x.1 := rfl
        rw [e, hf, lamN_algActN_trw, coeffSum_mul_trw, coeffSum_hk_trw]
        push_cast
        ring
      have hKe : AV ⊔ BV = LinearMap.ker lV := by
        apply le_antisymm
        · exact sup_le (fun x hx => Asp_le_ker_lam_trw N hx) (fun x hx => Bsp_le_ker_lam_trw N hx)
        · intro x hx
          exact mem_sup_comap_trw N 0 x
            (ker_lam_le_sup_trw N ⟨x.2, hx⟩)
      exact trace_mapQ_of_functional_ker_trw lV hsurj fV _ hfl _ hKe hK
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      have htop : AV ⊔ BV = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_sup_comap_trw N w x (VN_le_sup_of_pos_trw N w hw hw' x.2)
      haveI : Subsingleton (VN N w ⧸ (AV ⊔ BV)) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact trace_of_subsingleton_trw _
  rw [hq] at key
  rw [key]
  ring
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWWN
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem scal_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ VNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ hΦ]
  exact algActN_mem_VNParity_trw N w m hm ξ hS _
    (actN_pScal_mem_VNParity_trw N w s hs Φ hΦ)
theorem scal_AParity_to_BParity {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VNParity N w,
      algActN N w ξ' Φ ∈ VNParity N w)
    (Φ : FunN N) (hΦ : Φ ∈ AParity N w) :
    algActN N w ξ' Φ ∈ BParity N w := by
  obtain ⟨etaVar, hη⟩ := hB.2
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_mul_parity N w _ _ Φ hΦ.1,
    algActN_pmEq_parity N w hη Φ hΦ.1,
    algActN_mul_parity N w _ _ Φ hΦ.1]
  have hk : algActN N w (1 + hk matS) Φ = 0 := hΦ.2
  rw [hk, map_zero]
theorem scal_BParity_to_AParity {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VNParity N w,
      algActN N w ξ' Φ ∈ VNParity N w)
    (Φ : FunN N) (hΦ : Φ ∈ BParity N w) :
    algActN N w ξ' Φ ∈ AParity N w := by
  obtain ⟨etaVar, hη⟩ := hB.1
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_mul_parity N w _ _ Φ hΦ.1,
    algActN_pmEq_parity N w hη Φ hΦ.1,
    algActN_mul_parity N w _ _ Φ hΦ.1]
  have hk : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [hk, map_zero]
theorem finiteDimensional_VNParity : FiniteDimensional ℂ (VNParity N w) := by
  haveI : ∀ _ : PVec N, Module.Finite ℂ (degreeLT ℂ (w + 1)) :=
    fun _ => LinearEquiv.finiteDimensional
      (degreeLTEquiv ℂ (w + 1)).symm
  let φ : VNParity N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun v =>
      LinearMap.codRestrict (degreeLT ℂ (w + 1))
        ((LinearMap.proj v).comp (VNParity N w).subtype)
        (fun Φ => (Φ.2 v).1)
  have hinj : Function.Injective φ := by
    intro Φ Ψ h
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v : ℂ[X])) h
  exact Module.Finite.of_injective φ hinj
theorem mem_sup_comap_parity (x : VNParity N w)
    (hx : (x : FunN N) ∈ AParity N w ⊔ BParity N w) :
    x ∈ (AParity N w).comap (VNParity N w).subtype ⊔
      (BParity N w).comap (VNParity N w).subtype := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have he : x = (⟨a, ha.1⟩ : VNParity N w) +
      ⟨b, hb.1⟩ := Subtype.ext hab.symm
  rw [he]
  exact Submodule.add_mem_sup
    (show (⟨a, ha.1⟩ : VNParity N w) ∈ _ from ha)
    (show (⟨b, hb.1⟩ : VNParity N w) ∈ _ from hb)
theorem scal_mem_WNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hB : PropB ξ)
    (Φ : FunN N) (hΦ : Φ ∈ WNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ WNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ
    (WNParity_le_VNParity N w hΦ)]
  refine algActN_mem_WNParity N w m hm ξ hS hB _ ?_
  have h := algActN_pScal_mem_WNParity N w s hs Φ hΦ
  rwa [algActN_hk] at h
theorem scal_mem_CNParity (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ)
    (Φ : FunN N) (hΦ : Φ ∈ CNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ CNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ
    (WNParity_le_VNParity N w (CNParity_le_WNParity N w hΦ))]
  refine algActN_mem_CNParity N w m hm1 hm ξ hS hA _ ?_
  have h := algActN_pScal_mem_CNParity N w s hs Φ hΦ
  rwa [algActN_hk] at h
theorem trace_WNParity_eq (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (WNParity N w)
      (restrictOp (WNParity N w)
        (algActN N w (hk (pScal s) * ξ))) =
      LinearMap.trace ℂ (VNParity N w)
        (restrictOp (VNParity N w)
          (algActN N w (hk (pScal s) * ξ))) -
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
  haveI := finiteDimensional_VNParity N w
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hV : ∀ Φ ∈ VNParity N w, f Φ ∈ VNParity N w :=
    scal_mem_VNParity N w m hm s hs ξ hS
  have hW : ∀ Φ ∈ WNParity N w, f Φ ∈ WNParity N w :=
    scal_mem_WNParity N w m hm s hs ξ hS hB
  have hB' := PropB.scal_trw s hB
  rw [restrictOp_eq_trw _ f hV, restrictOp_eq_trw _ f hW]
  set fV := f.restrict hV with hfV
  let AV : Submodule ℂ (VNParity N w) :=
    (AParity N w).comap (VNParity N w).subtype
  let BV : Submodule ℂ (VNParity N w) :=
    (BParity N w).comap (VNParity N w).subtype
  have hAB : ∀ x ∈ AV, fV x ∈ BV :=
    fun x hx => scal_AParity_to_BParity N w hB' hV x hx
  have hBA : ∀ x ∈ BV, fV x ∈ AV :=
    fun x hx => scal_BParity_to_AParity N w hB' hV x hx
  have hK : AV ⊔ BV ≤ (AV ⊔ BV).comap fV := sup_le
    (fun x hx => Submodule.mem_sup_right (hAB x hx))
    (fun x hx => Submodule.mem_sup_left (hBA x hx))
  have hC : ∀ x ∈ AV ⊓ BV, fV x ∈ AV ⊓ BV :=
    fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_eq_inf_add_quot_trw AV BV fV hAB hBA hK hC
  have heq : AV ⊓ BV =
      (WNParity N w).comap (VNParity N w).subtype := by
    ext x
    rw [WNParity_eq_inf]
    rfl
  have hcomap : ∀ x ∈
      (WNParity N w).comap (VNParity N w).subtype,
      fV x ∈ (WNParity N w).comap (VNParity N w).subtype :=
    fun x hx => hW x hx
  have step1 :
      LinearMap.trace ℂ (AV ⊓ BV : Submodule ℂ (VNParity N w))
          (fV.restrict hC) =
        LinearMap.trace ℂ (WNParity N w) (f.restrict hW) := by
    rw [trace_restrict_congr_trw heq fV hC hcomap]
    exact trace_comap_eq_trw (WNParity_le_VNParity N w) f hV hW
  rw [step1] at key
  have hq :
      LinearMap.trace ℂ (VNParity N w ⧸ (AV ⊔ BV))
          ((AV ⊔ BV).mapQ (AV ⊔ BV) fV hK) =
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
    by_cases hw0 : w = 0
    · subst w
      rw [ite_eq_left rfl]
      let lV : VNParity N 0 →ₗ[ℂ] ℂ :=
        (lamN_trw N).comp (VNParity N 0).subtype
      have hsurj : Function.Surjective lV := by
        intro c
        refine ⟨⟨eLParity N 0 ![0, 1] (C (c / 2)),
          eLParity_mem_VNParity N 0 _ (addOrderOf_zero_one_trw N) _
            (mem_degreeLT.2
              (lt_of_le_of_lt degree_C_le (by norm_num)))⟩, ?_⟩
        show lamN_trw N (eLParity N 0 ![0, 1] (C (c / 2))) = c
        rw [lamN_eLParity_zero]
        simp
        ring
      have hfl : ∀ x,
          lV (fV x) = (coeffSum_trw ξ : ℂ) * lV x := by
        intro x
        show lamN_trw N (f x) = _
        have he : lV x = lamN_trw N x.1 := rfl
        rw [he, hf, lamN_algActN_trw, coeffSum_mul_trw,
          coeffSum_hk_trw]
        push_cast
        ring
      have hKe : AV ⊔ BV = LinearMap.ker lV := by
        apply le_antisymm
        · exact sup_le
            (fun x hx => AParity_le_ker_lam_zero N hx)
            (fun x hx => BParity_le_ker_lam_zero N hx)
        · intro x hx
          exact mem_sup_comap_parity N 0 x
            (ker_lam_le_sup_parity_zero N ⟨x.2, hx⟩)
      exact trace_mapQ_of_functional_ker_trw lV hsurj fV _ hfl _ hKe hK
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      have htop : AV ⊔ BV = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_sup_comap_parity N w x
          (VNParity_le_sup_of_pos N w hw' x.2)
      haveI : Subsingleton (VNParity N w ⧸ (AV ⊔ BV)) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact trace_of_subsingleton_trw _
  rw [hq] at key
  rw [key]
  ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWInv
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N]
theorem matN_mul_trw (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul M M'
theorem matN_det_trw (M : Mat2) : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
  unfold matN
  exact ((Int.castRingHom (ZMod N)).map_det M).symm
theorem rowAct_mul_trw (x : PVec N) (M M' : Mat2) :
    rowAct N (rowAct N x M) M' = rowAct N x (M * M') := by
  simp [rowAct, matN_mul_trw, Matrix.vecMul_vecMul]
variable {N}
theorem rowAct_cancel_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    Matrix.vecMul (rowAct N x M) (matN N M)⁻¹ = x := by
  have h : IsUnit (matN N M).det := by rw [matN_det_trw]; exact hM
  rw [rowAct, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one]
theorem rowAct_inv_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (y : PVec N) :
    rowAct N (Matrix.vecMul y (matN N M)⁻¹) M = y := by
  have h : IsUnit (matN N M).det := by rw [matN_det_trw]; exact hM
  rw [rowAct, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h, Matrix.vecMul_one]
theorem rowAct_injective_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective (fun x => rowAct N x M) := by
  intro x x' h
  have := congrArg (fun y => Matrix.vecMul y (matN N M)⁻¹) h
  simpa [rowAct_cancel_trw hM] using this
theorem addOrderOf_rowAct_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let f : PVec N →+ PVec N := (Matrix.vecMulLinear (matN N M)).toAddMonoidHom
  have hf : Function.Injective f := rowAct_injective_trw hM
  exact addOrderOf_injective f hf x
theorem actN_apply_of_eq_trw (w : ℕ) {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N)
    (z0 y : PVec N) (h : rowAct N z0 M = y) :
    actN N w M Φ y = polyActW w M (Φ z0) := by
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single z0]
  · intro z hz hne
    exfalso
    simp at hz
    exact hne (rowAct_injective_trw hM (hz.trans h.symm))
  · intro hz; simp at hz; exact absurd (by simpa using h) hz
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWInd
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem algActN_finset_sum_trw {ι : Type*} (s : Finset ι) (g : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, g i) = ∑ i ∈ s, algActN N w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero_trw]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]
theorem heckeInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have hdvd : a ∣ m := (Nat.mem_divisors.1 ha).1
  have : (!![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] : Mat2).det = m := by
    rw [Matrix.det_fin_two_of]
    have : (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
    linarith
  rw [this]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm
theorem IndT_actN_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : actN N w matT Q = Q := by
  have := hQ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at this
  exact this
theorem IndT_one_sub_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : algActN N w (1 - hk matT) Q = 0 := by
  rw [algActN_one_sub_trw N w Q hQ.1, IndT_actN_T_trw N w Q hQ, sub_self]
theorem mem_IndT_of_trw (Q : FunN N) (hV : Q ∈ VN N w) (h : algActN N w (1 - hk matT) Q = 0) :
    Q ∈ IndT N w := by
  refine ⟨hV, ?_⟩
  rw [algActN_one_sub_trw N w Q hV, sub_eq_zero] at h
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact h.symm
theorem scalInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (Q : FunN N) (hQ : Q ∈ VN N w) : algActN N w (hk (pScal s) * heckeInfty m) Q ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s _ Q hQ]
  exact heckeInfty_mem_VN_trw N w hw m hm _ (actN_pScal_mem_VN_trw N w hw s hs Q hQ)
theorem scalInfty_mem_IndT_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndT N w := by
  refine mem_IndT_of_trw N w _ (scalInfty_mem_VN_trw N w hw m hm s hs Q hQ.1) ?_
  obtain ⟨etaVar, hη⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := PMEq.mul_left_trw (hk (pScal s)) hη
  have e : hk (pScal s) * ((1 - hk matT) * etaVar) = (1 - hk matT) * (hk (pScal s) * etaVar) := by
    rw [← mul_assoc, hk_pScal_mul_comm_trw s (1 - hk matT), mul_assoc]
  rw [e] at h1
  rw [← algActN_mul N w _ _ Q hQ.1, mul_assoc, algActN_pmEq N w hw h1 Q hQ.1,
    algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]
theorem scal_lc_trw (s : ℕ) (y z : HeckeAlg) :
    y * (hk (pScal s) * z) = hk (pScal s) * (y * z) := by
  rw [← mul_assoc, ← hk_pScal_mul_comm_trw s y, mul_assoc]
theorem scal_rc_trw (s : ℕ) (y z : HeckeAlg) :
    (y * hk (pScal s)) * z = hk (pScal s) * (y * z) := by
  rw [← hk_pScal_mul_comm_trw s y, mul_assoc]
theorem intertwine_alg_trw (s : ℕ) (ξ T etaVar : HeckeAlg) :
    (hk matS - 1) * (hk (pScal s) * ξ) - (hk (pScal s) * T) * (hk matS - 1) =
      -(hk (pScal s) * ((1 - hk matS) * ξ - T * (1 - hk matS) - (1 - hk matT) * etaVar)) -
        (1 - hk matT) * (hk (pScal s) * etaVar) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, scal_lc_trw]
  noncomm_ring
theorem intertwine_trw (hw : Even w) (m : ℕ) (s : ℕ) (ξ : HeckeAlg) (hA : PropA m ξ)
    (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) (algActN N w (hk (pScal s) * heckeInfty m) Q) =
      algActN N w (hk (pScal s) * ξ) (algActN N w (hk matS - 1) Q) := by
  obtain ⟨etaVar, hη⟩ := hA
  rw [← algActN_mul N w _ _ Q hQ.1, ← algActN_mul N w _ _ Q hQ.1]
  have h := intertwine_alg_trw s ξ (heckeInfty m) etaVar
  have hD : hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * etaVar) ∈ pmSpan := mul_mem_pmSpan_trw _ _ hη
  have h0 : algActN N w (hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * etaVar)) Q = 0 := algActN_of_pmEq_zero_trw N w hw (by simpa [PMEq] using hD) Q hQ.1
  have h2 : algActN N w ((1 - hk matT) * (hk (pScal s) * etaVar)) Q = 0 := by
    rw [algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]
  have h3 := congrArg (fun x => algActN N w x Q) h
  simp only [algActN_sub_trw, algActN_neg_trw, LinearMap.sub_apply, LinearMap.neg_apply, h0, h2] at h3
  exact (sub_eq_zero.1 (by simpa using h3)).symm
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWInd
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem heckeInfty_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (heckeInfty m) Φ ∈ VNParity N w :=
  algActN_heckeInfty_mem_VNParity N w m hm Φ hΦ
theorem IndTParity_actN_T (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    actN N w matT Q = Q := by
  have h := hQ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] at h
  exact h
theorem IndTParity_one_sub_T (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (1 - hk matT) Q = 0 := by
  rw [algActN_one_sub_parity N w Q hQ.1,
    IndTParity_actN_T N w Q hQ, sub_self]
theorem mem_IndTParity_of (Q : FunN N) (hV : Q ∈ VNParity N w)
    (h : algActN N w (1 - hk matT) Q = 0) :
    Q ∈ IndTParity N w := by
  refine ⟨hV, ?_⟩
  rw [algActN_one_sub_parity N w Q hV, sub_eq_zero] at h
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact h.symm
theorem scalInfty_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (Q : FunN N)
    (hQ : Q ∈ VNParity N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ VNParity N w := by
  rw [algActN_scal_mul_parity N w s _ Q hQ]
  exact heckeInfty_mem_VNParity N w m hm _
    (actN_pScal_mem_VNParity_trw N w s hs Q hQ)
theorem scalInfty_mem_IndTParity (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndTParity N w := by
  refine mem_IndTParity_of N w _
    (scalInfty_mem_VNParity N w m hm s hs Q hQ.1) ?_
  obtain ⟨etaVar, hη⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := PMEq.mul_left_trw (hk (pScal s)) hη
  have he : hk (pScal s) * ((1 - hk matT) * etaVar) =
      (1 - hk matT) * (hk (pScal s) * etaVar) := by
    rw [← mul_assoc, hk_pScal_mul_comm_trw s (1 - hk matT),
      mul_assoc]
  rw [he] at h1
  rw [← algActN_mul_parity N w _ _ Q hQ.1, mul_assoc,
    algActN_pmEq_parity N w h1 Q hQ.1,
    algActN_mul_parity N w _ _ Q hQ.1,
    IndTParity_one_sub_T N w Q hQ, map_zero]
theorem intertwine_parity (m s : ℕ) (ξ : HeckeAlg) (hA : PropA m ξ)
    (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk matS - 1)
        (algActN N w (hk (pScal s) * heckeInfty m) Q) =
      algActN N w (hk (pScal s) * ξ)
        (algActN N w (hk matS - 1) Q) := by
  obtain ⟨etaVar, hη⟩ := hA
  rw [← algActN_mul_parity N w _ _ Q hQ.1,
    ← algActN_mul_parity N w _ _ Q hQ.1]
  have halg := intertwine_alg_trw s ξ (heckeInfty m) etaVar
  have hD : hk (pScal s) *
      ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
        (1 - hk matT) * etaVar) ∈ pmSpan :=
    mul_mem_pmSpan_trw _ _ hη
  have h0 : algActN N w
      (hk (pScal s) *
        ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
          (1 - hk matT) * etaVar)) Q = 0 :=
    algActN_of_pmEq_zero_parity N w
      (by simpa [PMEq] using hD) Q hQ.1
  have h2 : algActN N w
      ((1 - hk matT) * (hk (pScal s) * etaVar)) Q = 0 := by
    rw [algActN_mul_parity N w _ _ Q hQ.1,
      IndTParity_one_sub_T N w Q hQ, map_zero]
  have h3 := congrArg (fun x => algActN N w x Q) halg
  simp only [algActN_sub_trw, algActN_neg_trw,
    LinearMap.sub_apply, LinearMap.neg_apply, h0, h2] at h3
  exact (sub_eq_zero.1 (by simpa using h3)).symm
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWKer
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem IndT_phi_eq_trw (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_hk, algActN_one N w Q hQ.1]
theorem actN_eq_of_phi_zero_trw (hw : Even w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    actN N w (g : Mat2) Q = Q := by
  rw [IndT_phi_eq_trw N w Q hQ, sub_eq_zero] at h
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h
    · exact IndT_actN_T_trw N w Q hQ
  | one => exact actN_one_trw N w Q hQ.1
  | mul x y _ _ hx hy => rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1, hx, hy]
  | inv x _ hx =>
    calc actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q
        = actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) (actN N w (x : Mat2) Q) := by
          rw [hx]
      _ = actN N w ((x * x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q := by
          rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1]
      _ = Q := by
          rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]; exact actN_one_trw N w Q hQ.1
theorem det_matTN_trw (N : ℕ) : (matTN_trw N).det = 1 := by simp [matTN_trw, Matrix.det_fin_two]
theorem det_matLN_trw (N : ℕ) : (matLN_trw N).det = 1 := by simp [matLN_trw, Matrix.det_fin_two]
theorem IndT_ker_zero_trw (hw : Even w) (hw0 : 0 < w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) : Q = 0 := by
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, det_matTN_trw N⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, det_matLN_trw N⟩
  have h1 := actN_eq_of_phi_zero_trw N w hw Q hQ h gT
  have h2 := actN_eq_of_phi_zero_trw N w hw Q hQ h gL
  funext y
  have e1 := actN_apply_of_eq_trw w (M := matTN_trw N) (by rw [det_matTN_trw]; simp) Q y y
    (rowAct_matTN_trw N y)
  have e2 := actN_apply_of_eq_trw w (M := matLN_trw N) (by rw [det_matLN_trw]; simp) Q y y
    (rowAct_matLN_trw N y)
  have h1' : actN N w (matTN_trw N) Q = Q := h1
  have h2' : actN N w (matLN_trw N) Q = Q := h2
  rw [h1'] at e1
  rw [h2'] at e2
  exact fixed_zero_trw N w (NeZero.ne N) hw0 (Q y) (hQ.1 y).1 e1.symm e2.symm
open Classical in
noncomputable def uPrim_trw : FunN N := fun y => if addOrderOf y = N then 1 else 0
theorem uPrim_mem_VN_trw : uPrim_trw N ∈ VN N w := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · unfold uPrim_trw
    split_ifs
    · rw [mem_degreeLT]; simp; exact_mod_cast Nat.succ_pos w
    · exact zero_mem _
  · intro h; simp [uPrim_trw, h]
  · simp [uPrim_trw]
theorem actN_uPrim_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    actN N 0 M (uPrim_trw N) = uPrim_trw N := by
  funext y
  rw [actN_apply_of_eq_trw 0 hM (uPrim_trw N) (Matrix.vecMul y (matN N M)⁻¹) y (rowAct_inv_trw hM y),
    polyActW_zero_coeff_trw]
  have hord := addOrderOf_rowAct_trw hM (Matrix.vecMul y (matN N M)⁻¹)
  rw [rowAct_inv_trw hM y] at hord
  have : uPrim_trw N (Matrix.vecMul y (matN N M)⁻¹) = uPrim_trw N y := by
    simp only [uPrim_trw, hord]
  rw [this]
  unfold uPrim_trw
  split_ifs <;> simp
theorem uPrim_mem_IndT_trw : uPrim_trw N ∈ IndT N 0 := by
  refine ⟨uPrim_mem_VN_trw N 0, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact actN_uPrim_trw N (M := matT) (by simp [matT, Matrix.det_fin_two])
theorem uPrim_phi_trw : algActN N 0 (hk matS - 1) (uPrim_trw N) = 0 := by
  rw [IndT_phi_eq_trw N 0 _ (uPrim_mem_IndT_trw N), sub_eq_zero]
  exact actN_uPrim_trw N (M := matS) (by simp [matS, Matrix.det_fin_two])
theorem uPrim_ne_zero_trw : uPrim_trw N ≠ 0 := by
  intro h
  have := congrFun h ![0, 1]
  simp [uPrim_trw, addOrderOf_zero_one_trw N] at this
theorem IndT_ker_zero_const_trw (Q : FunN N) (hQ : Q ∈ IndT N 0)
    (h : algActN N 0 (hk matS - 1) Q = 0) : ∃ c : ℂ, Q = c • uPrim_trw N := by
  refine ⟨(Q ![0, 1]).coeff 0, ?_⟩
  funext y
  by_cases hy : addOrderOf y = N
  · obtain ⟨g, hg⟩ := exists_sl2_rowAct_trw N y hy
    have hg1 := actN_eq_of_phi_zero_trw N 0 ⟨0, rfl⟩ Q hQ h g
    have e := actN_apply_of_eq_trw 0 (M := (g : Mat2)) (by rw [Matrix.SpecialLinearGroup.det_coe]; simp) Q ![0, 1] y hg
    rw [hg1, polyActW_zero_coeff_trw] at e
    rw [e]
    simp [uPrim_trw, hy, smul_eq_C_mul]
  · rw [(hQ.1 y).2.1 hy]
    simp [uPrim_trw, hy]
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWKer
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem IndTParity_phi_eq (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_hk,
    algActN_one_parity N w Q hQ.1]
theorem actN_eq_of_phi_zero_parity (Q : FunN N)
    (hQ : Q ∈ IndTParity N w)
    (h : algActN N w (hk matS - 1) Q = 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    actN N w (g : Mat2) Q = Q := by
  rw [IndTParity_phi_eq N w Q hQ, sub_eq_zero] at h
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h
    · exact IndTParity_actN_T N w Q hQ
  | one =>
    exact actN_one_parity N w Q hQ.1
  | mul x y _ _ hx hy =>
    rw [Matrix.SpecialLinearGroup.coe_mul,
      actN_mul_parity N w _ _ Q hQ.1, hx, hy]
  | inv x _ hx =>
    calc
      actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q =
          actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)
            (actN N w (x : Mat2) Q) := by rw [hx]
      _ = actN N w
          ((x * x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q := by
        rw [Matrix.SpecialLinearGroup.coe_mul,
          actN_mul_parity N w _ _ Q hQ.1]
      _ = Q := by
        rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
        exact actN_one_parity N w Q hQ.1
theorem IndTParity_ker_zero (hw0 : 0 < w) (Q : FunN N)
    (hQ : Q ∈ IndTParity N w)
    (h : algActN N w (hk matS - 1) Q = 0) : Q = 0 := by
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matTN_trw N, det_matTN_trw N⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matLN_trw N, det_matLN_trw N⟩
  have h1 := actN_eq_of_phi_zero_parity N w Q hQ h gT
  have h2 := actN_eq_of_phi_zero_parity N w Q hQ h gL
  funext y
  have e1 := actN_apply_of_eq_trw w (M := matTN_trw N)
    (by rw [det_matTN_trw]; simp) Q y y (rowAct_matTN_trw N y)
  have e2 := actN_apply_of_eq_trw w (M := matLN_trw N)
    (by rw [det_matLN_trw]; simp) Q y y (rowAct_matLN_trw N y)
  have h1' : actN N w (matTN_trw N) Q = Q := h1
  have h2' : actN N w (matLN_trw N) Q = Q := h2
  rw [h1'] at e1
  rw [h2'] at e2
  exact fixed_zero_trw N w (NeZero.ne N) hw0 (Q y) (hQ.1 y).1
    e1.symm e2.symm
theorem uPrim_mem_VNParity_zero : uPrim_trw N ∈ VNParity N 0 := by
  rw [VNParity_eq_VN N 0 ⟨0, rfl⟩]
  exact uPrim_mem_VN_trw N 0
theorem uPrim_mem_IndTParity_zero : uPrim_trw N ∈ IndTParity N 0 := by
  rw [IndTParity_eq_IndT N 0 ⟨0, rfl⟩]
  exact uPrim_mem_IndT_trw N
theorem uPrim_phi_parity_zero :
    algActN N 0 (hk matS - 1) (uPrim_trw N) = 0 :=
  uPrim_phi_trw N
theorem IndTParity_ker_zero_const (Q : FunN N)
    (hQ : Q ∈ IndTParity N 0)
    (h : algActN N 0 (hk matS - 1) Q = 0) :
    ∃ c : ℂ, Q = c • uPrim_trw N := by
  have hQ' : Q ∈ IndT N 0 := by
    rw [← IndTParity_eq_IndT N 0 ⟨0, rfl⟩]
    exact hQ
  exact IndT_ker_zero_const_trw N Q hQ' h
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWCN
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N]
theorem algActN_heckeInfty_uPrim_trw (m : ℕ) (hm : m.Coprime N) :
    algActN N 0 (heckeInfty m) (uPrim_trw N) = ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • uPrim_trw N := by
  unfold heckeInfty
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  have : ∀ a ∈ m.divisors, (algActN N 0 (∑ b ∈ Finset.range (m / a),
      hk !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)])) (uPrim_trw N) = ((m / a : ℕ) : ℂ) • uPrim_trw N := by
    intro a ha
    rw [algActN_finset_sum_trw, LinearMap.sum_apply]
    have hdvd : a ∣ m := (Nat.mem_divisors.1 ha).1
    have hu : ∀ b ∈ Finset.range (m / a),
        (algActN N 0 (hk !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)])) (uPrim_trw N) = uPrim_trw N := by
      intro b _
      rw [algActN_hk]
      refine actN_uPrim_trw N ?_
      have : (!![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] : Mat2).det = m := by
        rw [Matrix.det_fin_two_of]
        have : (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
        linarith
      rw [this]
      simpa using (ZMod.isUnit_iff_coprime m N).2 hm
    rw [Finset.sum_congr rfl hu, Finset.sum_const, Finset.card_range]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul]
  congr 1
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d)]
  push_cast
  rfl
theorem algActN_scalInfty_uPrim_trw (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N) :
    algActN N 0 (hk (pScal s) * heckeInfty m) (uPrim_trw N) =
      ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • uPrim_trw N := by
  rw [algActN_scal_mul_trw N 0 s _ _ (uPrim_mem_VN_trw N 0)]
  have : actN N 0 (pScal s) (uPrim_trw N) = uPrim_trw N := by
    refine actN_uPrim_trw N ?_
    have hdet : (pScal s).det = (s : ℤ) * s := by simp [pScal, Matrix.det_fin_two]
    rw [hdet]
    have hu := (ZMod.isUnit_iff_coprime s N).2 hs
    simpa using hu.mul hu
  rw [this, algActN_heckeInfty_uPrim_trw N m hm]
variable (w : ℕ)
theorem IndT_le_VN_trw : IndT N w ≤ VN N w := fun _ h => h.1
theorem trace_CN_eq_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    LinearMap.trace ℂ (CN N w) (restrictOp (CN N w) (algActN N w (hk (pScal s) * ξ))) =
      bdryTr N w s m - if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (IndT N w) := Submodule.finiteDimensional_of_le (IndT_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hCN : ∀ x ∈ CN N w, f x ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hInd : ∀ x ∈ IndT N w, algActN N w (hk (pScal s) * heckeInfty m) x ∈ IndT N w :=
    scalInfty_mem_IndT_trw N w hw m hm1 hm s hs
  rw [restrictOp_eq_trw _ f hCN]
  unfold bdryTr
  rw [restrictOp_eq_trw _ _ hInd]
  set g := (algActN N w (hk (pScal s) * heckeInfty m)).restrict hInd with hg
  let ψ : IndT N w →ₗ[ℂ] CN N w := (algActN N w (hk matS - 1)).restrict (p := IndT N w)
    (q := CN N w) (fun x hx => Submodule.mem_map_of_mem hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcomm : ∀ x, ψ (g x) = (f.restrict hCN) (ψ x) := by
    intro x
    apply Subtype.ext
    exact intertwine_trw N w hw m s ξ hA x.1 x.2
  have key := trace_eq_ker_add_trw ψ hψ g (f.restrict hCN) hcomm
  have kt : ∀ hkk : (∀ x ∈ LinearMap.ker ψ, g x ∈ LinearMap.ker ψ),
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict hkk) =
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
    intro hkk
    have hker : ∀ x : LinearMap.ker ψ, algActN N w (hk matS - 1) x.1.1 = 0 := by
      intro x
      have := x.2
      rw [LinearMap.mem_ker] at this
      exact congrArg Subtype.val this
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      let u' : LinearMap.ker ψ := ⟨⟨uPrim_trw N, uPrim_mem_IndT_trw N⟩, by
        rw [LinearMap.mem_ker]; exact Subtype.ext (uPrim_phi_trw N)⟩
      have hne : u' ≠ 0 := by
        intro h
        exact uPrim_ne_zero_trw N (congrArg (fun x : LinearMap.ker ψ => x.1.1) h)
      have hmul : ∀ v : LinearMap.ker ψ, ∃ c : ℂ, c • u' = v := by
        intro v
        obtain ⟨c, hc⟩ := IndT_ker_zero_const_trw N v.1.1 v.1.2 (hker v)
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
      have hfin : Module.finrank ℂ (LinearMap.ker ψ) = 1 :=
        (finrank_eq_one_iff_of_nonzero' u' hne).2 hmul
      have hgu : g.restrict hkk u' = ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • u' := by
        apply Subtype.ext; apply Subtype.ext
        exact algActN_scalInfty_uPrim_trw N m hm s hs
      have hop : g.restrict hkk =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • (LinearMap.id : LinearMap.ker ψ →ₗ[ℂ] _) := by
        refine LinearMap.ext fun v => ?_
        obtain ⟨c, rfl⟩ := hmul v
        rw [map_smul, hgu]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        exact smul_comm _ _ _
      rw [hop, map_smul]
      have ht := trIdGroupOgp ↥(LinearMap.ker ψ)
      rw [hfin] at ht
      exact (congrArg (fun c : ℂ => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • c) ht).trans
        (by simp)
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      haveI : Subsingleton (LinearMap.ker ψ) := ⟨fun a b => by
        have ha := IndT_ker_zero_trw N w hw hw' a.1.1 a.1.2 (hker a)
        have hb := IndT_ker_zero_trw N w hw hw' b.1.1 b.1.2 (hker b)
        exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
      exact trace_of_subsingleton_trw (M:=LinearMap.ker ψ) (g.restrict hkk)
  rw [key, kt]
  ring
end
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWCN
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
def bdryTrParity (s m : ℕ) : ℂ :=
  LinearMap.trace ℂ (IndTParity N w)
    (restrictOp (IndTParity N w)
      (algActN N w (hk (pScal s) * heckeInfty m)))
theorem IndTParity_le_VNParity : IndTParity N w ≤ VNParity N w :=
  fun _ h => h.1
theorem trace_CNParity_eq (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    LinearMap.trace ℂ (CNParity N w)
      (restrictOp (CNParity N w)
        (algActN N w (hk (pScal s) * ξ))) =
      bdryTrParity N w s m -
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (IndTParity N w) :=
    Submodule.finiteDimensional_of_le (IndTParity_le_VNParity N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hCN : ∀ x ∈ CNParity N w, f x ∈ CNParity N w :=
    scal_mem_CNParity N w m hm1 hm s hs ξ hS hA
  have hInd : ∀ x ∈ IndTParity N w,
      algActN N w (hk (pScal s) * heckeInfty m) x ∈
        IndTParity N w :=
    scalInfty_mem_IndTParity N w m hm1 hm s hs
  rw [restrictOp_eq_trw _ f hCN]
  unfold bdryTrParity
  rw [restrictOp_eq_trw _ _ hInd]
  set g :=
    (algActN N w (hk (pScal s) * heckeInfty m)).restrict hInd
      with hg
  let ψ : IndTParity N w →ₗ[ℂ] CNParity N w :=
    (algActN N w (hk matS - 1)).restrict
      (p := IndTParity N w) (q := CNParity N w)
      (fun x hx => Submodule.mem_map_of_mem hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcomm : ∀ x, ψ (g x) = (f.restrict hCN) (ψ x) := by
    intro x
    apply Subtype.ext
    exact intertwine_parity N w m s ξ hA x.1 x.2
  have key := trace_eq_ker_add_trw ψ hψ g (f.restrict hCN) hcomm
  have kt : ∀ hkk :
      (∀ x ∈ LinearMap.ker ψ, g x ∈ LinearMap.ker ψ),
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict hkk) =
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)
        else 0 := by
    intro hkk
    have hker : ∀ x : LinearMap.ker ψ,
        algActN N w (hk matS - 1) x.1.1 = 0 := by
      intro x
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      exact congrArg Subtype.val hx
    by_cases hw0 : w = 0
    · subst w
      rw [ite_eq_left rfl]
      let u' : LinearMap.ker ψ :=
        ⟨⟨uPrim_trw N, uPrim_mem_IndTParity_zero N⟩, by
          rw [LinearMap.mem_ker]
          exact Subtype.ext (uPrim_phi_parity_zero N)⟩
      have hne : u' ≠ 0 := by
        intro hzero
        exact uPrim_ne_zero_trw N
          (congrArg (fun x : LinearMap.ker ψ => x.1.1) hzero)
      have hmul : ∀ v : LinearMap.ker ψ, ∃ c : ℂ, c • u' = v := by
        intro v
        obtain ⟨c, hc⟩ :=
          IndTParity_ker_zero_const N v.1.1 v.1.2 (hker v)
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
      have hfin : Module.finrank ℂ (LinearMap.ker ψ) = 1 :=
        (finrank_eq_one_iff_of_nonzero' u' hne).2 hmul
      have hgu : g.restrict hkk u' =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • u' := by
        apply Subtype.ext
        apply Subtype.ext
        exact algActN_scalInfty_uPrim_trw N m hm s hs
      have hop : g.restrict hkk =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) •
            (LinearMap.id : LinearMap.ker ψ →ₗ[ℂ] _) := by
        refine LinearMap.ext fun v => ?_
        obtain ⟨c, rfl⟩ := hmul v
        rw [map_smul, hgu]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        exact smul_comm _ _ _
      rw [hop, map_smul]
      have ht := trIdGroupOgp ↥(LinearMap.ker ψ)
      rw [hfin] at ht
      exact (congrArg (fun c : ℂ => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • c) ht).trans
        (by simp)
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      haveI : Subsingleton (LinearMap.ker ψ) :=
        ⟨fun a b => by
          have ha := IndTParity_ker_zero N w hw' a.1.1 a.1.2 (hker a)
          have hb := IndTParity_ker_zero N w hw' b.1.1 b.1.2 (hker b)
          exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
      exact trace_of_subsingleton_trw (M:=LinearMap.ker ψ) (g.restrict hkk)
  rw [key, kt]
  ring
end RamanujanPeterssonNebentypus
end
end
