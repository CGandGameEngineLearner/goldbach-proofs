import Mathlib
import Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

noncomputable section

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

section GalBijection

private lemma rat_smul_eq_mul {R : Type*} [Field R] [CharZero R] (instM : Module ℚ R) (q0 : ℚ) (x : R) :
    @HSMul.hSMul ℚ R R (@instHSMul ℚ R instM.toSMul) q0 x = (q0 : R) * x := by
  let sm : ℚ → R → R := fun a b => @HSMul.hSMul ℚ R R (@instHSMul ℚ R instM.toSMul) a b
  change sm q0 x = (q0 : R) * x
  have h1s : ∀ y : R, sm 1 y = y := instM.one_smul
  have h0s : ∀ y : R, sm 0 y = 0 := instM.zero_smul
  have hads : ∀ (a b : ℚ) (y : R), sm (a + b) y = sm a y + sm b y := instM.add_smul
  have hmuls : ∀ (a b : ℚ) (y : R), sm (a * b) y = sm a (sm b y) := instM.mul_smul
  have hnegs : ∀ (a : ℚ) (y : R), sm (-a) y = -sm a y := fun a y => by
    apply eq_neg_of_add_eq_zero_left
    rw [← hads, neg_add_cancel, h0s]
  have hnat : ∀ (n : ℕ) (y : R), (n : R) * y = sm (n : ℚ) y := fun n y => by
    induction n with
    | zero => simp [h0s]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ, hads, h1s]
  have hint : ∀ (z : ℤ) (y : R), (z : R) * y = sm (z : ℚ) y := fun z y => by
    cases z with
    | ofNat n => simpa using hnat n y
    | negSucc n =>
      rw [Int.cast_negSucc, Int.cast_negSucc, neg_mul, hnegs, ← hnat (n + 1) y]
  have hdnR : (q0.den : R) ≠ 0 := Nat.cast_ne_zero.mpr q0.den_nz
  apply mul_left_cancel₀ hdnR
  rw [hnat q0.den (sm q0 x), ← hmuls, show (q0.den : ℚ) * q0 = (q0.num : ℚ) by
    rw [mul_comm, Rat.mul_den_eq_num], ← hint q0.num x, ← mul_assoc]
  congr 1
  have hq : ((q0.den : ℚ) * q0 : R) = (q0.num : R) := by
    exact_mod_cast (mul_comm (q0.den : ℚ) q0).trans (Rat.mul_den_eq_num q0)
  simpa only [Rat.cast_mul, Rat.cast_natCast] using hq.symm

private lemma coe_rat_smul_F {M : Type} [Field M] [Algebra ℚ M] (F : IntermediateField ℚ M)
    [instM : Module ℚ F] (q0 : ℚ) (x : F) :
    ((@HSMul.hSMul ℚ F F (@instHSMul ℚ F instM.toSMul) q0 x : F) : M) =
      algebraMap ℚ M q0 * (x : M) := by
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  have hsm := @rat_smul_eq_mul F _ inferInstance instM q0 x
  have hsub : ∀ y : F, (y : M) = F.toSubfield.subtype y := fun _ => rfl
  rw [hsm, hsub, map_mul, map_ratCast]
  congr 1
  exact RingHom.congr_fun (Subsingleton.elim (Rat.castHom M) (algebraMap ℚ M)) q0

lemma linear_disjoint_coords_K {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : JacobianDescent.full v)
    (hc : ∀ c : K, algebraMap K M c ∈ JacobianDescent.coords v → c ∈ Set.range (algebraMap ℚ K))
    {ι : Type*} (s : Finset ι) (a : ι → JacobianDescent.coords v) (c : ι → K)
    (ha : LinearIndependent ℚ (fun i : s => a i.1))
    (hsum : ∑ i ∈ s, (a i : M) * algebraMap K M (c i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  have haux : ∀ k : ℕ, ∀ c : ι → K,
      (s.filter (fun i => c i ≠ 0)).card ≤ k →
      ∑ i ∈ s, (a i : M) * algebraMap K M (c i) = 0 →
      ∀ i ∈ s, c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro c hcard _ i hi
      by_contra hne
      have hmem : i ∈ s.filter (fun j => c j ≠ 0) := Finset.mem_filter.mpr ⟨hi, hne⟩
      have hpos : 0 < (s.filter (fun j => c j ≠ 0)).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    | succ k ih =>
      intro c hcard hs
      by_cases hall : ∀ i ∈ s, c i = 0
      · exact hall
      · push Not at hall
        obtain ⟨i₀, hi₀, hc₀⟩ := hall
        let d : ι → K := fun i => (c i₀)⁻¹ * c i
        have hd₀ : d i₀ = 1 := inv_mul_cancel₀ hc₀
        have hsumd : ∑ i ∈ s, (a i : M) * algebraMap K M (d i) = 0 := by
          have h1 : ∑ i ∈ s, (a i : M) * algebraMap K M (d i) =
              algebraMap K M (c i₀)⁻¹ * ∑ i ∈ s, (a i : M) * algebraMap K M (c i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [d, map_mul]
            ring
          rw [h1, hs, mul_zero]
        have hd_fix : ∀ σ : JacobianDescent.GalGroup v, ∀ i ∈ s,
            JacobianDescent.galK σ (d i) = d i := by
          intro σ
          let e : ι → K := fun i => JacobianDescent.galK σ (d i) - d i
          have he₀ : e i₀ = 0 := by simp [e, hd₀]
          have hsub : s.filter (fun i => e i ≠ 0) ⊆ (s.filter (fun i => c i ≠ 0)).erase i₀ := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨?_, hi.1, ?_⟩
            · intro heq; subst heq; exact hi.2 he₀
            · intro hci0
              apply hi.2
              simp [e, d, hci0]
          have hcard_e : (s.filter (fun i => e i ≠ 0)).card ≤ k := by
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi₀, hc₀⟩)] at h1
            omega
          have hsume : ∑ i ∈ s, (a i : M) * algebraMap K M (e i) = 0 := by
            have hσ := congrArg σ hsumd
            rw [map_sum, map_zero] at hσ
            have hσ' : ∑ i ∈ s, (a i : M) * algebraMap K M (JacobianDescent.galK σ (d i)) = 0 := by
              refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hσ
              rw [map_mul, (JacobianDescent.fixed_iff_general hv (a i : M)).mp (a i).property σ,
                JacobianDescent.galK_spec]
            have hdiff : ∑ i ∈ s, (a i : M) * algebraMap K M (e i) =
                (∑ i ∈ s, (a i : M) * algebraMap K M (JacobianDescent.galK σ (d i))) -
                (∑ i ∈ s, (a i : M) * algebraMap K M (d i)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [e, map_sub]
              ring
            rw [hdiff, hσ', hsumd, sub_self]
          intro i hi
          exact sub_eq_zero.mp (ih e hcard_e hsume i hi)
        have hd_rat : ∀ i ∈ s, ∃ r : ℚ, algebraMap ℚ K r = d i := by
          intro i hi
          apply hc (d i)
          apply (JacobianDescent.fixed_iff_general hv _).mpr
          intro σ
          rw [JacobianDescent.galK_spec, hd_fix σ i hi]
        let r : s → ℚ := fun i => (hd_rat i.1 i.2).choose
        have hr : ∀ i : s, algebraMap ℚ K (r i) = d i.1 := fun i => (hd_rat i.1 i.2).choose_spec
        have hQK : ∀ q0 : ℚ, algebraMap K M (algebraMap ℚ K q0) = algebraMap ℚ M q0 :=
          RingHom.congr_fun (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K))
            (algebraMap ℚ M))
        have hr0 : r ⟨i₀, hi₀⟩ = 0 := by
          refine (Fintype.linearIndependent_iff.mp ha r ?_) ⟨i₀, hi₀⟩
          apply Subtype.ext
          rw [IntermediateField.coe_zero]
          have hsub : ∀ y : JacobianDescent.coords v,
              (y : M) = (JacobianDescent.coords v).toSubfield.subtype y := fun _ => rfl
          rw [hsub, map_sum, ← hsumd, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hsub, coe_rat_smul_F (JacobianDescent.coords v), ← hr i, hQK (r i), mul_comm]
        have h10 : (0 : K) = 1 := by
          calc (0 : K) = algebraMap ℚ K (r ⟨i₀, hi₀⟩) := by rw [hr0, map_zero]
            _ = d i₀ := hr ⟨i₀, hi₀⟩
            _ = 1 := hd₀
        exact absurd h10 zero_ne_one
  exact haux (s.filter (fun i => c i ≠ 0)).card c le_rfl hsum

lemma exists_liftGalGeneral {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : JacobianDescent.full v)
    (hc : ∀ c : K, algebraMap K M c ∈ JacobianDescent.coords v → c ∈ Set.range (algebraMap ℚ K))
    (τ : K ≃ₐ[ℚ] K) :
    ∃ σ : JacobianDescent.GalGroup v, JacobianDescent.galK σ = τ := by
  classical
  let F := JacobianDescent.coords v
  let B := Module.Basis.ofVectorSpace ℚ F
  let ι := Module.Basis.ofVectorSpaceIndex ℚ F
  have hQK : ∀ q0 : ℚ, algebraMap K M (algebraMap ℚ K q0) = algebraMap ℚ M q0 :=
    RingHom.congr_fun (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M))
  have hBK_li : LinearIndependent K (fun i : ι => (B i : M)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    apply linear_disjoint_coords_K hv hc s (fun j => B j) c
      (B.linearIndependent.comp Subtype.val Subtype.val_injective) _ i hi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
    rw [Algebra.smul_def, mul_comm]
  have hF_repr : ∀ yF : F,
      (yF : M) = ∑ i ∈ (B.repr yF).support, algebraMap ℚ K (B.repr yF i) • (B i : M) := fun yF => by
    have hsub : ∀ y : F, (y : M) = F.toSubfield.subtype y := fun _ => rfl
    have h1 := congrArg F.toSubfield.subtype (B.linearCombination_repr yF).symm
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
    rw [hsub yF, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsub, coe_rat_smul_F F, Algebra.smul_def, hQK]
  have hBK_span : ⊤ ≤ Submodule.span K (Set.range (fun i : ι => (B i : M))) := by
    intro x _
    have hmem : ∀ z : M, z ∈ Submodule.span K (F : Set M) →
        z ∈ Submodule.span K (Set.range (fun i : ι => (B i : M))) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rw [show y = ((⟨y, hy⟩ : F) : M) from rfl, hF_repr ⟨y, hy⟩]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
    exact hmem x (JacobianDescent.scalar_span_general F (JacobianDescent.generated_general hv) x)
  let BK : Module.Basis ι K M := Module.Basis.mk hBK_li hBK_span
  have hBK_apply : ∀ i : ι, BK i = (B i : M) := fun i => by simp [BK]
  have hBK_repr : ∀ x : M, x = ∑ i ∈ (BK.repr x).support, BK.repr x i • BK i := fun x => by
    have h := (BK.linearCombination_repr x).symm
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using h
  let actFun (ρ : K ≃ₐ[ℚ] K) (x : M) : M :=
    ∑ i ∈ (BK.repr x).support, ρ (BK.repr x i) • BK i
  have hact_basis : ∀ (ρ : K ≃ₐ[ℚ] K) (i : ι), actFun ρ (BK i) = BK i := fun ρ i => by
    simp [actFun, BK.repr_self]
  have hact_add : ∀ (ρ : K ≃ₐ[ℚ] K) (x y : M), actFun ρ (x + y) = actFun ρ x + actFun ρ y := by
    intro ρ x y
    let S := (BK.repr x).support ∪ (BK.repr y).support
    have h1 : actFun ρ (x + y) = ∑ i ∈ S, ρ (BK.repr (x + y) i) • BK i := by
      dsimp only [actFun]
      refine Finset.sum_subset (by rw [map_add]; exact Finsupp.support_add) ?_
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]
    have h2 : actFun ρ x = ∑ i ∈ S, ρ (BK.repr x i) • BK i := by
      dsimp only [actFun]
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]
    have h3 : actFun ρ y = ∑ i ∈ S, ρ (BK.repr y i) • BK i := by
      dsimp only [actFun]
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, Finsupp.add_apply, map_add, add_smul]
  have hact_smul : ∀ (ρ : K ≃ₐ[ℚ] K) (c : K) (x : M), actFun ρ (c • x) = ρ c • actFun ρ x := by
    intro ρ c x
    dsimp only [actFun]
    rw [Finset.smul_sum]
    have hsupp : (BK.repr (c • x)).support ⊆ (BK.repr x).support := by
      rw [map_smul]; exact Finsupp.support_smul
    rw [Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul]
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]
  have hact_sum : ∀ (ρ : K ≃ₐ[ℚ] K) (s : Finset ι) (f : ι → M),
      actFun ρ (∑ a ∈ s, f a) = ∑ a ∈ s, actFun ρ (f a) := by
    intro ρ s f
    induction s using Finset.induction_on with
    | empty => simp [actFun]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hact_add, ih]
  have hact_F : ∀ (ρ : K ≃ₐ[ℚ] K) (a : F), actFun ρ (a : M) = (a : M) := by
    intro ρ a
    have h2 : (a : M) = ∑ i ∈ (B.repr a).support, algebraMap ℚ K (B.repr a i) • BK i := by
      rw [hF_repr a]
      refine Finset.sum_congr rfl fun i _ => by rw [hBK_apply]
    rw [h2, hact_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hact_smul, AlgEquiv.commutes, hact_basis]
  have hact_mul : ∀ (ρ : K ≃ₐ[ℚ] K) (x y : M), actFun ρ (x * y) = actFun ρ x * actFun ρ y := by
    intro ρ x y
    have hx := hBK_repr x
    have hy := hBK_repr y
    conv_lhs => rw [hx, hy]
    rw [Finset.sum_mul, hact_sum]
    have hrhs : actFun ρ x * actFun ρ y =
        ∑ i ∈ (BK.repr x).support, ∑ j ∈ (BK.repr y).support,
          (ρ (BK.repr x i) * ρ (BK.repr y j)) • (BK i * BK j) := by
      dsimp only [actFun]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, hact_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, hact_smul, map_mul, hBK_apply, hBK_apply]
    change (ρ (BK.repr x i) * ρ (BK.repr y j)) • actFun ρ ((B i * B j : F) : M) =
      (ρ (BK.repr x i) * ρ (BK.repr y j)) • ((B i * B j : F) : M)
    rw [hact_F]
  have hact_comp : ∀ (ρ₁ ρ₂ : K ≃ₐ[ℚ] K) (x : M),
      actFun ρ₁ (actFun ρ₂ x) = actFun (ρ₂.trans ρ₁) x := by
    intro ρ₁ ρ₂ x
    have hL : actFun ρ₁ (actFun ρ₂ x) = ∑ i ∈ (BK.repr x).support, ρ₁ (ρ₂ (BK.repr x i)) • BK i := by
      change actFun ρ₁ (∑ i ∈ (BK.repr x).support, ρ₂ (BK.repr x i) • BK i) = _
      rw [hact_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hact_smul, hact_basis]
    have hR : actFun (ρ₂.trans ρ₁) x = ∑ i ∈ (BK.repr x).support, ρ₁ (ρ₂ (BK.repr x i)) • BK i := rfl
    exact hL.trans hR.symm
  have hact_refl : ∀ x : M, actFun AlgEquiv.refl x = x := by
    intro x
    conv_rhs => rw [hBK_repr x]
    simp [actFun]
  refine ⟨
    { toFun := actFun τ
      invFun := actFun τ.symm
      left_inv := fun x => by rw [hact_comp, AlgEquiv.self_trans_symm, hact_refl]
      right_inv := fun x => by rw [hact_comp, AlgEquiv.symm_trans_self, hact_refl]
      map_mul' := hact_mul τ
      map_add' := hact_add τ
      commutes' := fun a => hact_F τ a }, ?_⟩
  ext c
  apply (algebraMap K M).injective
  rw [← JacobianDescent.galK_spec]
  change actFun τ (algebraMap K M c) = algebraMap K M (τ c)
  rw [show algebraMap K M c = c • ((1 : F) : M) by rw [Algebra.smul_def]; simp,
    hact_smul, hact_F, Algebra.smul_def]
  simp

def liftGalGeneral {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : JacobianDescent.full v)
    (hc : ∀ c : K, algebraMap K M c ∈ JacobianDescent.coords v → c ∈ Set.range (algebraMap ℚ K))
    (τ : K ≃ₐ[ℚ] K) : JacobianDescent.GalGroup v :=
  (exists_liftGalGeneral hv hc τ).choose

lemma galK_liftGalGeneral {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : JacobianDescent.full v)
    (hc : ∀ c : K, algebraMap K M c ∈ JacobianDescent.coords v → c ∈ Set.range (algebraMap ℚ K))
    (τ : K ≃ₐ[ℚ] K) :
    JacobianDescent.galK (liftGalGeneral hv hc τ) = τ :=
  (exists_liftGalGeneral hv hc τ).choose_spec

lemma galGroup_ext_of_galK {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : JacobianDescent.full v)
    {σ₁ σ₂ : JacobianDescent.GalGroup v}
    (h : JacobianDescent.galK σ₁ = JacobianDescent.galK σ₂) :
    σ₁ = σ₂ := by
  have heq : (σ₁ : M →ₐ[JacobianDescent.coords v] M) = σ₂ := by
    let E : IntermediateField (JacobianDescent.coords v) M :=
      { carrier := {x : M | σ₁ x = σ₂ x}
        mul_mem' := fun hx hy => by change σ₁ (_ * _) = σ₂ (_ * _); rw [map_mul, map_mul, hx, hy]
        one_mem' := by change σ₁ 1 = σ₂ 1; rw [map_one, map_one], add_mem' := fun hx hy => by
          change σ₁ (_ + _) = σ₂ (_ + _); rw [map_add, map_add, hx, hy]
        zero_mem' := by change σ₁ 0 = σ₂ 0; rw [map_zero, map_zero]
        algebraMap_mem' := fun a => by
          change σ₁ (algebraMap _ _ a) = σ₂ (algebraMap _ _ a)
          rw [AlgEquiv.commutes, AlgEquiv.commutes]
        inv_mem' := fun x hx => by change σ₁ x⁻¹ = σ₂ x⁻¹; rw [map_inv₀, map_inv₀, hx] }
    have htop : E = ⊤ := top_unique (JacobianDescent.generated_general hv ▸
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨c, rfl⟩
        change σ₁ (algebraMap K M c) = σ₂ (algebraMap K M c)
        rw [JacobianDescent.galK_spec, JacobianDescent.galK_spec, h]))
    ext x
    have hx : x ∈ E := by rw [htop]; trivial
    exact hx
  exact AlgEquiv.ext fun x => AlgHom.congr_fun heq x

def liftGal {l : T} (data : JacobianDescent.JacobianData l) (τ : K ≃ₐ[ℚ] K) :
    @JacobianDescent.GalGroup data.M data.instField data.instAlgQ data.v :=
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  liftGalGeneral data.full_v data.constants τ

lemma galK_liftGal {l : T} (data : JacobianDescent.JacobianData l) (τ : K ≃ₐ[ℚ] K) :
    letI : Field data.M := data.instField
    letI : Algebra K data.M := data.instAlgK
    letI : Algebra ℚ data.M := data.instAlgQ
    JacobianDescent.galK (liftGal data τ) = τ :=
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  galK_liftGalGeneral data.full_v data.constants τ

lemma liftGal_galK {l : T} (data : JacobianDescent.JacobianData l)
    (σ : @JacobianDescent.GalGroup data.M data.instField data.instAlgQ data.v) :
    letI : Field data.M := data.instField
    letI : Algebra K data.M := data.instAlgK
    letI : Algebra ℚ data.M := data.instAlgQ
    liftGal data (JacobianDescent.galK σ) = σ := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  exact galGroup_ext_of_galK data.full_v (galK_liftGal data _)

lemma liftGal_refl {l : T} (data : JacobianDescent.JacobianData l) :
    letI : Field data.M := data.instField
    letI : Algebra K data.M := data.instAlgK
    letI : Algebra ℚ data.M := data.instAlgQ
    liftGal data AlgEquiv.refl = AlgEquiv.refl := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  apply galGroup_ext_of_galK data.full_v
  rw [galK_liftGal]
  ext c
  apply (algebraMap K data.M).injective
  rw [← JacobianDescent.galK_spec]
  rfl

lemma liftGal_trans {l : T} (data : JacobianDescent.JacobianData l) (τ σ : K ≃ₐ[ℚ] K) :
    letI : Field data.M := data.instField
    letI : Algebra K data.M := data.instAlgK
    letI : Algebra ℚ data.M := data.instAlgQ
    liftGal data (τ.trans σ) = (liftGal data τ).trans (liftGal data σ) := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  apply galGroup_ext_of_galK data.full_v
  rw [galK_liftGal, JacobianDescent.galK_trans, galK_liftGal, galK_liftGal]

lemma exists_splitting_field {l : T} (data : JacobianDescent.JacobianData l) :
    ∃ L : IntermediateField ℚ K,
      FiniteDimensional ℚ L ∧ Normal ℚ L ∧ IsGalois ℚ L ∧
      (∀ P ∈ data.D, ∀ x y hns, P = WeierstrassCurve.Affine.Point.some x y hns →
        x ∈ L ∧ y ∈ L) ∧
      (∀ σ : K ≃ₐ[ℚ] K, (∀ c : L, σ (c : K) = (c : K)) →
        data.cocycle (liftGal data σ) = 0) := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hE_ell : (JacobianDescent.shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have hEK_ell : (JacobianDescent.shortCurve AK BK).IsElliptic :=
    JacobianDescent.isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (JacobianDescent.shortCurve AK BK).toAffine
  let uM : data.M := data.iso.symm (U EK)
  let vM : data.M := data.iso.symm (V EK)
  have hu_span := JacobianDescent.scalar_span_general (JacobianDescent.coords data.v)
    (JacobianDescent.generated_general data.full_v) uM
  have hv_span := JacobianDescent.scalar_span_general (JacobianDescent.coords data.v)
    (JacobianDescent.generated_general data.full_v) vM
  have hspan_fin : ∀ x : data.M, x ∈ Submodule.span K (JacobianDescent.coords data.v : Set data.M) →
      ∃ S : Finset K, ∀ σ : JacobianDescent.GalGroup data.v,
        (∀ c ∈ S, JacobianDescent.galK σ c = c) → σ x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨∅, fun σ _ => (JacobianDescent.fixed_iff_general data.full_v y).mp hy σ⟩
    | zero => exact ⟨∅, fun σ _ => map_zero σ⟩
    | add x y _ _ hx hy =>
      obtain ⟨Sx, hSx⟩ := hx
      obtain ⟨Sy, hSy⟩ := hy
      exact ⟨Sx ∪ Sy, fun σ h => by
        rw [map_add, hSx σ (fun c hc => h c (Finset.mem_union_left _ hc)),
          hSy σ (fun c hc => h c (Finset.mem_union_right _ hc))]⟩
    | smul c x _ hx =>
      obtain ⟨Sx, hSx⟩ := hx
      exact ⟨insert c Sx, fun σ h => by
        rw [Algebra.smul_def, map_mul, JacobianDescent.galK_spec,
          h c (Finset.mem_insert_self c Sx),
          hSx σ (fun a ha => h a (Finset.mem_insert_of_mem ha))]⟩
  obtain ⟨S_U, hS_U⟩ := hspan_fin uM hu_span
  obtain ⟨S_V, hS_V⟩ := hspan_fin vM hv_span
  let ptCoords : EK.Point → Finset K
    | .zero => ∅
    | .some x y _ => {x, y}
  let S_D : Finset K := data.D.biUnion ptCoords
  let S₀ : Finset K := S_D ∪ S_U ∪ S_V
  let E₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S₀ : Set K)
  have hE₀_fin : FiniteDimensional ℚ E₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  let L : IntermediateField ℚ K := IntermediateField.normalClosure ℚ E₀ K
  have hL_fin : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ E₀ K
  have hL_norm : Normal ℚ L := normalClosure.normal ℚ E₀ K
  have hL_gal : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, hL_norm⟩
  have hS₀_mem : ∀ c ∈ S₀, c ∈ L := fun c hc =>
    IntermediateField.le_normalClosure E₀ (IntermediateField.subset_adjoin ℚ (S₀ : Set K) hc)
  refine ⟨L, hL_fin, hL_norm, hL_gal, ?_, ?_⟩
  · intro P hP x y hns hPeq
    have hx : x ∈ S_D := Finset.mem_biUnion.mpr ⟨P, hP, by rw [hPeq]; simp [ptCoords]⟩
    have hy : y ∈ S_D := Finset.mem_biUnion.mpr ⟨P, hP, by rw [hPeq]; simp [ptCoords]⟩
    exact ⟨hS₀_mem x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
      hS₀_mem y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))⟩
  · intro σ hσL
    let ρ := liftGal data σ
    have hρ_uM : ρ uM = uM := hS_U ρ (fun c hc => by
      rw [galK_liftGal]
      exact hσL ⟨c, hS₀_mem c (Finset.mem_union_left _ (Finset.mem_union_right _ hc))⟩)
    have hρ_vM : ρ vM = vM := hS_V ρ (fun c hc => by
      rw [galK_liftGal]
      exact hσL ⟨c, hS₀_mem c (Finset.mem_union_right _ hc)⟩)
    have hU : JacobianDescent.jacTranslateAut data.isElliptic (data.cocycle ρ) (U EK) = U EK := by
      rw [← data.gal_U ρ]
      change data.iso (ρ uM) = U EK
      rw [hρ_uM]
      exact data.iso.apply_symm_apply (U EK)
    have hV : JacobianDescent.jacTranslateAut data.isElliptic (data.cocycle ρ) (V EK) = V EK := by
      rw [← data.gal_V ρ]
      change data.iso (ρ vM) = V EK
      rw [hρ_vM]
      exact data.iso.apply_symm_apply (V EK)
    have heq_aut : JacobianDescent.translateAut AK BK (data.cocycle ρ) =
        JacobianDescent.translateAut AK BK 0 := by
      rw [JacobianDescent.translateAut_zero]
      have hhom := JacobianDescent.ellFunc_algHom_ext
        (JacobianDescent.translateAut AK BK (data.cocycle ρ)).toAlgHom (AlgHom.id K EK.FunctionField)
        hU hV
      exact AlgEquiv.ext fun z => AlgHom.congr_fun hhom z
    exact JacobianDescent.translateAut_injective AK BK heq_aut

end GalBijection

section SpeiserDescent

lemma speiser_span {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {V : Type*} [AddCommGroup V] [Module L V]
    (act : (L ≃ₐ[ℚ] L) → V → V)
    (h_refl : ∀ v, act AlgEquiv.refl v = v)
    (h_trans : ∀ σ τ v, act σ (act τ v) = act (τ.trans σ) v)
    (h_add : ∀ σ v w, act σ (v + w) = act σ v + act σ w)
    (h_smul : ∀ σ (c : L) v, act σ (c • v) = σ c • act σ v) :
    Submodule.span L {v : V | ∀ σ : L ≃ₐ[ℚ] L, act σ v = v} = ⊤ := by
  classical
  let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  set U : Submodule L V := Submodule.span L {v : V | ∀ σ : L ≃ₐ[ℚ] L, act σ v = v}
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr hne)
  have hex : ∃ v : V, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  have hact_zero : ∀ σ : L ≃ₐ[ℚ] L, act σ 0 = 0 := fun σ => by
    have h := h_smul σ 0 (0 : V)
    simpa using h
  have hact_sum : ∀ (σ : L ≃ₐ[ℚ] L) (s : Finset (L ≃ₐ[ℚ] L)) (f : (L ≃ₐ[ℚ] L) → V),
      act σ (∑ i ∈ s, f i) = ∑ i ∈ s, act σ (f i) := by
    intro σ s f
    induction s using Finset.induction_on with
    | empty => simp [hact_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h_add, ih]
  have havg_fix : ∀ c : L, (∑ τ : L ≃ₐ[ℚ] L, act τ (c • v)) ∈ U := by
    intro c
    apply Submodule.subset_span
    intro σ
    rw [hact_sum σ Finset.univ]
    have h1 : ∑ τ : L ≃ₐ[ℚ] L, act σ (act τ (c • v)) =
        ∑ τ : L ≃ₐ[ℚ] L, act (τ.trans σ) (c • v) :=
      Finset.sum_congr rfl fun τ _ => h_trans σ τ (c • v)
    rw [h1]
    let e : (L ≃ₐ[ℚ] L) ≃ (L ≃ₐ[ℚ] L) :=
      { toFun := fun τ => τ.trans σ
        invFun := fun τ => τ.trans σ.symm
        left_inv := fun τ => by ext x; simp
        right_inv := fun τ => by ext x; simp }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hzero : ∀ c : L, ∑ τ : L ≃ₐ[ℚ] L, φ (act τ v) * τ c = 0 := by
    intro c
    have hker : φ (∑ τ : L ≃ₐ[ℚ] L, act τ (c • v)) = 0 := hφ_ker (havg_fix c)
    rw [map_sum] at hker
    refine (Finset.sum_congr rfl fun τ _ => ?_).symm.trans hker
    rw [h_smul, map_smul, smul_eq_mul, mul_comm]
  have hli : LinearIndependent L (fun τ : L ≃ₐ[ℚ] L => τ.toAlgHom.toLinearMap) :=
    (linearIndependent_algHom_toLinearMap ℚ L L).comp AlgEquiv.toAlgHom
      (fun τ₁ τ₂ h => AlgEquiv.ext fun x => AlgHom.congr_fun h x)
  have hlin0 : ∑ τ : L ≃ₐ[ℚ] L, φ (act τ v) • τ.toAlgHom.toLinearMap = 0 := by
    ext c
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
      LinearMap.zero_apply]
    exact hzero c
  have hall := Fintype.linearIndependent_iff.mp hli (fun τ => φ (act τ v)) hlin0 AlgEquiv.refl
  rw [h_refl v] at hall
  exact hv hall

lemma exists_invariant_basis_of_perm {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (π : (L ≃ₐ[ℚ] L) → Equiv.Perm I)
    (hπ_refl : π AlgEquiv.refl = 1)
    (hπ_trans : ∀ σ τ : L ≃ₐ[ℚ] L, π (τ.trans σ) = π τ * π σ) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (M : I → Fin N → L) (Minv : Fin N → I → L),
      (∀ i i' : I, ∑ j : Fin N, M i j * Minv j i' = if i = i' then 1 else 0) ∧
      (∀ j j' : Fin N, ∑ i : I, Minv j i * M i j' = if j = j' then 1 else 0) ∧
      (∀ (τ : L ≃ₐ[ℚ] L) (i : I) (j : Fin N), τ (M (π τ i) j) = M i j) ∧
      (∀ (τ : L ≃ₐ[ℚ] L) (j : Fin N) (i : I), τ (Minv j i) = Minv j ((π τ.symm) i)) := by
  classical
  let act : (L ≃ₐ[ℚ] L) → (I → L) → (I → L) := fun τ z i => τ (z (π τ i))
  have h_refl : ∀ z : I → L, act AlgEquiv.refl z = z := fun z => by
    funext i; simp [act, hπ_refl]
  have h_trans : ∀ σ τ z, act σ (act τ z) = act (τ.trans σ) z := fun σ τ z => by
    funext i
    simp only [act, AlgEquiv.trans_apply, hπ_trans σ τ, Equiv.Perm.coe_mul, Function.comp_apply]
  have h_add : ∀ σ z w, act σ (z + w) = act σ z + act σ w := fun σ z w => by
    funext i; simp [act]
  have h_smul : ∀ σ (c : L) z, act σ (c • z) = σ c • act σ z := fun σ c z => by
    funext i; simp [act]
  have hspan := speiser_span act h_refl h_trans h_add h_smul
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent L
    {z : I → L | ∀ τ : L ≃ₐ[ℚ] L, act τ z = z}
  rw [hspan] at hs_span
  have hs_fin : Finite s := hs_li.finite
  let _ : Fintype s := Fintype.ofFinite s
  let N : ℕ := Fintype.card s
  let e : s ≃ Fin N := Fintype.equivFin s
  let b : Module.Basis (Fin N) L (I → L) :=
    (Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])).reindex e
  have hb_fix : ∀ (j : Fin N) (τ : L ≃ₐ[ℚ] L), act τ (b j) = b j := fun j τ => by
    have hmem : (e.symm j : I → L) ∈ {z : I → L | ∀ σ : L ≃ₐ[ℚ] L, act σ z = z} :=
      hs_sub (e.symm j).2
    simpa [b] using hmem τ
  have hN : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    have hzero : (fun _ : I => (1 : L)) = 0 := by
      have h1 := b.sum_repr (fun _ : I => (1 : L))
      rw [← h1]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact (Fin.elim0 (hN0 ▸ j))
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact one_ne_zero (congrFun hzero i₀)
  let M : I → Fin N → L := fun i j => b j i
  let Minv : Fin N → I → L := fun j i => b.repr (Pi.single i 1) j
  have hMMinv : ∀ i i' : I, ∑ j : Fin N, M i j * Minv j i' = if i = i' then 1 else 0 := by
    intro i i'
    have h1 := congrFun (b.sum_repr (Pi.single i' (1 : L))) i
    rw [Finset.sum_apply] at h1
    have h2 : ∑ j : Fin N, M i j * Minv j i' = ∑ j : Fin N, (b.repr (Pi.single i' 1) j • b j) i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M, Minv, mul_comm]
    rw [h2, h1]
    by_cases h : i = i'
    · subst h; simp
    · simp [h]
  have hMinvM : ∀ j j' : Fin N, ∑ i : I, Minv j i * M i j' = if j = j' then 1 else 0 := by
    intro j j'
    have hdecomp : b j' = ∑ i : I, b j' i • Pi.single i (1 : L) := by
      funext k
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have hrepr := congrArg (fun v => (Finsupp.lapply (R := L) j) (b.repr v)) hdecomp
    rw [map_sum, map_sum] at hrepr
    simp only [Finsupp.lapply_apply, b.repr_self] at hrepr
    have h1 : ∑ i : I, Minv j i * M i j' = ∑ i : I, (b.repr (b j' i • Pi.single i (1 : L))) j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      simp [M, Minv, mul_comm]
    rw [h1, ← hrepr, Finsupp.single_apply]
    by_cases h : j = j'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hM_gal : ∀ (τ : L ≃ₐ[ℚ] L) (i : I) (j : Fin N), τ (M (π τ i) j) = M i j := by
    intro τ i j
    exact congrFun (hb_fix j τ) i
  have hM_gal' : ∀ (τ : L ≃ₐ[ℚ] L) (i : I) (j : Fin N), τ (M i j) = M ((π τ.symm) i) j := by
    intro τ i j
    have h1 := hM_gal τ ((π τ.symm) i) j
    have h2 : (π τ) ((π τ.symm) i) = i := by
      change ((π τ) * (π τ.symm)) i = i
      rw [← hπ_trans, AlgEquiv.self_trans_symm, hπ_refl]
      rfl
    rwa [h2] at h1
  have hMinv_gal : ∀ (τ : L ≃ₐ[ℚ] L) (j : Fin N) (i : I), τ (Minv j i) = Minv j ((π τ.symm) i) := by
    intro τ j i
    have h1 : ∑ k : I, Minv j ((π τ.symm) k) * (∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i)) =
        τ (Minv j i) := by
      have hmid : ∀ k : I, ∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i) =
          if k = i then 1 else 0 := by
        intro k
        have h' : ∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i) =
            τ (∑ j' : Fin N, M k j' * Minv j' i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [map_mul, hM_gal' τ k j']
        rw [h', hMMinv k i]
        split_ifs <;> simp
      have hswap : ∑ k : I, Minv j ((π τ.symm) k) * (∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i)) =
          ∑ j' : Fin N, (∑ k : I, Minv j ((π τ.symm) k) * M ((π τ.symm) k) j') * τ (Minv j' i) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      have hinner : ∀ j' : Fin N, ∑ k : I, Minv j ((π τ.symm) k) * M ((π τ.symm) k) j' =
          if j = j' then 1 else 0 := by
        intro j'
        have heq := Fintype.sum_equiv (π τ.symm)
          (fun k => Minv j ((π τ.symm) k) * M ((π τ.symm) k) j')
          (fun k => Minv j k * M k j') (fun _ => rfl)
        rw [heq, hMinvM j j']
      rw [hswap]
      simp [hinner]
    have h2 : ∑ k : I, Minv j ((π τ.symm) k) * (∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i)) =
        Minv j ((π τ.symm) i) := by
      have hmid : ∀ k : I, ∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i) =
          if k = i then 1 else 0 := by
        intro k
        have h' : ∑ j' : Fin N, M ((π τ.symm) k) j' * τ (Minv j' i) =
            τ (∑ j' : Fin N, M k j' * Minv j' i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [map_mul, hM_gal' τ k j']
        rw [h', hMMinv k i]
        split_ifs <;> simp
      simp [hmid]
    exact h1.symm.trans h2
  exact ⟨N, hN, M, Minv, hMMinv, hMinvM, hM_gal, hMinv_gal⟩

lemma mvpoly_fixed_pullback {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [IsGalois ℚ L] {k : ℕ} (f : MvPolynomial (Fin k) L)
    (hfix : ∀ τ : L ≃ₐ[ℚ] L, MvPolynomial.map τ.toRingHom f = f) :
    ∃ g : MvPolynomial (Fin k) ℚ, MvPolynomial.map (algebraMap ℚ L) g = f := by
  classical
  have hcoeff : ∀ m : Fin k →₀ ℕ, ∃ r : ℚ, algebraMap ℚ L r = f.coeff m := by
    intro m
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (f.coeff m)).mpr
    intro τ
    have h1 := congrArg (fun p : MvPolynomial (Fin k) L => p.coeff m) (hfix τ)
    rwa [MvPolynomial.coeff_map] at h1
  let g : MvPolynomial (Fin k) ℚ :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (hcoeff m).choose
  refine ⟨g, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map]
  simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_ite_eq' f.support m, ite_eq_left hm]
    exact (hcoeff m).choose_spec
  · rw [Finset.sum_ite_eq' f.support m, ite_eq_right hm, map_zero]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

lemma mvpoly_tuple_descent {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {r k : ℕ}
    (S : Finset (Fin r → MvPolynomial (Fin k) L)) :
    let act : (L ≃ₐ[ℚ] L) → (Fin r → MvPolynomial (Fin k) L) → (Fin r → MvPolynomial (Fin k) L) :=
      fun τ f j => MvPolynomial.map τ.toRingHom (f j)
    let W : Submodule L (Fin r → MvPolynomial (Fin k) L) :=
      Submodule.span L {g | ∃ f ∈ S, ∃ τ : L ≃ₐ[ℚ] L, g = act τ f}
    ∃ B : List (Fin r → MvPolynomial (Fin k) ℚ),
      (∀ q0 ∈ B, (fun j => MvPolynomial.map (algebraMap ℚ L) (q0 j)) ∈ W) ∧
      (∀ f ∈ S, f ∈ Submodule.span L
        {g : Fin r → MvPolynomial (Fin k) L |
          ∃ q0 ∈ B, g = fun j => MvPolynomial.map (algebraMap ℚ L) (q0 j)}) := by
  classical
  let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  let act : (L ≃ₐ[ℚ] L) → (Fin r → MvPolynomial (Fin k) L) → (Fin r → MvPolynomial (Fin k) L) :=
    fun τ f j => MvPolynomial.map τ.toRingHom (f j)
  let gens : Set (Fin r → MvPolynomial (Fin k) L) :=
    {g | ∃ f ∈ S, ∃ τ : L ≃ₐ[ℚ] L, g = act τ f}
  let W : Submodule L (Fin r → MvPolynomial (Fin k) L) := Submodule.span L gens
  have hgens_fin : gens.Finite := by
    have hsub : gens ⊆ (fun p : (Fin r → MvPolynomial (Fin k) L) × (L ≃ₐ[ℚ] L) => act p.2 p.1) ''
        ((S : Set _) ×ˢ (Set.univ : Set (L ≃ₐ[ℚ] L))) := by
      rintro g ⟨f, hf, τ, rfl⟩
      exact ⟨(f, τ), ⟨hf, trivial⟩, rfl⟩
    exact ((S.finite_toSet.prod Set.finite_univ).image _).subset hsub
  have hW_fin : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L hgens_fin
  have hact_add : ∀ σ f g, act σ (f + g) = act σ f + act σ g := fun σ f g => by
    funext j; simp [act]
  have hact_smul : ∀ σ (c : L) f, act σ (c • f) = σ c • act σ f := fun σ c f => by
    funext j
    simp only [act, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    rfl
  have hact_refl : ∀ f, act AlgEquiv.refl f = f := fun f => by
    funext j
    change MvPolynomial.map (RingHom.id L) (f j) = f j
    exact MvPolynomial.map_id (f j)
  have hact_trans : ∀ σ τ f, act σ (act τ f) = act (τ.trans σ) f := fun σ τ f => by
    funext j
    simp only [act, MvPolynomial.map_map]
    rfl
  have hW_stable : ∀ σ : L ≃ₐ[ℚ] L, ∀ w : Fin r → MvPolynomial (Fin k) L, w ∈ W → act σ w ∈ W := by
    intro σ w hw
    induction hw using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf, τ, rfl⟩ := hg
      rw [hact_trans]
      exact Submodule.subset_span ⟨f, hf, τ.trans σ, rfl⟩
    | zero =>
      have h0 : act σ 0 = 0 := by funext j; simp [act]
      rw [h0]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [hact_add]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [hact_smul]
      exact W.smul_mem (σ c) hx
  let actW : (L ≃ₐ[ℚ] L) → W → W := fun σ w => ⟨act σ w.1, hW_stable σ w.1 w.2⟩
  have hspanW := speiser_span actW
    (fun w => Subtype.ext (hact_refl w.1))
    (fun σ τ w => Subtype.ext (hact_trans σ τ w.1))
    (fun σ w₁ w₂ => Subtype.ext (hact_add σ w₁.1 w₂.1))
    (fun σ c w => Subtype.ext (hact_smul σ c w.1))
  obtain ⟨bSet, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent L
    {w : W | ∀ σ : L ≃ₐ[ℚ] L, actW σ w = w}
  rw [hspanW] at hb_span
  have hb_fin : bSet.Finite := Set.finite_coe_iff.mp hb_li.finite
  let bFin : Finset W := hb_fin.toFinset
  have hpull : ∀ w : W, w ∈ bFin →
      ∃ q0 : Fin r → MvPolynomial (Fin k) ℚ,
        (fun j => MvPolynomial.map (algebraMap ℚ L) (q0 j)) = w.1 := by
    intro w hw
    have hfix : ∀ σ : L ≃ₐ[ℚ] L, act σ w.1 = w.1 := fun σ =>
      congrArg Subtype.val (hb_sub (hb_fin.mem_toFinset.mp hw) σ)
    have hj : ∀ j : Fin r, ∃ g : MvPolynomial (Fin k) ℚ,
        MvPolynomial.map (algebraMap ℚ L) g = w.1 j := fun j =>
      mvpoly_fixed_pullback (w.1 j) (fun σ => congrFun (hfix σ) j)
    exact ⟨fun j => (hj j).choose, funext fun j => (hj j).choose_spec⟩
  let B : List (Fin r → MvPolynomial (Fin k) ℚ) :=
    bFin.attach.toList.map fun w => (hpull w.1 w.2).choose
  refine ⟨B, ?_, ?_⟩
  · intro q0 hq0
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq0
    rw [(hpull w.1 w.2).choose_spec]
    exact w.1.2
  · intro f hf
    have hfW : f ∈ W := Submodule.subset_span ⟨f, hf, AlgEquiv.refl, (hact_refl f).symm⟩
    have hf_span : (⟨f, hfW⟩ : W) ∈ Submodule.span L bSet := by rw [hb_span]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span W.subtype hf_span
    have himg : W.subtype '' bSet ⊆
        {g : Fin r → MvPolynomial (Fin k) L |
          ∃ q0 ∈ B, g = fun j => MvPolynomial.map (algebraMap ℚ L) (q0 j)} := by
      rintro _ ⟨w, hw, rfl⟩
      have hwFin : w ∈ bFin := hb_fin.mem_toFinset.mpr hw
      refine ⟨(hpull w hwFin).choose, ?_, ((hpull w hwFin).choose_spec).symm⟩
      exact List.mem_map.mpr ⟨⟨w, hwFin⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact Submodule.span_mono himg hmap

lemma mvpoly_homog_descent {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {k d : ℕ}
    (S : Finset (MvPolynomial (Fin k) L))
    (hhom : ∀ f ∈ S, f.IsHomogeneous d) :
    let W : Submodule L (MvPolynomial (Fin k) L) :=
      Submodule.span L {g | ∃ f ∈ S, ∃ τ : L ≃ₐ[ℚ] L, g = MvPolynomial.map τ.toRingHom f}
    ∃ B : List (MvPolynomial (Fin k) ℚ),
      (∀ q0 ∈ B, MvPolynomial.map (algebraMap ℚ L) q0 ∈ W ∧ q0.IsHomogeneous d) ∧
      (∀ f ∈ S, f ∈ Submodule.span L
        {g : MvPolynomial (Fin k) L | ∃ q0 ∈ B, g = MvPolynomial.map (algebraMap ℚ L) q0}) := by
  classical
  let S1 : Finset (Fin 1 → MvPolynomial (Fin k) L) := S.image (fun f _ => f)
  obtain ⟨B1, hB1_mem, hB1_span⟩ := mvpoly_tuple_descent S1
  let B : List (MvPolynomial (Fin k) ℚ) := B1.map (fun q0 => q0 0)
  have hW_hom : ∀ g ∈ Submodule.span L
      {g : MvPolynomial (Fin k) L | ∃ f ∈ S, ∃ τ : L ≃ₐ[ℚ] L, g = MvPolynomial.map τ.toRingHom f},
      g.IsHomogeneous d := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, τ, rfl⟩ := hx
      exact (hhom f hf).map τ.toRingHom
    | zero => exact MvPolynomial.isHomogeneous_zero _ _ d
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx =>
      rw [MvPolynomial.smul_eq_C_mul]
      simpa using (MvPolynomial.isHomogeneous_C (Fin k) c).mul hx
  refine ⟨B, ?_, ?_⟩
  · intro q0 hq0
    obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hq0
    have hmem1 := hB1_mem q1 hq1
    have hmem : MvPolynomial.map (algebraMap ℚ L) (q1 0) ∈
        Submodule.span L {g : MvPolynomial (Fin k) L |
          ∃ f ∈ S, ∃ τ : L ≃ₐ[ℚ] L, g = MvPolynomial.map τ.toRingHom f} := by
      let ev0 : (Fin 1 → MvPolynomial (Fin k) L) →ₗ[L] MvPolynomial (Fin k) L :=
        LinearMap.proj 0
      have h1 := Submodule.apply_mem_span_image_of_mem_span ev0 hmem1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨f1, hf1, τ, rfl⟩, rfl⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf1
      exact ⟨f, hf, τ, rfl⟩
    refine ⟨hmem, ?_⟩
    have hhomL : (MvPolynomial.map (algebraMap ℚ L) (q1 0)).IsHomogeneous d := hW_hom _ hmem
    intro m hm
    have hL0 : (MvPolynomial.map (algebraMap ℚ L) (q1 0)).coeff m ≠ 0 := by
      rw [MvPolynomial.coeff_map]
      exact (map_ne_zero (algebraMap ℚ L)).mpr hm
    exact hhomL hL0
  · intro f hf
    have hf1 : (fun _ : Fin 1 => f) ∈ S1 := Finset.mem_image.mpr ⟨f, hf, rfl⟩
    have hsp := hB1_span _ hf1
    let ev0 : (Fin 1 → MvPolynomial (Fin k) L) →ₗ[L] MvPolynomial (Fin k) L := LinearMap.proj 0
    have h1 := Submodule.apply_mem_span_image_of_mem_span ev0 hsp
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨q1, hq1, rfl⟩, rfl⟩
    exact ⟨q1 0, List.mem_map.mpr ⟨q1, hq1, rfl⟩, rfl⟩

end SpeiserDescent

section TorsionAndFixedPoint

private def GoodEvalK (A B : ℚ) [DecidableEq K] (k : ℕ) (p : ℚ[X] × ℚ[X]) : Prop :=
  ∀ (x y : K) (h : (shortEF K A B).toAffine.Nonsingular x y),
    ∃ t : K, t ≠ 0 ∧
      t • (k • Point.some x y h).xRep = ![Polynomial.aeval x p.1, Polynomial.aeval x p.2]

private lemma shortEF_b_eq (A B : ℚ) :
    (shortEF K A B).b₂ = algebraMap ℚ K (shortE A B).b₂ ∧
    (shortEF K A B).b₄ = algebraMap ℚ K (shortE A B).b₄ ∧
    (shortEF K A B).b₆ = algebraMap ℚ K (shortE A B).b₆ ∧
    (shortEF K A B).b₈ = algebraMap ℚ K (shortE A B).b₈ := by
  simp [shortEF, shortE, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

private lemma doublePair_eval_K (A B : ℚ) (p : ℚ[X] × ℚ[X]) (x : K) :
    Polynomial.aeval x (doublePair (shortE A B) p).1 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 0).eval
        ![(Polynomial.aeval x p.1) ^ 2, 2 * Polynomial.aeval x p.1 * Polynomial.aeval x p.2,
          (Polynomial.aeval x p.2) ^ 2] ∧
    Polynomial.aeval x (doublePair (shortE A B) p).2 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 1).eval
        ![(Polynomial.aeval x p.1) ^ 2, 2 * Polynomial.aeval x p.1 * Polynomial.aeval x p.2,
          (Polynomial.aeval x p.2) ^ 2] := by
  obtain ⟨hb2, hb4, hb6, hb8⟩ := shortEF_b_eq A B
  constructor
  · simp only [doublePair, WeierstrassCurve.addSubMap, map_sub, map_mul, map_pow, map_ofNat,
      aeval_C, hb4, hb6, hb8, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  · simp only [doublePair, WeierstrassCurve.addSubMap, map_add, map_mul, map_pow, map_ofNat,
      aeval_C, hb2, hb4, hb6, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma addOnePair_eval_K (A B : ℚ) (p q : ℚ[X] × ℚ[X]) (x : K) :
    let v : Fin 3 → K :=
      ![Polynomial.aeval x p.1 * Polynomial.aeval x q.1,
        Polynomial.aeval x p.1 * Polynomial.aeval x q.2 +
          Polynomial.aeval x p.2 * Polynomial.aeval x q.1,
        Polynomial.aeval x p.2 * Polynomial.aeval x q.2]
    Polynomial.aeval x (addOnePair (shortE A B) p q).1 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 1).eval v -
        x * (WeierstrassCurve.addSubMap (shortEF K A B) 2).eval v ∧
    Polynomial.aeval x (addOnePair (shortE A B) p q).2 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 2).eval v := by
  obtain ⟨hb2, hb4, hb6, _⟩ := shortEF_b_eq A B
  constructor
  · simp only [addOnePair, WeierstrassCurve.addSubMap, map_sub, map_add, map_mul, map_pow,
      map_ofNat, aeval_C, aeval_X, hb2, hb4, hb6, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · simp only [addOnePair, WeierstrassCurve.addSubMap, map_sub, map_add, map_mul, map_pow,
      map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma addSubMap_eval_smul_K (A B : ℚ) (c : K) (v : Fin 3 → K) (i : Fin 3) :
    (WeierstrassCurve.addSubMap (shortEF K A B) i).eval (c • v) =
      c ^ 2 * (WeierstrassCurve.addSubMap (shortEF K A B) i).eval v :=
  (WeierstrassCurve.isHomogeneous_addSubMap (shortEF K A B) i).eval_smul c v

private lemma goodEvalK_double (A B : ℚ) [DecidableEq K] (k : ℕ) (p : ℚ[X] × ℚ[X])
    (hp : GoodEvalK A B k p) : GoodEvalK A B (2 * k) (doublePair (shortE A B) p) := by
  intro x y h
  obtain ⟨t₁, ht₁, hrep⟩ := hp x y h
  set Q := k • Point.some x y h
  have hf : Polynomial.aeval x p.1 = t₁ * Q.xRep 0 := by
    have := congrFun hrep 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hg : Polynomial.aeval x p.2 = t₁ * Q.xRep 1 := by
    have := congrFun hrep 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hsym : ![(Polynomial.aeval x p.1) ^ 2, 2 * Polynomial.aeval x p.1 * Polynomial.aeval x p.2,
      (Polynomial.aeval x p.2) ^ 2] = t₁ ^ 2 • Q.sym2x Q := by
    ext i
    fin_cases i <;> simp [Point.sym2x, hf, hg, Pi.smul_apply, smul_eq_mul] <;> ring
  obtain ⟨t₂, ht₂, hadd⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x Q Q
  have hQ2 : Q + Q = (2 * k) • Point.some x y h := by dsimp [Q]; rw [two_mul, add_nsmul]
  have hQ0 : Q - Q = 0 := sub_self Q
  rw [hQ2, hQ0] at hadd
  obtain ⟨hd0, hd1⟩ := doublePair_eval_K A B p x
  have h0 : t₂ * ((2 * k) • Point.some x y h).xRep 0 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 0).eval (Q.sym2x Q) := by
    have := congrFun hadd 0
    simpa [Point.sym2x_eq, Point.xRep_zero, Pi.smul_apply, smul_eq_mul] using this
  have h1 : t₂ * ((2 * k) • Point.some x y h).xRep 1 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 1).eval (Q.sym2x Q) := by
    have := congrFun hadd 1
    simpa [Point.sym2x_eq, Point.xRep_zero, Pi.smul_apply, smul_eq_mul] using this
  refine ⟨(t₁ ^ 2) ^ 2 * t₂, mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 ht₁)) ht₂, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [hd0, hsym, addSubMap_eval_smul_K, ← h0]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul]
    rw [hd1, hsym, addSubMap_eval_smul_K, ← h1]
    ring

private lemma goodEvalK_addOne (A B : ℚ) [DecidableEq K] (k : ℕ) (p q : ℚ[X] × ℚ[X])
    (hp : GoodEvalK A B (k + 1) p) (hq : GoodEvalK A B k q) :
    GoodEvalK A B (2 * k + 1) (addOnePair (shortE A B) p q) := by
  intro x y h
  obtain ⟨ta, hta, hrepa⟩ := hp x y h
  obtain ⟨tb, htb, hrepb⟩ := hq x y h
  set P := Point.some x y h
  set Qa := (k + 1) • P
  set Qb := k • P
  have hfa : Polynomial.aeval x p.1 = ta * Qa.xRep 0 := by
    have := congrFun hrepa 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hga : Polynomial.aeval x p.2 = ta * Qa.xRep 1 := by
    have := congrFun hrepa 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hfb : Polynomial.aeval x q.1 = tb * Qb.xRep 0 := by
    have := congrFun hrepb 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hgb : Polynomial.aeval x q.2 = tb * Qb.xRep 1 := by
    have := congrFun hrepb 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hsym : ![Polynomial.aeval x p.1 * Polynomial.aeval x q.1,
      Polynomial.aeval x p.1 * Polynomial.aeval x q.2 +
        Polynomial.aeval x p.2 * Polynomial.aeval x q.1,
      Polynomial.aeval x p.2 * Polynomial.aeval x q.2] = (ta * tb) • Qa.sym2x Qb := by
    ext i
    fin_cases i <;> simp [Point.sym2x, hfa, hga, hfb, hgb, Pi.smul_apply, smul_eq_mul] <;> ring
  obtain ⟨t₂, ht₂, hadd⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x Qa Qb
  have hQsum : Qa + Qb = (2 * k + 1) • P := by
    dsimp [Qa, Qb]; rw [← add_nsmul]; congr 1; omega
  have hQdiff : Qa - Qb = P := by
    dsimp [Qa, Qb]; rw [add_nsmul, one_nsmul, add_sub_cancel_left]
  rw [hQsum, hQdiff] at hadd
  obtain ⟨he1, he2⟩ := addOnePair_eval_K A B p q x
  have h1 : t₂ * (((2 * k + 1) • P).xRep 0 + ((2 * k + 1) • P).xRep 1 * x) =
      (WeierstrassCurve.addSubMap (shortEF K A B) 1).eval (Qa.sym2x Qb) := by
    have := congrFun hadd 1
    simpa [Point.sym2x_eq, P, Point.xRep_some, Pi.smul_apply, smul_eq_mul] using this
  have h2 : t₂ * ((2 * k + 1) • P).xRep 1 =
      (WeierstrassCurve.addSubMap (shortEF K A B) 2).eval (Qa.sym2x Qb) := by
    have := congrFun hadd 2
    simpa [Point.sym2x_eq, P, Point.xRep_some, Pi.smul_apply, smul_eq_mul] using this
  refine ⟨(ta * tb) ^ 2 * t₂, mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hta htb)) ht₂, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [he1, hsym, addSubMap_eval_smul_K, addSubMap_eval_smul_K, ← h1, ← h2]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul]
    rw [he2, hsym, addSubMap_eval_smul_K, ← h2]
    ring

lemma nsmul_eq_zero_imp_eval_psiSq_K (A B : ℚ) (m : ℕ) [DecidableEq K]
    {x y : K} (h : (shortEF K A B).toAffine.Nonsingular x y)
    (hm : m • Point.some x y h = 0) :
    Polynomial.aeval x (psiSq A B m) = 0 := by
  have hstep : ∀ (bs : List Bool) (k : ℕ) (st : (ℚ[X] × ℚ[X]) × (ℚ[X] × ℚ[X])),
      GoodEvalK A B k st.1 → GoodEvalK A B (k + 1) st.2 →
      GoodEvalK A B (evalBits bs k) (bs.foldl (ladderStep (shortE A B)) st).1 := by
    intro bs
    induction bs with
    | nil => intro k st he1 _; exact he1
    | cons b bs ih =>
      intro k st he1 he2
      simp only [evalBits, List.foldl_cons]
      cases b with
      | false =>
        have hfl : ladderStep (shortE A B) st false =
            (doublePair (shortE A B) st.1, addOnePair (shortE A B) st.2 st.1) := by
          unfold ladderStep; simp
        have hnum : (2 * k + if false then 1 else 0) = 2 * k := by simp
        rw [hfl, hnum]
        set p1 := doublePair (shortE A B) st.1
        set p2 := addOnePair (shortE A B) st.2 st.1
        change GoodEvalK A B (evalBits bs (2 * k)) (bs.foldl (ladderStep (shortE A B)) (p1, p2)).1
        exact ih (2 * k) (p1, p2) (goodEvalK_double A B k st.1 he1)
          (goodEvalK_addOne A B k st.2 st.1 he2 he1)
      | true =>
        have htr : ladderStep (shortE A B) st true =
            (addOnePair (shortE A B) st.2 st.1, doublePair (shortE A B) st.2) := by
          unfold ladderStep; simp
        have hnum : (2 * k + if true then 1 else 0) = 2 * k + 1 := by simp
        rw [htr, hnum]
        set p1 := addOnePair (shortE A B) st.2 st.1
        set p2 := doublePair (shortE A B) st.2
        have hd2 : GoodEvalK A B (2 * k + 1 + 1) p2 := by
          have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [h2k2]
          exact goodEvalK_double A B (k + 1) st.2 he2
        change GoodEvalK A B (evalBits bs (2 * k + 1)) (bs.foldl (ladderStep (shortE A B)) (p1, p2)).1
        exact ih (2 * k + 1) (p1, p2) (goodEvalK_addOne A B k st.2 st.1 he2 he1) hd2
  have he0 : GoodEvalK A B 0 (1, 0) := by
    intro x y h
    refine ⟨1, one_ne_zero, ?_⟩
    rw [zero_nsmul, Point.xRep_zero]
    ext i; fin_cases i <;> simp
  have he1 : GoodEvalK A B 1 (X, 1) := by
    intro x y h
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_nsmul, Point.xRep_some]
    ext i; fin_cases i <;> simp
  have hgood : GoodEvalK A B m (mulPolyPair (shortE A B) m) := by
    have h1 := hstep (bits m) 0 ((1, 0), (X, 1)) he0 he1
    rwa [evalBits_bits] at h1
  obtain ⟨t, _, hrep⟩ := hgood x y h
  rw [hm] at hrep
  have h1 := congrFun hrep 1
  simp only [Point.xRep_zero, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero, mul_zero] at h1
  exact h1.symm

lemma finite_nsmul_ker_K (A B : ℚ) [DecidableEq K] [(shortEF K A B).IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) :
    {Q : (shortEF K A B).toAffine.Point | m • Q = 0}.Finite := by
  classical
  have hne : psiSq A B m ≠ 0 := psiSq_ne_zero A B hm
  have hroots : ((psiSq A B m).rootSet K).Finite := Polynomial.rootSet_finite _ K
  have hsub : {Q : (shortEF K A B).toAffine.Point | m • Q = 0} ⊆
      {0} ∪ ⋃ x ∈ (psiSq A B m).rootSet K,
        {Q : (shortEF K A B).toAffine.Point | Q.xRep 0 = x} := by
    intro Q hQ
    cases Q with
    | zero => exact Or.inl rfl
    | some x y hns =>
      right
      refine Set.mem_biUnion (x := x) ?_ (by simp)
      exact Polynomial.mem_rootSet.mpr ⟨hne, nsmul_eq_zero_imp_eval_psiSq_K A B m hns hQ⟩
  exact ((Set.finite_singleton 0).union
    (hroots.biUnion fun x _ => WeierstrassCurve.Affine.finite_preimage_xRep0 x)).subset hsub

lemma finite_nsmul_fiber_K (A B : ℚ) [DecidableEq K] [(shortEF K A B).IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) (R₀ : (shortEF K A B).toAffine.Point) :
    {Q : (shortEF K A B).toAffine.Point | m • Q = R₀}.Finite := by
  by_cases hne : ({Q : (shortEF K A B).toAffine.Point | m • Q = R₀}).Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hne
    refine Set.Finite.of_finite_image (f := fun Q => Q - Q₀) ?_
      (Set.injOn_of_injective (sub_left_injective))
    refine (finite_nsmul_ker_K A B hm).subset ?_
    rintro _ ⟨Q, hQ, rfl⟩
    show m • (Q - Q₀) = 0
    have hsub := map_sub (nsmulAddMonoidHom (α := (shortEF K A B).toAffine.Point) m) Q Q₀
    simp only [nsmulAddMonoidHom_apply] at hsub
    rw [hsub, hQ, hQ₀, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

open Classical in
set_option maxHeartbeats 600000 in
lemma no_galAct_fixed_of_finite_pos_rank {l : T}
    (data : JacobianDescent.JacobianData l)
    (hfin : (Z l).Finite)
    (hpos : 0 < Module.finrank ℤ (shortE data.A data.B).toAffine.Point) :
    ∀ Q : (JacobianDescent.shortCurve (algebraMap ℚ K data.A)
      (algebraMap ℚ K data.B)).toAffine.Point,
      ∃ σ : @JacobianDescent.GalGroup data.M data.instField data.instAlgQ data.v,
        JacobianDescent.jacGalPoint data.isElliptic
          (@JacobianDescent.galK data.M data.instField data.instAlgK data.instAlgQ data.v σ) Q -
          data.cocycle σ ≠ Q := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hE_ell : (JacobianDescent.shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have hEK_ell : (JacobianDescent.shortCurve AK BK).IsElliptic :=
    JacobianDescent.isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (JacobianDescent.shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  intro P₀
  by_contra hfixed
  push Not at hfixed
  let τ₀ : MK ≃ₐ[K] MK := JacobianDescent.translateAut AK BK (-P₀)
  let X' : data.M := data.iso.symm (τ₀ (U EK))
  let Y' : data.M := data.iso.symm (τ₀ (V EK))
  have hX'_fix : ∀ σ : JacobianDescent.GalGroup data.v, σ X' = X' ∧ σ Y' = Y' := by
    intro σ
    let σK : MK ≃+* MK := data.iso.symm.toRingEquiv.trans (σ.toRingEquiv.trans data.iso.toRingEquiv)
    let gK : K ≃ₐ[ℚ] K := JacobianDescent.galK σ
    have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (gK c) := by
      change data.iso (σ (data.iso.symm (algebraMap K MK c))) = algebraMap K MK (JacobianDescent.galK σ c)
      rw [AlgEquiv.commutes, JacobianDescent.galK_spec, AlgEquiv.commutes]
    have hfixA : σK.toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
      change σK (algebraMap K MK (algebraMap ℚ K data.A)) = algebraMap K MK (algebraMap ℚ K data.A)
      rw [hσK_const, AlgEquiv.commutes]
    have hfixB : σK.toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
      change σK (algebraMap K MK (algebraMap ℚ K data.B)) = algebraMap K MK (algebraMap ℚ K data.B)
      rw [hσK_const, AlgEquiv.commutes]
    let t₁ : EK.Point := data.cocycle σ + JacobianDescent.pointMapAlg gK.toAlgHom data.A data.B (-P₀)
    have ht₁_eq : t₁ = -P₀ := by
      dsimp only [t₁]
      rw [map_neg]
      have hfx := hfixed σ
      change JacobianDescent.pointMapAlg gK.toAlgHom data.A data.B P₀ - data.cocycle σ = P₀ at hfx
      conv_rhs => rw [← hfx]
      abel
    have hσK_τ₀ : σK (τ₀ (U EK)) = JacobianDescent.translateAut AK BK t₁ (U EK) ∧
        σK (τ₀ (V EK)) = JacobianDescent.translateAut AK BK t₁ (V EK) := by
      have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
      have : (JacobianDescent.shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
        JacobianDescent.isElliptic_map_shortCurve (algebraMap K MK)
      have h1' : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
          (JacobianDescent.pointMapAlg τ₀.toAlgHom AK BK (JacobianDescent.genPoint AK BK)) =
          JacobianDescent.pointMapAlg (JacobianDescent.translateAut AK BK t₁).toAlgHom AK BK
            (JacobianDescent.genPoint AK BK) := by
        have hg_gen : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
            (JacobianDescent.genPoint AK BK) =
            JacobianDescent.genPoint AK BK + JacobianDescent.constPoint AK BK (data.cocycle σ) := by
          rw [← JacobianDescent.translateAut_gen AK BK (data.cocycle σ)]
          unfold JacobianDescent.genPoint
          rw [JacobianDescent.pointMapFix_some, JacobianDescent.pointMapAlg_some]
          exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨data.gal_U σ, data.gal_V σ⟩
        have hg_const : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
            (JacobianDescent.constPoint AK BK (-P₀)) =
            JacobianDescent.constPoint AK BK
              (JacobianDescent.pointMapAlg gK.toAlgHom data.A data.B (-P₀)) := by
          cases hP : -P₀ with
          | zero => rfl
          | some x y h =>
            dsimp only [JacobianDescent.constPoint]
            rw [JacobianDescent.pointMap_some, JacobianDescent.pointMapFix_some,
              JacobianDescent.pointMapAlg_some, JacobianDescent.pointMap_some]
            exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const x, hσK_const y⟩
        rw [JacobianDescent.translateAut_gen, map_add, hg_gen, hg_const,
          JacobianDescent.translateAut_gen, add_assoc, ← map_add]
      unfold JacobianDescent.genPoint at h1'
      rw [JacobianDescent.pointMapAlg_some, JacobianDescent.pointMapFix_some,
        JacobianDescent.pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at h1'
      exact h1'
    rw [ht₁_eq] at hσK_τ₀
    constructor
    · apply data.iso.injective
      simpa only [X', σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        data.iso.apply_symm_apply] using hσK_τ₀.1
    · apply data.iso.injective
      simpa only [Y', σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        data.iso.apply_symm_apply] using hσK_τ₀.2
  have hX'_mem : X' ∈ JacobianDescent.coords data.v :=
    (JacobianDescent.fixed_iff_general data.full_v X').mpr (fun σ => (hX'_fix σ).1)
  have hY'_mem : Y' ∈ JacobianDescent.coords data.v :=
    (JacobianDescent.fixed_iff_general data.full_v Y').mpr (fun σ => (hX'_fix σ).2)
  let J : IntermediateField ℚ data.M := IntermediateField.adjoin ℚ ({X', Y'} : Set data.M)
  have hJ_le : J ≤ JacobianDescent.coords data.v := IntermediateField.adjoin_le_iff.mpr (by
    rintro z (rfl | rfl)
    · exact hX'_mem
    · exact hY'_mem)
  have hJ_top : IntermediateField.adjoin J (Set.range (algebraMap K data.M)) = ⊤ := by
    apply top_unique
    intro z _
    have hzK : z ∈ IntermediateField.adjoin K ({X', Y'} : Set data.M) := by
      let w := τ₀.symm (data.iso z)
      obtain ⟨p, q0, d, _, hw⟩ := represent EK w
      have hmem_p (r : K[X]) : data.iso.symm (τ₀ (aeval (U EK) r)) ∈
          IntermediateField.adjoin K ({X', Y'} : Set data.M) := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add]; exact add_mem h₁ h₂
        | monomial n c =>
          simp only [aeval_monomial, map_mul, map_pow]
          rw [τ₀.commutes c, data.iso.symm.commutes c]
          exact mul_mem (IntermediateField.algebraMap_mem _ c)
            (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) n)
      have hzw : z = (data.iso.symm (τ₀ (aeval (U EK) p)) +
          data.iso.symm (τ₀ (aeval (U EK) q0)) * Y') /
          data.iso.symm (τ₀ (aeval (U EK) d)) := by
        have h1' : τ₀ w = data.iso z := τ₀.apply_symm_apply (data.iso z)
        have h2' := congrArg (fun a => data.iso.symm (τ₀ a)) hw
        rw [h1', data.iso.symm_apply_apply] at h2'
        simpa only [map_div₀, map_add, map_mul] using h2'
      rw [hzw]
      exact div_mem (add_mem (hmem_p p) (mul_mem (hmem_p q0)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)))) (hmem_p d)
    refine ((IntermediateField.adjoin_subset_adjoin_iff K).mpr ?_ :
      (IntermediateField.adjoin K ({X', Y'} : Set data.M) : Set data.M) ⊆
        IntermediateField.adjoin J (Set.range (algebraMap K data.M))) hzK
    refine ⟨IntermediateField.subset_adjoin _ _, ?_⟩
    rintro a (rfl | rfl)
    · exact IntermediateField.algebraMap_mem _
        (⟨X', IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩ : J)
    · exact IntermediateField.algebraMap_mem _
        (⟨Y', IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩ : J)
  have hcoords_eq : JacobianDescent.coords data.v = J :=
    JacobianDescent.recover_general data.full_v data.constants J hJ_le hJ_top
  let EQ := (JacobianDescent.shortCurve data.A data.B).toAffine
  let XQ : JacobianDescent.coords data.v := ⟨X', hX'_mem⟩
  let YQ : JacobianDescent.coords data.v := ⟨Y', hY'_mem⟩
  have hXY_eqn : YQ ^ 2 = XQ ^ 3 + algebraMap ℚ (JacobianDescent.coords data.v) data.A * XQ +
      algebraMap ℚ (JacobianDescent.coords data.v) data.B := by
    apply Subtype.ext
    have hcoe (r : ℚ) : ((algebraMap ℚ (JacobianDescent.coords data.v) r :
        JacobianDescent.coords data.v) : data.M) = algebraMap K data.M (algebraMap ℚ K r) := by
      have h1' : ((algebraMap ℚ (JacobianDescent.coords data.v) r :
          JacobianDescent.coords data.v) : data.M) = algebraMap ℚ data.M r :=
        (IsScalarTower.algebraMap_apply ℚ (JacobianDescent.coords data.v) data.M r).symm
      rw [h1']
      exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
        ((algebraMap K data.M).comp (algebraMap ℚ K))) r
    change Y' ^ 2 = X' ^ 3 +
      ((algebraMap ℚ (JacobianDescent.coords data.v) data.A : JacobianDescent.coords data.v) : data.M) * X' +
      ((algebraMap ℚ (JacobianDescent.coords data.v) data.B : JacobianDescent.coords data.v) : data.M)
    rw [hcoe data.A, hcoe data.B]
    apply data.iso.injective
    have hsq := congrArg τ₀ (JacobianDescent.shortCurve_V_sq AK BK)
    have hτc (c : K) : τ₀ (algebraMap K MK c) = algebraMap K MK c := AlgEquiv.commutes τ₀ c
    simp only [map_pow, map_add, map_mul] at hsq
    rw [hτc AK, hτc BK] at hsq
    simpa only [X', Y', map_pow, map_add, map_mul, AlgEquiv.commutes, data.iso.apply_symm_apply] using hsq
  have hXQ_tr : Transcendental ℚ XQ := by
    rintro ⟨p, hp0, hpe⟩
    have haM : IsAlgebraic ℚ X' := by
      refine ⟨p, hp0, ?_⟩
      have hval (r : ℚ[X]) : ((aeval XQ r : JacobianDescent.coords data.v) : data.M) = aeval X' r := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
        | monomial n c =>
          simp only [aeval_monomial, IntermediateField.coe_mul, IntermediateField.coe_pow]
          congr 1
          exact (IsScalarTower.algebraMap_apply ℚ (JacobianDescent.coords data.v) data.M c).symm
      rw [← hval, hpe, IntermediateField.coe_zero]
    have haK : IsAlgebraic K X' := haM.tower_top K
    have haU : IsAlgebraic K (U EK) := by
      have h1' : IsAlgebraic K (data.iso X') :=
        (isAlgebraic_algHom_iff data.iso.toAlgHom data.iso.injective).mpr haK
      rw [show data.iso X' = τ₀ (U EK) from data.iso.apply_symm_apply _] at h1'
      exact (isAlgebraic_algHom_iff τ₀.toAlgHom τ₀.injective).mp h1'
    exact trU EK haU
  have he2 : EQ.polynomial.eval₂ (aeval (R := ℚ) XQ).toRingHom YQ = 0 :=
    JacobianDescent.shortCurve_eval₂_eq_zero data.A data.B hXY_eqn
  let f0 : EQ.CoordinateRing →ₐ[ℚ] JacobianDescent.coords data.v :=
    AdjoinRoot.liftAlgHom EQ.polynomial (aeval XQ) YQ he2
  have hfi : Function.Injective f0 := by
    apply (injective_iff_map_eq_zero f0).mpr
    intro b hb
    by_contra hbn
    obtain ⟨d, hdn, r, hr⟩ := clear_denom EQ b hbn
    exact hXQ_tr ⟨d, hdn, by
      rw [← AdjoinRoot.liftAlgHom_of EQ.polynomial (aeval XQ) YQ he2 d]
      change f0 (algebraMap ℚ[X] EQ.CoordinateRing d) = 0
      rw [hr, map_mul, hb, zero_mul]⟩
  let f : EQ.FunctionField →ₐ[ℚ] JacobianDescent.coords data.v := IsFractionRing.liftAlgHom hfi
  have hfa (a : EQ.CoordinateRing) : f (algebraMap EQ.CoordinateRing EQ.FunctionField a) = f0 a :=
    IsFractionRing.lift_algebraMap (g := f0.toRingHom) hfi a
  have hfU : f (U EQ) = XQ := (hfa _).trans ((AdjoinRoot.liftAlgHom_of _ _ _ _ X).trans (aeval_X _))
  have hfV : f (V EQ) = YQ := (hfa _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)
  have hsurj : Function.Surjective f := by
    intro z
    have hzJ : (z : data.M) ∈ J := hcoords_eq ▸ z.property
    have hmem : ∀ w ∈ J, ∃ q0 : EQ.FunctionField, (f q0 : data.M) = w := by
      intro w hw
      induction hw using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨U EQ, congrArg Subtype.val hfU⟩
        · exact ⟨V EQ, congrArg Subtype.val hfV⟩
      | algebraMap r =>
        refine ⟨algebraMap ℚ EQ.FunctionField r, ?_⟩
        rw [AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply ℚ (JacobianDescent.coords data.v) data.M r).symm
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨q₁, hq₁⟩ := h₁
        obtain ⟨q₂, hq₂⟩ := h₂
        exact ⟨q₁ + q₂, by rw [map_add]; exact congrArg₂ (· + ·) hq₁ hq₂⟩
      | mul y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨q₁, hq₁⟩ := h₁
        obtain ⟨q₂, hq₂⟩ := h₂
        exact ⟨q₁ * q₂, by rw [map_mul]; exact congrArg₂ (· * ·) hq₁ hq₂⟩
      | inv y _ h =>
        obtain ⟨q0, hq0⟩ := h
        exact ⟨q0⁻¹, by rw [map_inv₀]; exact congrArg Inv.inv hq0⟩
    obtain ⟨q0, hq0⟩ := hmem z hzJ
    exact ⟨q0, Subtype.ext hq0⟩
  let birat : EQ.FunctionField ≃ₐ[ℚ] JacobianDescent.coords data.v :=
    AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  let v0 : EQ.FunctionField :=
    birat.symm ⟨data.v 0, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  let v1 : EQ.FunctionField :=
    birat.symm ⟨data.v 1, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
  have hv_zero : MvPolynomial.aeval ![v0, v1] (poly l) = 0 := by
    apply birat.injective
    apply Subtype.ext
    rw [map_zero, IntermediateField.coe_zero]
    have hmap (p : MvPolynomial (Fin 2) ℤ) :
        ((birat (MvPolynomial.aeval ![v0, v1] p) : JacobianDescent.coords data.v) : data.M) =
          MvPolynomial.aeval data.v p := by
      induction p using MvPolynomial.induction_on with
      | C m =>
        simp only [MvPolynomial.aeval_C]
        have h1' : algebraMap ℤ EQ.FunctionField m = (m : _) :=
          RingHom.congr_fun (Subsingleton.elim _ (Int.castRingHom _)) m
        have h2' : algebraMap ℤ data.M m = (m : data.M) :=
          RingHom.congr_fun (Subsingleton.elim _ (Int.castRingHom _)) m
        rw [h1', map_intCast, h2']
        exact map_intCast (JacobianDescent.coords data.v).val m
      | add p₁ p₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
      | mul_X p k h =>
        simp only [map_mul, MvPolynomial.aeval_X, IntermediateField.coe_mul, h]
        congr 1
        fin_cases k
        · change ((birat v0 : JacobianDescent.coords data.v) : data.M) = data.v 0
          rw [birat.apply_symm_apply]
        · change ((birat v1 : JacobianDescent.coords data.v) : data.M) = data.v 1
          rw [birat.apply_symm_apply]
    rw [hmap (poly l)]
    exact data.aeval_zero
  have hv_tr : Transcendental ℚ v0 ∨ Transcendental ℚ v1 := by
    obtain ⟨k, hk⟩ := data.exists_trans
    have htrQ (w : EQ.FunctionField)
        (hw : Transcendental K ((birat w : JacobianDescent.coords data.v) : data.M)) :
        Transcendental ℚ w := by
      intro ha
      have haM : IsAlgebraic ℚ ((birat w : JacobianDescent.coords data.v) : data.M) := by
        obtain ⟨p, hp0, hpe⟩ := ha
        refine ⟨p, hp0, ?_⟩
        have hval (r : ℚ[X]) : ((birat (aeval w r) : JacobianDescent.coords data.v) : data.M) =
            aeval ((birat w : JacobianDescent.coords data.v) : data.M) r := by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
          | monomial n c =>
            simp only [aeval_monomial, map_mul, map_pow, AlgEquiv.commutes,
              IntermediateField.coe_mul, IntermediateField.coe_pow]
            congr 1
            exact (IsScalarTower.algebraMap_apply ℚ (JacobianDescent.coords data.v) data.M c).symm
        rw [← hval, hpe, map_zero, IntermediateField.coe_zero]
      exact hw (haM.tower_top K)
    fin_cases k
    · left; exact htrQ v0 (by rw [birat.apply_symm_apply]; exact hk)
    · right; exact htrQ v1 (by rw [birat.apply_symm_apply]; exact hk)
  have hE_shortE : (shortE data.A data.B).IsElliptic := data.isElliptic
  have hEinf : Infinite (shortE data.A data.B).toAffine.Point :=
    infinite_of_finrank_pos (shortE data.A data.B) hpos
  exact (JacobianDescent.infinite_zeros_of_elliptic_func_map data.A data.B hEinf v0 v1 hv_zero hv_tr) hfin

end TorsionAndFixedPoint

end Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel
