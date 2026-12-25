module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.AddSmulMemDistAddLeftTheory

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

noncomputable def comapSubmodule_5 : TensorValuation EuclideanPlane := G.comapSubmodule fun p => ι (c + p)

noncomputable def existsBetweenMulPos (s : ℝ) : TensorValuation EuclideanPlane :=
  ((comapSubmodule_5 G ι c).comapSubmodule fun p => s • p).evalIff |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem comapSubmoduleIdentity_87 {s : ℝ} (hs : 0 < s) (x : LabelledTensor EuclideanPlane) :
    (existsBetweenMulPos G ι c s).val x = s⁻¹ * (comapSubmodule_5 G ι c).val (labelledTensor x.T fun v => s • x.y v) := by
  rw [existsBetweenMulPos, TensorValuation.evalIffEqMul_2, abs_of_pos hs]
  rfl

theorem evalIffComapSubmodule {O : MemConstMaxMaxData} (h : G.distLeAdd O) (s : ℝ) : (existsBetweenMulPos G ι c s).distLeAdd O :=
  TensorValuation.distLeAdd.evalIff (TensorValuation.distLeAdd.comapSubmodule (TensorValuation.distLeAdd.comapSubmodule h _) _) _ _

theorem polynomialEqMul_2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : LabelledTensor EuclideanPlane) :
    (existsBetweenMulPos G ι c s).val (labelledTensor x.T fun v => t • x.y v) = t * (existsBetweenMulPos G ι c (s * t)).val x := by
  rw [comapSubmoduleIdentity_87 G ι c hs, comapSubmoduleIdentity_87 G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set EuclideanPlane}

theorem yMembership_5 (hc : H ∈ 𝓝 c) (p : EuclideanPlane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem comapSubmoduleBound_14 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabelledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (comapSubmodule_5 G ι c).val (labelledTensor x.T fun v => r • x.y v) ≤ r * (comapSubmodule_5 G ι c).val x := by
  have h := G.evalLePow x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.const x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem comapSubmoduleBound_10 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabelledTensor EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (existsBetweenMulPos G ι c r).val x ≤ (comapSubmodule_5 G ι c).val x := by
  rw [comapSubmoduleIdentity_87 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact comapSubmoduleBound_14 G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem tendstoGt_33 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : LabelledTensor EuclideanPlane) : ∃ a, Tendsto (fun s => (existsBetweenMulPos G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => yMembership_5 hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact TensorValuation.valueNonneg_3 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := comapSubmoduleBound_10 G hH (mem_of_mem_nhds hc) hι (labelledTensor x.T fun v => t • x.y v) (hmem ht) hr
  rw [polynomialEqMul_2 G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (existsBetweenMulPos G ι c s).val x ≤ (existsBetweenMulPos G ι c t).val x
  rwa [comapSubmoduleIdentity_87 G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem distIdentity_142 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : EuclideanPlane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (existsBetweenMulPos G ι c s).d p q = dist p q := by
  filter_upwards [yMembership_5 hc p, yMembership_5 hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [existsBetweenMulPos, comapSubmodule_5, TensorValuation.evalIffEqMul, TensorValuation.comapSubmoduleIdentity_4, TensorValuation.comapSubmoduleIdentity_4, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem eqOrLtZeroMul (F : Flat) (h : ∀ x, Tendsto (fun s => (existsBetweenMulPos G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.IsPositivelyHomogeneous := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.const x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (polynomialEqMul_2 G ι c hs ht x).symm

theorem comapSubmoduleBound_5 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPositivelyHomogeneous ∧ (∀ O, G.distLeAdd O → F.distLeAdd O) ∧
      ∀ x : LabelledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (comapSubmodule_5 G ι c).val x := by
  choose f hf using tendstoGt_33 G hH hc hι
  obtain ⟨F, rfl, hmodImpl⟩ := TensorValuation.existsTendstoNhdsUniqueTendstoConst (existsBetweenMulPos G ι c) f hf
  have hDistIdentity_13 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensorValuation.tendstoGt_3 hf p q)
      (tendsto_const_nhds.congr' ((distIdentity_142 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, hDistIdentity_13⟩, eqOrLtZeroMul G _ hf, fun O hO => hmodImpl O (.of_forall (evalIffComapSubmodule G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact comapSubmoduleBound_10 G hH (mem_of_mem_nhds hc) hι x hx hs

end ArithmeticProofFramework.AddSmulMemDistAddLeftTheory
