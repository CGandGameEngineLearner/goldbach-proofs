import Conjectures.LanglandsBridges.Assembly.Core.Cosets

open MeasureTheory LiuSynthesis
namespace LiuAssembly
noncomputable section

variable {H L : Type} [Group H] [Group L] (K : Subgroup H) (p : H →* L)
    (φ : L → ℂ)

/-- Eigenvalue divided by the number of right cosets, equivalently the
spherical matrix coefficient. The test is independent of enumeration. -/
def MeanEigen (J : Subgroup L) (φ : L → ℂ) (a : L) (c : ℂ) : Prop :=
  ∀ (n : ℕ) (b : Fin n → L), Reps J a n b →
    ∀ l, ∑ i, φ (l * b i) = (n : ℂ) * c * φ l

variable [TopologicalSpace H] [IsTopologicalGroup H]
    (ho : IsOpen (K : Set H))
    (hf : ∀ u ∈ K, ∀ l, φ (l * p u) = φ l)

include ho hf in
theorem lc_translated (l : L) (s : H) :
    IsLocallyConstant (fun k : K => φ (l * p k.val⁻¹ * p s)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  let d (b : K) := s⁻¹ * a.val * b.val⁻¹ * s
  have hd : Continuous d := by unfold d; fun_prop
  refine ⟨d ⁻¹' (K : Set H),ho.preimage hd,?_,?_⟩
  · change d a ∈ K
    simp [d,mul_assoc]
  intro b hb
  have e := hf (d b) hb (l * p a.val⁻¹ * p s)
  simpa only [d,map_mul,map_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using e

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]

include ho hf in
theorem one_average (l : L) (s : H) (c : ℂ)
    (he : MeanEigen (K.map p) φ (p s) c) :
    (∫ k : K, φ (l * p k.val⁻¹ * p s) ∂μ) = μ.real Set.univ • (c * φ l) := by
  have hc : IsCompact (K : Set H) := isCompact_iff_compactSpace.mpr inferInstance
  let C := partition (K.map p) (p s) (projected_small K p s (small K ho hc))
  let F (i : Fin C.n) (k : K) := φ (l * p k.val⁻¹ * C.b i)
  have h (i : Fin C.n) : ∃ a : K, F i = fun k => φ (l * p (a⁻¹*k).val⁻¹ * p s) := by
    obtain ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,hb'⟩ := DoubleCoset.mem_doubleCoset.mp
      ((C.reps.1 (C.b i)).mpr ⟨i,by simp⟩)
    refine ⟨⟨a,ha⟩,?_⟩
    funext k
    simp only [F,hb',Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,map_mul]
    simpa only [mul_assoc] using hf b hb (l * p k.val⁻¹ * p a * p s)
  have hi (i : Fin C.n) : Integrable (F i) μ := by
    obtain ⟨a,ha⟩ := h i
    rw [ha]
    exact ((lc_translated K p φ ho hf l s).continuous.comp
      (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hav (i : Fin C.n) : ∫ k, F i k ∂μ = ∫ k : K, φ (l * p k.val⁻¹ * p s) ∂μ := by
    obtain ⟨a,ha⟩ := h i
    rw [ha]
    exact integral_mul_left_eq_self (fun k : K => φ (l * p k.val⁻¹ * p s)) a⁻¹
  have hsum (k : K) : ∑ i, F i k = (C.n : ℂ) * c * φ l := by
    unfold F
    rw [he _ _ C.reps,hf _ (K.inv_mem k.property)]
  have e := integral_finsetSum (μ := μ) Finset.univ (f := F) (fun i _ => hi i)
  simp only [hsum,integral_const,hav,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  apply mul_left_cancel₀ (C.card_ne_zero (K.map p))
  rw [← e,mul_assoc,mul_smul_comm]

include ho hf μ in
theorem many_average {n : ℕ} (s : Fin n → H) (a c : Fin n → ℂ)
    (he : ∀ i, MeanEigen (K.map p) φ (p (s i)) (c i)) (l : L) (y : ℂ)
    (hy : ∀ k : K, ∑ i, a i * φ (l * p k.val⁻¹ * p (s i)) = y) :
    y = (∑ i, a i * c i) * φ l := by
  have hi (i : Fin n) : Integrable (fun k : K => a i * φ (l * p k.val⁻¹ * p (s i))) μ :=
    ((lc_translated K p φ ho hf l (s i)).continuous.const_mul (a i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := integral_finsetSum (μ := μ) Finset.univ
    (f := fun i (k : K) => a i * φ (l * p k.val⁻¹ * p (s i))) (fun i _ => hi i)
  have hw (i : Fin n) := one_average K p φ ho hf μ l (s i) (c i) (he i)
  simp only [hy,integral_const,integral_const_mul,hw] at e
  apply (smul_right_injective ℂ (show μ.real Set.univ ≠ 0 from measureReal_univ_pos.ne'))
  dsimp only
  rw [e,Finset.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,mul_smul_comm]

end
end LiuAssembly
#print axioms LiuAssembly.one_average
#print axioms LiuAssembly.many_average
