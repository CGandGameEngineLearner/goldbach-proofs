-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Length.Level.LengthDerivative

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels
variable {I J : RIdeal (𝒪 E)} {n : ℕ}

theorem le_share_piIdeal : n * share I J ≤ share (pw n I) (pw n J) := by
  simp only [share.eq_1 I, ENNReal.mul_iSup, iSup_le_iff, ← mul_div_assoc]
  exact fun Z l s _ => ENNReal.div_le_of_le_mul' (level_piIdeal.ge.trans (lev_le_share (piIdeal_mono l) s))

theorem saturated_piIdeal (h : Saturated I) : Saturated (pw n I) := by rw [pw, ← iInf_comap_proj]; exact .iInf fun _ => h.comap _

theorem exists_model [IsLat (𝒪 E) M] [IsLat (𝒪 E) N] : ∃ (n : ℕ) (a : 𝒪 E) (i : M →ₗ[(𝒪 E)ᵐᵒᵖ] Fin n → 𝒪 E) (j : N →ₗ[(𝒪 E)ᵐᵒᵖ] Fin n → 𝒪 E)
    (q : (Fin n → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] N), LeftInverse q j ∧ f.range.map j = pw n (img a) ∧ ∀ x, f x = q (a • i x) := by
  obtain ⟨n, p, o⟩ := exists_onto (Module.Finite.fg_top (R := (𝒪 E)ᵐᵒᵖ) (M := M × N))
  obtain ⟨i, h⟩ := p.exists_rightInverse_of_surjective (by simpa using o)
  replace h x : p (i x) = x := LinearMap.congr_fun h x
  obtain ⟨S, u, k⟩ := exists_diag fun _ : Unit => i ∘ₗ LinearMap.inr _ M N ∘ₗ f ∘ₗ LinearMap.fst _ M N ∘ₗ p
  obtain ⟨a, e⟩ := k ()
  refine ⟨n, a, S ∘ₗ i ∘ₗ .inl _ M N, S ∘ₗ i ∘ₗ .inr _ M N, .snd _ M N ∘ₗ p ∘ₗ S, fun _ => by simp [u _, h], ?_, fun _ => by simp [← e, u _, h]⟩
  ext y; simp only [mem_piIdeal_img, ← e, ← LinearMap.range_comp, LinearMap.mem_range]
  exact ⟨fun ⟨x, r⟩ => ⟨S (i (x, 0)), by simpa [u _, h] using r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem exists_lower [IsLat (𝒪 E) M] (g : Y.FG) (p : 0 ≤ s) :
    ∃ Z, Saturated Z ∧ mulϖ s Z ≤ Y ∧ Y ≤ Y ⊓ Z ⊔ times (above E s) ⊤ ∧ Rk ⊤ Z = share (mulϖ s ⊤) Y := by
  have := IsLat.of_fg g
  obtain ⟨n, a, -, j, q, u, e, -⟩ := exists_model Y.subtype
  rw [range_subtype] at e
  obtain ⟨b, h⟩ := exists_splits s (a : E)
  let d := 𝒪.mk _ h.left
  have sat : Saturated ((pw n (img d)).comap j) := (saturated_piIdeal (saturated_img (e := d) (𝒪.ext h.idem_left))).comap j
  have l : mulϖ s (pw n (img d)) ≤ Y.map j := by
    rw [e, mulUniformizer_power]
    exact piIdeal_mono (mulϖ_le_iff.2 (img_le.2 fun c k => mem_img.2 ⟨.mk _ (le_v_mul_of_le (r := 0) h.inv k (by simp)), 𝒪.ext (mul_assoc ..)⟩))
  have k : mulϖ s ((pw n (img d)).comap j) ≤ Y := by grw [← map_le_map_iff_of_injective u.injective, map_mulϖ, Submodule.map_comap_le, l]
  refine ⟨_, sat, k, fun y m => ?_, le_antisymm ?_ (by grw [← k, saturated_bot.share_mulϖ_eq, sat.share_eq])⟩
  · obtain ⟨x, r⟩ := mem_piIdeal_img.1 (e.le (mem_map_of_mem m))
    obtain ⟨z, mz, w⟩ := e.ge (mem_piIdeal_img.2 ⟨𝒪.mk _ h.right • x, rfl⟩)
    rw [smul_smul, show a * 𝒪.mk _ h.right = d * a from 𝒪.ext (mul_assoc ..).symm] at w
    refine Submodule.mem_sup.2 ⟨z, ⟨mz, by simp [w, mul_assoc]⟩, q (j (y - z)), ?_, by simp [u _]⟩
    refine times_mono le_rfl le_top ((map_times q).le (mem_map_of_mem (mem_times_pi.2 fun i => ?_)))
    rw [map_sub, ← r, w, ← sub_smul]; exact (above E s).mul_mem_right (a := a - d * a) (x i) h.null
  · have r : Saturated (Submodule.map j ⊤) := by
      convert saturated_bot.comap (j ∘ₗ q - .id); ext x
      exact ⟨fun ⟨y, _, e⟩ => by simp [← e, u _], fun m => ⟨q x, trivial, sub_eq_zero.1 m⟩⟩
    rw [← Rk.map_left, ← ENNReal.add_le_add_iff_left (Rk.ne_top ⊤ (Submodule.map j ⊤)),
      Rk.add_of_le le_top ((mulϖ_le_iff.1 (l.trans (Submodule.map_mono le_top))).trans r.divϖ_eq.le)]
    calc _ = n * share (mulϖ s ⊤) (img a) := by rw [← piIdeal_top, gauge_piIdeal, Rk_top_img, share_mulϖ_img p, ← h.rank_left]; rfl
      _ ≤ _ := by
        grw [le_share_piIdeal, ← mulUniformizer_power, piIdeal_top, ← e, share_triangle _ (mulϖ s (Submodule.map j ⊤)), saturated_bot.share_mulϖ_eq, r.share_eq, ← map_mulϖ, share_map_le]

theorem exists_below (s : ℝ) (a : E) : ∃ c, s ≤ v c ∧ .ofReal ‖a - c‖ ≤ ⨆ r < s, ENNReal.ofReal (rks r a) := by
  obtain ⟨b, h⟩ := exists_splits s a
  obtain ⟨c, k⟩ := exists_splits (-s) b
  refine ⟨a - a * b * a + a * b * c * (b * a), le_v_add h.rest ((le_v_of_le k.inv (by simp)).trans ((v_le_mul_left h.left _).trans (v_le_mul_right h.right _))), ?_⟩
  grw [show a - (a - a * b * a + a * b * c * (b * a)) = a * (b - b * c * b) * a by noncomm_ring, rank_mul_le_left, rank_mul_le_right, k.rank_rest]
  refine le_of_tendsto (ENNReal.tendsto_ofReal (((tendsto_rks_right (-s) b).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).const_sub _)) ?_
  filter_upwards [self_mem_nhdsWithin] with r l
  refine le_iSup₂_of_le (-r) (neg_lt.1 l) (ENNReal.ofReal_le_ofReal ?_)
  simpa [rks_idem h.idem_left le_rfl, h.rank_left, h.rank] using rks_mul_le (-r) r a b

end Levels

section
variable [IsLat (𝒪 E) M]

structure SplitsMap (s : ℝ) (M' M'' : Submodule (𝒪 E)ᵐᵒᵖ M) (N' N'' : Submodule (𝒪 E)ᵐᵒᵖ N) : Prop where
  source : IsCompl M' M''
  target : IsCompl N' N''
  map_le : M'.map f ≤ N'
  le_map : mulϖ s N' ≤ M'.map f
  injective : Disjoint M' f.ker
  rest : M''.map f ≤ mulϖ s N''
  rk_eq : Rk M' ⊥ = Rk N' ⊥
  rk_rest : Rk N'' ⊥ = share (mulϖ s ⊤) f.range

end

variable [Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (M ⧸ Y)]

end QuaternionForms
