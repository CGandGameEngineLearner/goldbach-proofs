-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Adelic.Operators.Convolution

noncomputable section
namespace Maass.Adelic.Operators
open Filter Topology MeasureTheory Set
open scoped MatrixGroups ContDiff Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {φ : G ℓ → ℝ} {M : ℕ}

theorem smooth_of (c : HasCompactSupport φ) (i : ∀ᶠ u in 𝓝 1, ∀ g, φ (g * fin u) = φ g)
    (d : ∀ g, ∃ F : Mat → ℝ, ContDiff ℝ ∞ F ∧ ∀ r, φ (g * real r) = F r) : Smooth φ := by
  refine ⟨continuous_iff_continuousAt.2 fun g s n => ?_, c, i, d⟩
  obtain ⟨F, d, e⟩ := d g
  have : Continuous fun r => φ (g * real r) := (d.continuous.comp continuous_subtype_val).congr fun r => (e r).symm
  refine (eventually_real_fin g (this.tendsto' 1 _ (by simp) n) i).mono ?_
  rintro _ ⟨r, a, u, b, rfl⟩
  exact mem_of_eq_of_mem (b _) a

theorem exists_even {s : Set SL(2, ℝ)} (n : s ∈ 𝓝 1) : ∃ F : Mat → ℝ, ContDiff ℝ ∞ F ∧ (∀ m, 0 ≤ F m) ∧ F (1 : SL(2, ℝ)) ≠ 0 ∧
    ∀ r : SL(2, ℝ), F (-r : SL(2, ℝ)) = F r ∧ (F r ≠ 0 → r ∈ s ∨ -r ∈ s) := by
  obtain ⟨t, n, l⟩ := exists_nhds_mat n
  obtain ⟨f, a, -, d, b, e⟩ := exists_contDiff_tsupport_subset (n := ⊤) n
  have p m := (b (mem_range_self m)).1
  have k (r : SL(2, ℝ)) (h : r ∉ s) : f r = 0 := not_not.1 fun e => h (l (a (subset_tsupport f e)))
  refine ⟨fun m => f m + f (-m), by fun_prop, fun m => add_nonneg (p _) (p _), by grind, fun r => ⟨?_, ?_⟩⟩
  · exact (add_comm ..).trans (congrArg (f · + _) (neg_neg (r : Mat)))
  · contrapose!; exact fun h => congr($(k r h.1) + $(k _ h.2)).trans (add_zero 0)

theorem exists_unit {W : Subgroup (G ℓ)} (c : IsCompact (W : Set (G ℓ))) (f : W ≤ fin.range) (z : M ≠ 0) (o : V ℓ M ≤ W) {s} (n : s ∈ 𝓝 1) :
    ∃ b : G ℓ → ℝ, Smooth b ∧ (∀ g, 0 ≤ b g) ∧ ∫ g, b g = 1 ∧ b.support ⊆ real '' s * (W : Set (G ℓ)) ∧ (W = U ℓ M → OfLevel M b) := by
  classical
  obtain ⟨t, n, l, c'⟩ := local_compact_nhds n
  obtain ⟨F, d, p, one, k⟩ := exists_even n
  have neg r : real (ℓ := ℓ) (-r) = real r := by rw [← neg_one_mul, map_mul, real_eq_one.2 (.inr rfl), one_mul]
  let P (g : G ℓ) := ∃ r, ∃ w ∈ W, g = real r * w
  obtain ⟨b, e, e'⟩ : ∃ b : G ℓ → ℝ, (∀ r, ∀ w ∈ W, b (real r * w) = F r) ∧ ∀ g, ¬P g → b g = 0 := by
    refine ⟨fun g => if h : P g then F h.choose else 0, fun r w m => ?_, fun g h => by simp only [h, ↓reduceDIte]⟩
    have h : P (real r * w) := ⟨r, w, m, rfl⟩
    simp only [h, ↓reduceDIte]
    obtain ⟨w', m', e⟩ := h.choose_spec
    generalize h.choose = r' at e
    obtain ⟨u, q⟩ := f (mul_mem m (inv_mem m'))
    have := real_eq_one.1 (real_mul_fin_eq_one (r := r'⁻¹ * r) (u := u) |>.1 (by rw [q, eq_inv_mul_iff_mul_eq.2 e]; simp [mul_assoc])).1
    simp only [inv_mul_eq_iff_eq_mul, mul_one, mul_neg] at this
    obtain rfl | rfl := this
    exacts [rfl, (k _).1.symm]
  have S : b.support ⊆ real '' t * (W : Set (G ℓ)) := fun g h => by
    obtain ⟨r, w, m, rfl⟩ := not_imp_comm.1 (e' g) h
    exact mul_mem_mul (((k r).2 (e r w m ▸ h)).elim (⟨_, ·, rfl⟩) (⟨_, ·, neg r⟩)) m
  have T g (h : ¬P g) r w (m : w ∈ W) : b (g * real r * w) = 0 := e' _ fun ⟨r', w', m', e⟩ => by
    obtain ⟨u, q⟩ := f (mul_mem m' (inv_mem m))
    exact h ⟨r' * r⁻¹, _, mul_mem m' (inv_mem m), by rw [← q, map_mul, (commute_real_fin ..).right_comm, q, ← mul_assoc, ← e]; simp⟩
  have I w (m : w ∈ W) g : b (g * w) = b g := by
    obtain ⟨r, w', m', rfl⟩ | h := em (P g)
    · rw [mul_assoc, e _ _ (mul_mem m' m), e _ _ m']
    · simpa [e' g h] using T g h 1 w m
  have sm : Smooth b := by
    refine smooth_of (.of_support_subset_isCompact ((c'.image continuous_real).mul c) S)
      (eventually_of_mem ((isOpen_principal z).mem_nhds (one_mem _)) fun u m => I _ (o ⟨u, m, rfl⟩)) fun g => ?_
    obtain ⟨r, w, m, rfl⟩ | h := em (P g)
    · obtain ⟨u, rfl⟩ := f m
      exact ⟨fun m => F fun i j => ∑ k, r i k * m k j, by fun_prop, fun r' => by rw [← (commute_real_fin ..).right_comm, ← map_mul, e _ _ m]; rfl⟩
    · exact ⟨fun _ => 0, contDiff_const, fun r => by simpa using T g h r 1 (one_mem _)⟩
  have N g : 0 ≤ b g := by
    obtain ⟨r, w, m, rfl⟩ | h := em (P g)
    exacts [e r w m ▸ p _, (e' g h).ge]
  have pos : 0 < ∫ g, b g := sm.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero sm.compact N ((e 1 1 (one_mem _)).trans_ne one)
  refine ⟨_, sm.smul (∫ g, b g)⁻¹, fun g => mul_nonneg (by positivity) (N g), by simp [integral_const_mul, pos.ne'],
    (Function.support_const_smul_subset ..).trans (S.trans (by gcongr)), ?_⟩
  rintro rfl
  refine ⟨fun u m g => by simp [I u m], fun a m g => congrArg ((∫ g, b g)⁻¹ * ·) ?_⟩
  have J a (m : a ∈ DiagonalModLevelUnits ℓ M) g (h : b g ≠ 0) : b (conj (finiteAdelicGL a) g) = b g := by
    obtain ⟨r, w, i, rfl⟩ := not_imp_comm.1 (e' g) h
    rw [map_mul, conj_finiteAdelicGL_real, e _ _ (conj_mem_U m i), e _ _ i]
  have x := J a⁻¹ (inv_mem m) (conj (finiteAdelicGL a) g)
  rw [map_inv, map_inv, MulAut.inv_apply_self] at x
  have y := J a m g
  clear * - x y; grind

end Maass.Adelic.Operators
