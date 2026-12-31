-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Ideals.Vanishing

noncomputable section

namespace Maass.Ideals

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {E A : Divisor G P} {ψ : Profile G} {ε : ℝ}

section

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} (v : C.Var) {T : Frame Ω G P}

theorem h0_K_le (m : T ∈ v.frames) (ψ : Profile G) (w) :
    v.h0 (T.K (ψ.about v.pt)) w ≤ T.unit * (max (T.width - ψ.mass) 0 * max (w - ψ.mass) 0) := by
  obtain ⟨U, n, rfl, d⟩ := v.exists_frame w T.countable
  have := Frame.rk_D_inf_le d.symm ψ 0 0
  rw [inf_of_le_left (T.D_le U ψ), ← v.Γ_K n m d, v.rk_Γ n ⟨v.field_K m ψ, On.compl (T.on_K _) d⟩, Divisor.mass_zero, sub_zero, sub_zero] at this
  exact le_of_mul_le_mul_left (by linarith) U.unit_pos

end

section

variable [World Ω] [Sheaves Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T T' : Frame Ω G P}

theorem height_sup_ideal {X Q : Ω.Sub Unit} (d : v.Div E) (b : Bdl X) (n : Neutral Q) (l : X ≤ Q) :
    height (sheaf X ⊔ sheaf Q ⊓ ideal (W.div E)) = E.mass * (rk Q - rk X) := by
  have h := height_sup_add_inf (sheaf X) (sheaf Q ⊓ (ideal (W.div E)).pow Unit)
  rw [← inf_assoc, inf_of_le_left (sheaf_mono n.1 l), height_inf_ideal (W.div_nonneg E) b, height_inf_ideal (W.div_nonneg E) n.1, n.2, height_sheaf b,
    W.divisorDegree_div d, pow_unit] at h
  linarith

omit [Sheaves Ω] in
theorem K_sup_K (T : Frame Ω G P) (d : v.Div E) (l : E.mass + ψ.mass ≤ T.width) : T.K (ψ.about v.pt) ⊔ T.K E = T.K 0 := by
  have j := v.disjoint_about d ψ
  rw [← T.K_inf (by simpa [Divisor.sup_eq_add j, add_comm] using l), j.eq_bot]; rfl

omit [Sheaves Ω] in
theorem rk_jets (T : Frame Ω G P) (l : ψ.mass ≤ T.width) (x : P) : rk (T.K 0) - rk (T.K (ψ.about x)) = T.unit * ψ.mass := by
  rw [T.rk_K_of_le (by simpa using ψ.mass_nonneg.trans l), T.rk_K_of_le (by simpa)]; simp [mul_sub]

variable [IsRich Ω]

theorem thin_vanishes {s : Set (Divisor G P)} (u : Divisor.Uniform s) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ E ∈ s, v.Div E →
    ∃ A ≤ E, E.mass ≤ A.mass + ε ∧ ∀ T ∈ v.frames, sheaf (T.K E) ≤ sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div A) := by
  obtain ⟨V, n, i⟩ := exists_injOn_smul G P
  filter_upwards [Frames.thin_lowers u.1 u.2 p, thin_support n] with α h k E e d
  obtain ⟨A, l, a, h⟩ := h E e
  exact ⟨A, l, a, fun T m => (K_vanishes W m d (d.mono l) (fun u x p q => (le_min_iff.1 (h u x p q)).1)
    fun x _ => (i x).mono ((subset_tsupport α).trans k)).le (bdl_kernel_of_div W m v.div_zero) (T.K_le _) (T.K_le _)⟩

include W in
theorem slopes_jets (M : ℝ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width ≤ M →
    GaussianFoundations.h0 (T.K (α.about v.pt)) (T.K 0) (-T.width) + GaussianFoundations.h1 (T.K (α.about v.pt)) (T.K 0) (-T.width) ≤ ε * T.unit * α.mass := by
  have q : 0 < ε / 5 := by positivity
  obtain ⟨E, d, one, -⟩ := v.exists_div 0 zero_le_one
  filter_upwards [thin_vanishes W ((Divisor.Uniform.of_finite (Set.finite_singleton E)).smul M) q, Frames.thin_err C q,
    tendsto_mass_thin.eventually_le_const q] with α h err μ T m w
  have n := W.neutral_iff.2 (v.const_K_zero m)
  have s : IsSubbundlePair (T.K (α.about v.pt)) (T.K 0) := ⟨W.bdl_iff.2 (v.subbundle_kernel m α), n.1, T.K_le _⟩
  have u := T.unit_pos
  have r : rk (T.K 0) - rk (T.K (α.about v.pt)) ≤ T.unit * α.mass := by simpa [excess_of_ge₂ s.le] using T.excess_kernel_le 0 (α.about v.pt)
  have a : h1 (T.K (α.about v.pt)) (T.K 0) (-T.width) ≤ 2 * (ε / 5) * (T.unit * α.mass) := h1_le s fun X b l l' => by
    have z := sub_nonneg.2 (rk_mono l')
    suffices (T.width - 2 * (ε / 5)) * (rk (T.K 0) - rk X) ≤ ht X by linear_combination this + n.2 + 2 * (ε / 5) * (r + rk_mono l)
    obtain t | t := le_total T.width α.mass
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) z).trans (ht_nonneg b)
    have e : ((T.width - α.mass) • E).mass = T.width - α.mass := by simp [one, t]
    replace d := d.smul (T.width - α.mass)
    obtain ⟨A, le, a, h⟩ := h _ (Set.mem_image2_of_mem ((sub_le_self _ α.mass_nonneg).trans w) rfl) d
    have c := W.neutral_iff.2 (v.const_K m d)
    have k := (height_anti (sup_le le_sup_left ((h T m).trans (sup_le_sup_right (sheaf_mono b l) _)))
      (by simpa [b, n.1, c.1] using (K_sup_K T d (by linarith)).ge.trans (sup_le_sup_right l _))).trans (height_sup_le ..)
    rw [height_sup_ideal W (d.mono le) b n l', height_sheaf b, height_neutral c, add_zero] at k
    exact (mul_le_mul_of_nonneg_right (by linarith) z).trans k
  suffices ht (T.K (α.about v.pt)) ≤ T.width * (rk (T.K 0) - rk (T.K (α.about v.pt))) + ε / 5 * (T.unit * α.mass) by
    linarith [h0_sub_h1 (T.K (α.about v.pt)) (T.K 0) (-T.width), n.2]
  obtain t | t := le_total T.width α.mass
  · have := α.mass_nonneg
    rw [(T.K_eq_bot (E := α.about v.pt)).2 (by simpa), ht_bot, rk_bot, sub_zero]
    obtain t | t := le_total T.width 0
    · rw [T.K_eq_bot.2 (by simpa), rk_bot, mul_zero]; positivity
    · have := rk_nonneg (T.K 0); positivity
  · rw [rk_jets T t, W.ht_eq]; unfold Frames.err at err
    linear_combination v.ht_K_le m (α.mass_nonneg.trans t) α + T.unit * (err + sq_nonneg α.mass)

include W in
theorem excess_box_le_mass_mul_width (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (p : 0 ≤ T.width) (l : A.mass ≤ T'.width)
    (e : v.Div E) (a : v.Div A) (h : Margin ψ A E) (i : ∀ x, 0 < A x → (support ψ).InjOn (· • x)) :
    exc (T.box T' E A) (T.D T' ψ) ≤ T.unit * T'.unit * (ψ.mass * (T.width + T'.width - A.mass) + C.bound * ∫ g, ψ g ^ 2) := by
  have o (E) : On T'.sitesᶜ (T.K E) := On.compl (T.on_K E) d.symm
  have le := (T.D_le T' ψ).trans inf_le_left
  have x := (length_sub_excess_mem_Icc W m' a (bdl_kernel_of_div W m e) (o _) (W.bdl_iff.2 (v.subbundle_kernel m ψ)) (o _) 1).1
  simp only [Lin.Sub.map_one, v.Γ_const m' (v.const_K m e) (o _), v.Γ_K m' m d.symm, pow_unit] at x
  rw [len_of_le (K_vanishes W m e a h i), zero_sub, neg_le_neg_iff, div_le_iff₀ T'.unit_pos] at x
  replace x := (excess_inf_right_le _ _ (T.K 0)).trans x
  rw [inf_of_le_left (inf_le_left.trans (T.K_le E)), sup_inf_assoc_of_le _ le, sup_comm, inf_comm (T'.K A), Curve.Var.h1, T.rk_K, ψ.mass_about] at x
  have y := v.rk_Γ (v.sub_mem m' a) (dom W (o (ψ.about v.pt)))
  have z := v.rk_Γ (v.sub_mem m' a) (dom W (o 0))
  rw [v.Γ_sub m' (dom W (o _)) a, v.Γ_K m' m d.symm] at y
  rw [v.Γ_const (v.sub_mem m' a) (v.const_K_zero m) (o 0), v.h0_const (v.const_K_zero m), T.rk_K_of_le (by simpa)] at z
  replace l := sub_nonneg.2 l
  simp only [pow_unit, Frame.sub_K, Frame.sub_unit, Frame.sub_width, add_zero, max_eq_left l, Divisor.mass_zero] at y z
  rw [Frame.box, excess_sup_eq_add₂, excess_eq_rank_sub_rank_inf₂ _ (T.D T' ψ), inf_right_comm, inf_of_le_right le, y, z]
  have := T.unit_pos; have := T'.unit_pos
  linear_combination x + T'.unit * v.ht_K_le m p ψ + T.unit * T'.unit * (T'.width - A.mass) * le_max_left (T.width - ψ.mass) 0

end

end Maass.Ideals
