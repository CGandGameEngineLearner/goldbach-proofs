import Conjectures.EdgePublic.FerroSpinGapUniformSectors.Hopf

open scoped BigOperators Real ComplexConjugate Matrix

namespace FerroSpinGap

private lemma p3_int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hboth : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨intervalIntegrable_const, by simp⟩
    | @insert i t hi ih =>
      intro ht
      obtain ⟨hint, heq⟩ := ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
      have h1 := ht i (Finset.mem_insert_self i t)
      constructor
      · exact (h1.add hint).congr fun x _ => (Finset.sum_insert hi).symm
      · rw [intervalIntegral.integral_congr fun x _ => Finset.sum_insert hi,
          intervalIntegral.integral_add h1 hint, heq, Finset.sum_insert hi]
  exact (hboth s hf).2

private lemma p3_cont_int_last (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a b : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ γ in a..b, F p.1 p.2 γ) := by
  have hc : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (γ : ℝ) => F p.1 p.2 γ)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b

private lemma p3_cont_int_mid (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (a b c d : ℝ) :
    Continuous (fun α : ℝ => ∫ β in a..b, ∫ γ in c..d, F α β γ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun α β => ∫ γ in c..d, F α β γ) (p3_cont_int_last F hF c d) a b

private lemma p3_cont_int_last_fixed (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) (α a b : ℝ) :
    Continuous (fun β : ℝ => ∫ γ in a..b, F α β γ) :=
  (p3_cont_int_last F hF a b).comp (continuous_const.prodMk continuous_id)

private lemma p3_re_intervalIntegral {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hg).symm

private lemma p3_cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p3_cont_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p3_cont_su2_entry (i j : Fin 2) :
    Continuous (fun q : ℝ × ℝ × ℝ => su2 q.1 q.2.1 q.2.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp only [su2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma p3_cont_actAll_su2 {l : ℕ} (ψ : State l) (A : Finset (X l)) :
    Continuous (fun q : ℝ × ℝ × ℝ => actAll (su2 q.1 q.2.1 q.2.2) ψ A) := by
  unfold actAll
  refine p3_cont_sum _ _ fun B _ => Continuous.mul ?_ continuous_const
  exact p3_cont_prod _ _ fun x _ => p3_cont_su2_entry (ind A x) (ind B x)

private lemma p3_hopf_mul (c : ℂ) (F : ℝ → ℝ → ℝ → ℂ) :
    c * hopfInt F = hopfInt (fun α β γ => c * F α β γ) := by
  unfold hopfInt
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro α _; dsimp only
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro β _; dsimp only
  rw [← intervalIntegral.integral_const_mul]

private lemma p3_hopf_sum_pull {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℂ)
    (hc : ∀ i ∈ s, Continuous (fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2)) :
    ∑ i ∈ s, hopfInt (F i) = hopfInt (fun α β γ => ∑ i ∈ s, F i α β γ) := by
  have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hα_int : ∀ i ∈ s, IntervalIntegrable
      (fun α : ℝ => (Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F i α β γ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    fun i hi => (hsin_c.mul (p3_cont_int_mid (F i) (hc i hi) 0 (2 * Real.pi) 0 (2 * Real.pi))).intervalIntegrable _ _
  unfold hopfInt; rw [← Finset.mul_sum]; congr 1
  rw [← p3_int_finset_sum s _ 0 (Real.pi / 2) hα_int]
  apply intervalIntegral.integral_congr; intro α _; dsimp only; rw [← Finset.mul_sum]; congr 1
  rw [← p3_int_finset_sum _ _ _ _ fun i hi =>
    (p3_cont_int_last_fixed (F i) (hc i hi) α 0 (2 * Real.pi)).intervalIntegrable _ _]
  apply intervalIntegral.integral_congr; intro β _; dsimp only
  have hγ_int : ∀ i ∈ s, IntervalIntegrable (fun γ : ℝ => F i α β γ) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun i hi => (Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2) (f := fun γ : ℝ => (α, β, γ))
      (hc i hi) (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  rw [← p3_int_finset_sum s _ 0 (2 * Real.pi) hγ_int]

private lemma p3_hhalf (F : ℝ → ℝ → ℝ → ℂ)
    (hcF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2))
    (hpb : ∀ α β γ, F α (β + 2 * Real.pi) γ = F α β γ)
    (hpg : ∀ α β γ, F α β (γ + 2 * Real.pi) = F α β γ)
    (hppi : ∀ α β γ, F α (β + Real.pi) (γ + Real.pi) = F α β γ) :
    (hopfInt F).re = (2 / (4 * Real.pi ^ 2)) *
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2),
          ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re := by
  have hper_b : ∀ α, Function.Periodic (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) (2 * Real.pi) := by
    intro α β; apply intervalIntegral.integral_congr; intro γ _; dsimp only; rw [hpb]
  have hper_pi : ∀ α β, (∫ γ in (0 : ℝ)..(2 * Real.pi), (F α (β + Real.pi) γ).re) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re := by
    intro α β
    have h1 : ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α (β + Real.pi) (γ + Real.pi)).re =
        ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α (β + Real.pi) γ).re := by
      rw [intervalIntegral.integral_comp_add_right (fun γ => (F α (β + Real.pi) γ).re) Real.pi]
      have hp : Function.Periodic (fun γ => (F α (β + Real.pi) γ).re) (2 * Real.pi) :=
        fun γ => by dsimp only; rw [hpg]
      simpa only [zero_add, add_comm (2 * Real.pi) Real.pi] using hp.intervalIntegral_add_eq Real.pi 0
    rw [← h1]; apply intervalIntegral.integral_congr; intro γ _; dsimp only; rw [hppi]
  unfold hopfInt
  have hcast_inv : ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) = (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast_inv, Complex.re_ofReal_mul]
  have hsin_c : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hα_i : IntervalIntegrable
      (fun α : ℝ => (Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (hsin_c.mul (p3_cont_int_mid F hcF 0 (2 * Real.pi) 0 (2 * Real.pi))).intervalIntegrable _ _
  rw [p3_re_intervalIntegral hα_i]
  rw [show (2 / (4 * Real.pi ^ 2)) = (4 * Real.pi ^ 2)⁻¹ * 2 by ring, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro α _; dsimp only
  rw [Complex.re_ofReal_mul,
    p3_re_intervalIntegral ((p3_cont_int_last_fixed F hcF α 0 (2 * Real.pi)).intervalIntegrable _ _),
    show (∫ β in (0 : ℝ)..(2 * Real.pi), (∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ).re) =
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re by
    apply intervalIntegral.integral_congr; intro β _; dsimp only
    exact p3_re_intervalIntegral ((Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)
      (f := fun γ : ℝ => (α, β, γ)) hcF (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
  have hsplit_b : ∫ β in (0 : ℝ)..(2 * Real.pi), (∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) =
      ∫ β in (-(Real.pi / 2))..(3 * Real.pi / 2), (∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) := by
    have := (hper_b α).intervalIntegral_add_eq (-(Real.pi / 2)) 0
    simpa [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] using this.symm
  have hc_re_β : Continuous (fun β : ℝ => ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) := by
    have hc' : Continuous (fun β : ℝ => (∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ).re) :=
      Complex.continuous_re.comp (p3_cont_int_last_fixed F hcF α 0 (2 * Real.pi))
    refine hc'.congr fun β => p3_re_intervalIntegral
      ((Continuous.comp (g := fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (f := fun γ : ℝ => (α, β, γ))
        hcF (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  rw [hsplit_b, ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hc_re_β.intervalIntegrable _ _) (hc_re_β.intervalIntegrable _ _)]
  have hsecond : ∫ β in (Real.pi / 2)..(3 * Real.pi / 2), (∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) =
      ∫ β in (-(Real.pi / 2))..(Real.pi / 2), (∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) Real.pi (a := -(Real.pi / 2)) (b := Real.pi / 2)
    rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
        show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr; intro β _; dsimp only; exact hper_pi α β
  rw [hsecond]; ring

private lemma p3_zmod_add_one_ne (l : ℕ) (k : ZMod (l + 3)) : k + 1 ≠ k := by
  intro h
  have h1 : (1 : ZMod (l + 3)) = 0 := by simpa using congr_arg (· - k) h
  have hv := congr_arg ZMod.val h1
  have hval1 : (1 : ZMod (l + 3)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3)]
  rw [hval1, ZMod.val_zero] at hv; exact Nat.one_ne_zero hv

private lemma p3_card_fiber (l : ℕ) (j : ZMod (l + 3)) :
    (Finset.univ.filter (fun z : X l => z 0 = j)).card = (l + 3) ^ 2 := by
  let e' : {z : X l // z 0 = j} ≃ ZMod (l + 3) × ZMod (l + 3) :=
    { toFun := fun z => (z.1 1, z.1 2)
      invFun := fun ⟨a, b⟩ => ⟨![j, a, b], rfl⟩
      left_inv := fun ⟨z, hz⟩ => by apply Subtype.ext; ext i; fin_cases i <;> first | exact hz.symm | rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard : (Finset.univ.filter (fun z : X l => z 0 = j)).card = Fintype.card {z : X l // z 0 = j} :=
    Fintype.card_of_subtype (Finset.univ.filter (fun z : X l => z 0 = j)) (fun z => by simp) |>.symm
  rw [hcard, Fintype.card_congr e', Fintype.card_prod, ZMod.card]
  simp [sq]

private lemma p3_slice_prod {l : ℕ} (f : ZMod (l + 3) → ℂ) (e : E l) (he0 : e.2 = 0) :
    ∏ z ∈ (Finset.univ.erase e.1).erase (tip e), f (z 0) =
      (f (e.1 0)) ^ ((l + 3) ^ 2 - 1) * (f (e.1 0 + 1)) ^ ((l + 3) ^ 2 - 1) *
      ∏ j ∈ (Finset.univ.erase (e.1 0)).erase (e.1 0 + 1), (f j) ^ ((l + 3) ^ 2) := by
  set k := e.1 0
  set M : ℕ := (l + 3) ^ 2
  have ht0 : (tip e) 0 = k + 1 := by simp [tip, he0, k]
  have hne_k : k + 1 ≠ k := p3_zmod_add_one_ne l k
  have hfib : (Finset.univ.erase e.1).erase (tip e) =
      (Finset.univ.filter (fun z : X l => z 0 = k)).erase e.1 ∪
      (Finset.univ.filter (fun z : X l => z 0 = k + 1)).erase (tip e) ∪
      Finset.univ.filter (fun z : X l => z 0 ≠ k ∧ z 0 ≠ k + 1) := by
    ext z; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, and_true]
    by_cases h1 : z 0 = k
    · have hzt : z ≠ tip e := fun h => hne_k (ht0 ▸ (h ▸ h1))
      simp [h1, hzt, hne_k.symm]
    · by_cases h2 : z 0 = k + 1
      · have hze : z ≠ e.1 := fun h => h1 (by rw [h])
        simp [h2, hze, hne_k]
      · have hze : z ≠ e.1 := fun h => h1 (by rw [h])
        have hzt : z ≠ tip e := fun h => h2 (by rw [h, ht0])
        simp [h1, h2, hze, hzt]
  have hcard_fib : ∀ j : ZMod (l + 3), (Finset.univ.filter (fun z : X l => z 0 = j)).card = M :=
    fun j => p3_card_fiber l j
  have hdisj1 : Disjoint
      ((Finset.univ.filter (fun z : X l => z 0 = k)).erase e.1)
      ((Finset.univ.filter (fun z : X l => z 0 = k + 1)).erase (tip e)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hne_k ((Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_erase.mp hz1).2).2)
  have hdisj2 : Disjoint
      (((Finset.univ.filter (fun z : X l => z 0 = k)).erase e.1) ∪
       ((Finset.univ.filter (fun z : X l => z 0 = k + 1)).erase (tip e)))
      (Finset.univ.filter (fun z : X l => z 0 ≠ k ∧ z 0 ≠ k + 1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hz2).2
    rcases Finset.mem_union.mp hz1 with ha | hb
    · exact h1 (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
    · exact h2 (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
  rw [hfib, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  congr 1
  · congr 1
    · rw [Finset.prod_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2]),
        Finset.prod_const, Finset.card_erase_of_mem (by simp [k]), hcard_fib]
    · rw [Finset.prod_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2]),
        Finset.prod_const, Finset.card_erase_of_mem (by simp [ht0]), hcard_fib]
  · rw [← Finset.prod_fiberwise_of_maps_to (g := fun z : X l => z 0)
      (t := (Finset.univ.erase k).erase (k + 1))
      (fun z hz => by
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)]
    apply Finset.prod_congr rfl; intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjk1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
    have hfeq : (Finset.univ.filter (fun z : X l => z 0 ≠ k ∧ z 0 ≠ k + 1)).filter (fun z => z 0 = j) =
        Finset.univ.filter (fun z : X l => z 0 = j) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hjk, h ▸ hjk1⟩, h⟩⟩
    rw [hfeq, Finset.prod_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
      Finset.prod_const, hcard_fib]

private lemma p3_cinner_HState_eq {l : ℕ} (φ ψ : State l) :
    cinner φ (HState l ψ) =
      ∑ e : E l, (1 / 2 : ℂ) * (cinner φ ψ - cinner φ (swapState e.1 (tip e) ψ)) := by
  unfold cinner HState
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro A _; ring

/-! ### `E₀_upper_large` and final theorem -/

lemma exp_neg_le_div_pow_24 (u : ℝ) (hu : 0 < u) :
    Real.exp (-u) ≤ (Nat.factorial 24 : ℝ) / u ^ 24 := by
  have h1 : u ^ 24 / (Nat.factorial 24 : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu.le 24
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
  have hf : (0 : ℝ) < (Nat.factorial 24 : ℝ) := by positivity
  rw [div_le_iff₀ hf] at h1
  linarith


noncomputable def lgM (l : ℕ) : ℕ := (l + 3) ^ 2
noncomputable def lgS2 (l p : ℕ) : ℕ := V l - 2 * p
noncomputable def lgcθ (l p : ℕ) : ℝ := 1 - 2 * (p : ℝ) / V l
noncomputable def lgsθ (l p : ℕ) : ℝ := Real.sqrt (4 * (p : ℝ) / V l * (1 - (p : ℝ) / V l))
noncomputable def lgch (l p : ℕ) : ℝ := Real.sqrt ((1 + lgcθ l p) / 2)
noncomputable def lgsh (l p : ℕ) : ℝ := Real.sqrt ((1 - lgcθ l p) / 2)
noncomputable def lguSite (l p : ℕ) : X l → Fin 2 → ℂ := fun x i =>
  if i = 0 then (lgch l p : ℂ) else (lgsh l p : ℂ) * zPhase l x
noncomputable def lgΩ (l p : ℕ) : State l := prodState (lguSite l p)
noncomputable def lgvS (l p : ℕ) : State l := projS l p (lgΩ l p)
noncomputable def lgfSlice (l p : ℕ) : ℝ → ℝ → ℝ → ZMod (l + 3) → ℂ := fun α β γ k =>
  (Real.cos α * Real.cos β : ℂ) +
    Complex.I * ((lgcθ l p * Real.cos α * Real.sin β +
      lgsθ l p * Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l) : ℝ) : ℂ)
noncomputable def lggSlice (l p : ℕ) : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
  (star (su2 α β γ 0 0)) ^ lgS2 l p * ∏ k : ZMod (l + 3), (lgfSlice l p α β γ k) ^ lgM l
noncomputable def lghSlice (l p : ℕ) : ℝ → ℝ → ℝ → ZMod (l + 3) → ℂ := fun α β γ k =>
  (star (su2 α β γ 0 0)) ^ lgS2 l p *
    ((lgfSlice l p α β γ k) ^ (lgM l - 1) * (lgfSlice l p α β γ (k + 1)) ^ (lgM l - 1) *
      ∏ j ∈ (Finset.univ.erase k).erase (k + 1), (lgfSlice l p α β γ j) ^ lgM l)
noncomputable def lgQ (l p : ℕ) : ℝ → ℝ → ℝ := fun α β =>
  lgsθ l p ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2
noncomputable def lgδ (l : ℕ) : ℝ := Real.sqrt (R l) / (V l : ℝ)
noncomputable def lgtailB (l : ℕ) : ℝ := Real.exp (-Real.sqrt (R l) / 8)
noncomputable def lgμ : ℝ := 2 / (4 * Real.pi ^ 2)
noncomputable def lgvol3 : MeasureTheory.Measure (ℝ × ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))).prod
    ((MeasureTheory.volume.restrict (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))).prod
     (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
def lgBset (l p : ℕ) : Set (ℝ × ℝ × ℝ) := {q | lgQ l p q.1 q.2.1 ≤ lgδ l}
noncomputable def lgIgB (l p : ℕ) : ℝ :=
  ∫ q in lgBset l p, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3

lemma lg_cont_fSlice (l p : ℕ) (k : ZMod (l + 3)) :
    Continuous (fun q : ℝ × ℝ × ℝ => lgfSlice l p q.1 q.2.1 q.2.2 k) := by
  unfold lgfSlice; fun_prop

lemma lg_cont_gSlice (l p : ℕ) :
    Continuous (fun q : ℝ × ℝ × ℝ => lggSlice l p q.1 q.2.1 q.2.2) :=
  ((p3_cont_su2_entry 0 0).star.pow _).mul (p3_cont_prod _ _ fun k _ => (lg_cont_fSlice l p k).pow _)

lemma lg_cont_hSlice (l p : ℕ) (k : ZMod (l + 3)) :
    Continuous (fun q : ℝ × ℝ × ℝ => lghSlice l p q.1 q.2.1 q.2.2 k) :=
  ((p3_cont_su2_entry 0 0).star.pow _).mul
    ((((lg_cont_fSlice l p k).pow _).mul ((lg_cont_fSlice l p (k + 1)).pow _)).mul
      (p3_cont_prod _ _ fun j _ => (lg_cont_fSlice l p j).pow _))

lemma lg_params {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l) :
    4 ≤ lgM l ∧ V l = (l + 3) * lgM l ∧
    0 ≤ lgcθ l p ∧ (1 / 2 : ℝ) ≤ 1 - (p : ℝ) / V l ∧
    lgsθ l p ^ 2 = 4 * (p : ℝ) / V l * (1 - (p : ℝ) / V l) ∧
    2 * (p : ℝ) / V l ≤ lgsθ l p ^ 2 ∧ lgsθ l p ^ 2 ≤ 1 ∧ 0 < lgsθ l p ∧
    lgcθ l p ^ 2 + lgsθ l p ^ 2 = 1 ∧ lgcθ l p ≤ 1 ∧
    lgch l p ^ 2 = (1 + lgcθ l p) / 2 ∧ lgsh l p ^ 2 = (1 - lgcθ l p) / 2 ∧
    lgch l p ^ 2 + lgsh l p ^ 2 = 1 ∧ lgch l p ^ 2 - lgsh l p ^ 2 = lgcθ l p ∧
    2 * lgch l p * lgsh l p = lgsθ l p ∧ (lgS2 l p : ℝ) = (V l : ℝ) * lgcθ l p := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hM_ge : 4 ≤ lgM l := by unfold lgM; nlinarith
  have hVM : V l = (l + 3) * lgM l := by unfold V lgM; ring
  have hcθ_nn : 0 ≤ lgcθ l p := by
    unfold lgcθ
    have : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp2
    have : 2 * (p : ℝ) / V l ≤ 1 := (div_le_one hVpos).mpr this
    linarith
  have h1mp_ge : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) / V l := by
    have : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp2
    have : (p : ℝ) / V l ≤ 1 / 2 := by rw [div_le_iff₀ hVpos]; linarith
    linarith
  have hsθ_sq : lgsθ l p ^ 2 = 4 * (p : ℝ) / V l * (1 - (p : ℝ) / V l) := Real.sq_sqrt (by positivity)
  have hsθ_sq_ge : 2 * (p : ℝ) / V l ≤ lgsθ l p ^ 2 := by
    rw [hsθ_sq]
    have hnn : 0 ≤ (p : ℝ) / V l := div_nonneg (Nat.cast_nonneg p) hVpos.le
    calc 2 * (p : ℝ) / V l = 4 * ((p : ℝ) / V l) * (1 / 2) := by ring
      _ ≤ 4 * ((p : ℝ) / V l) * (1 - (p : ℝ) / V l) := mul_le_mul_of_nonneg_left h1mp_ge (by linarith)
      _ = 4 * (p : ℝ) / V l * (1 - (p : ℝ) / V l) := by ring
  have hsθ_sq_le_one : lgsθ l p ^ 2 ≤ 1 := by
    rw [hsθ_sq]
    have hdiff : 1 - 4 * (p : ℝ) / V l * (1 - (p : ℝ) / V l) = (2 * ((p : ℝ) / V l) - 1) ^ 2 := by ring
    linarith [sq_nonneg (2 * ((p : ℝ) / V l) - 1)]
  have hsθ_pos : 0 < lgsθ l p := Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
  have hcsθ : lgcθ l p ^ 2 + lgsθ l p ^ 2 = 1 := by rw [hsθ_sq]; unfold lgcθ; ring
  have hcθ_le_one : lgcθ l p ≤ 1 := by
    unfold lgcθ; have : 0 ≤ 2 * (p : ℝ) / V l := by positivity
    linarith
  have hch_sq : lgch l p ^ 2 = (1 + lgcθ l p) / 2 := Real.sq_sqrt (by linarith)
  have hsh_sq : lgsh l p ^ 2 = (1 - lgcθ l p) / 2 := Real.sq_sqrt (by linarith)
  have hchsh_sum : lgch l p ^ 2 + lgsh l p ^ 2 = 1 := by linarith
  have hchsh_diff : lgch l p ^ 2 - lgsh l p ^ 2 = lgcθ l p := by linarith
  have h2chsh : 2 * lgch l p * lgsh l p = lgsθ l p := by
    have hnn : 0 ≤ 2 * lgch l p * lgsh l p := by unfold lgch lgsh; positivity
    have hsq : (2 * lgch l p * lgsh l p) ^ 2 = lgsθ l p ^ 2 := by
      calc (2 * lgch l p * lgsh l p) ^ 2 = 4 * lgch l p ^ 2 * lgsh l p ^ 2 := by ring
        _ = 4 * ((1 + lgcθ l p) / 2) * ((1 - lgcθ l p) / 2) := by rw [hch_sq, hsh_sq]
        _ = 1 - lgcθ l p ^ 2 := by ring
        _ = lgsθ l p ^ 2 := by linarith
    exact (sq_eq_sq₀ hnn hsθ_pos.le).mp hsq
  have hS2_eq : (lgS2 l p : ℝ) = (V l : ℝ) * lgcθ l p := by
    unfold lgS2 lgcθ; rw [Nat.cast_sub hp2]; push_cast; field_simp
  exact ⟨hM_ge, hVM, hcθ_nn, h1mp_ge, hsθ_sq, hsθ_sq_ge, hsθ_sq_le_one, hsθ_pos, hcsθ,
    hcθ_le_one, hch_sq, hsh_sq, hchsh_sum, hchsh_diff, h2chsh, hS2_eq⟩

lemma lg_hf_eq_inner {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) (x : X l) :
    star (lguSite l p x 0) * ((su2 α β γ).mulVec (lguSite l p x)) 0 +
    star (lguSite l p x 1) * ((su2 α β γ).mulVec (lguSite l p x)) 1 = lgfSlice l p α β γ (x 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hchsh_sum, hchsh_diff, h2chsh, _⟩ := lg_params hl hp1 hp2
  have hzn : star (zPhase l x) * zPhase l x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_zPhase]; simp
  simp only [lguSite, ↓reduceIte, one_ne_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    su2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have heβ : Complex.exp (Complex.I * β) = Complex.cos β + Complex.sin β * Complex.I := by
    rw [show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  have heβ' : Complex.exp (-Complex.I * β) = Complex.cos β - Complex.sin β * Complex.I := by
    rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]; ring
  have hsin_diff : Complex.exp (Complex.I * γ) * star (zPhase l x) -
      Complex.exp (-Complex.I * γ) * zPhase l x =
      2 * Complex.I * (Real.sin (γ - 2 * Real.pi * ((x 0).val : ℝ) / R l) : ℂ) := by
    unfold zPhase
    rw [show (2 * Real.pi * Complex.I * ((x 0).val : ℝ) / R l : ℂ) =
        Complex.I * ((2 * Real.pi * ((x 0).val : ℝ) / R l : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add, ← Complex.exp_add]
    set φ : ℝ := γ - 2 * Real.pi * ((x 0).val : ℝ) / R l
    rw [show Complex.I * ↑γ + -Complex.I * ↑(2 * Real.pi * ((x 0).val : ℝ) / R l) = (φ : ℂ) * Complex.I by
        dsimp [φ]; push_cast; ring,
      show -Complex.I * ↑γ + Complex.I * ↑(2 * Real.pi * ((x 0).val : ℝ) / R l) = ((-φ : ℝ) : ℂ) * Complex.I by
        dsimp [φ]; push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  calc (lgch l p : ℂ) * ((Real.cos α : ℂ) * Complex.exp (Complex.I * β) * (lgch l p : ℂ) +
          -(Real.sin α : ℂ) * Complex.exp (-Complex.I * γ) * ((lgsh l p : ℂ) * zPhase l x)) +
        (lgsh l p : ℂ) * star (zPhase l x) * ((Real.sin α : ℂ) * Complex.exp (Complex.I * γ) * (lgch l p : ℂ) +
          (Real.cos α : ℂ) * Complex.exp (-Complex.I * β) * ((lgsh l p : ℂ) * zPhase l x))
      = (Real.cos α : ℂ) * ((lgch l p : ℂ) ^ 2 * Complex.exp (Complex.I * β) +
          (lgsh l p : ℂ) ^ 2 * Complex.exp (-Complex.I * β)) +
        (Real.sin α : ℂ) * ((lgch l p : ℂ) * (lgsh l p : ℂ)) *
          (Complex.exp (Complex.I * γ) * star (zPhase l x) - Complex.exp (-Complex.I * γ) * zPhase l x) := by
        linear_combination (lgsh l p : ℂ) ^ 2 * (Real.cos α : ℂ) * Complex.exp (-Complex.I * β) * hzn
    _ = lgfSlice l p α β γ (x 0) := by
        rw [heβ, heβ', hsin_diff]
        simp only [lgfSlice]
        have h1 : (lgch l p : ℂ) ^ 2 + (lgsh l p : ℂ) ^ 2 = 1 := by exact_mod_cast hchsh_sum
        have h2 : (lgch l p : ℂ) ^ 2 - (lgsh l p : ℂ) ^ 2 = (lgcθ l p : ℂ) := by exact_mod_cast hchsh_diff
        have h3 : 2 * (lgch l p : ℂ) * (lgsh l p : ℂ) = (lgsθ l p : ℂ) := by exact_mod_cast h2chsh
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
        linear_combination
          Complex.cos (α : ℂ) * Complex.cos (β : ℂ) * h1 +
          Complex.cos (α : ℂ) * Complex.sin (β : ℂ) * Complex.I * h2 +
          Complex.sin (α : ℂ) * Complex.I *
            Complex.sin ((γ : ℂ) - 2 * (Real.pi : ℂ) * ((x 0).val : ℂ) / (R l : ℂ)) * h3
lemma lg_hprod_eq {l p : ℕ} (α β γ : ℝ) :
    ∏ x : X l, lgfSlice l p α β γ (x 0) = ∏ k : ZMod (l + 3), (lgfSlice l p α β γ k) ^ lgM l := by
  let e : X l ≃ ZMod (l + 3) × (ZMod (l + 3) × ZMod (l + 3)) :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun ⟨a, b, c⟩ => ![a, b, c]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  rw [Fintype.prod_equiv e (fun x => lgfSlice l p α β γ (x 0)) (fun t => lgfSlice l p α β γ t.1) (fun _ => rfl), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro k _; dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
  simp [lgM, sq]

private lemma p3_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

lemma lg_norm_vS {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l) :
    (cinner (lgvS l p) (lgvS l p)).re = ((lgS2 l p + 1 : ℕ) : ℝ) * (hopfInt (lggSlice l p)).re := by
  have hf_eq_inner := @lg_hf_eq_inner l p hl hp1 hp2
  have hprod_eq := @lg_hprod_eq l p
  have hself : projS l p (lgvS l p) = lgvS l p := projS_self_on_K hp2 (lgvS l p)
    (fun B hB => projS_supp hp2 (lgΩ l p) B hB)
    (fun q hq C hC => by subst hq; exact projS_ker hp2 (lgΩ l (q + 1)) C hC)
  have hci : cinner (lgvS l p) (lgvS l p) = cinner (lgΩ l p) (lgvS l p) := by
    calc cinner (lgvS l p) (lgvS l p) = cinner (projS l p (lgΩ l p)) (lgvS l p) := rfl
      _ = cinner (lgΩ l p) (projS l p (lgvS l p)) := projS_isHermitian l p (lgΩ l p) (lgvS l p)
      _ = cinner (lgΩ l p) (lgvS l p) := by rw [hself]
  rw [hci]
  have hexp : cinner (lgΩ l p) (lgvS l p) = ((lgS2 l p + 1 : ℕ) : ℂ) * hopfInt (lggSlice l p) := by
    have hfactor : ∑ A : Finset (X l), star (lgΩ l p A) * lgvS l p A =
        ((lgS2 l p + 1 : ℕ) : ℂ) * ∑ A : Finset (X l), star (lgΩ l p A) *
          hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p * actAll (su2 α β γ) (lgΩ l p) A) := by
      simp only [lgvS, projS, lgS2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _; ring
    change ∑ A : Finset (X l), star (lgΩ l p A) * lgvS l p A = _
    rw [hfactor]
    apply congrArg (((lgS2 l p + 1 : ℕ) : ℂ) * ·)
    have hlin : ∑ A : Finset (X l), star (lgΩ l p A) *
        hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p * actAll (su2 α β γ) (lgΩ l p) A) =
        hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p * cinner (lgΩ l p) (actAll (su2 α β γ) (lgΩ l p))) := by
      simp_rw [p3_hopf_mul]
      rw [p3_hopf_sum_pull Finset.univ _ (fun A _ =>
        continuous_const.mul (((p3_cont_su2_entry 0 0).star.pow (lgS2 l p)).mul (p3_cont_actAll_su2 (lgΩ l p) A)))]
      apply congrArg hopfInt; funext α β γ
      simp only [cinner, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A _; ring
    rw [hlin]; apply congrArg hopfInt; funext α β γ
    simp only [lggSlice, lgΩ, actAll_prodState, cinner_prodState, hf_eq_inner, hprod_eq]
  rw [hexp]; simp

lemma lg_det2 {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) (e : E l) :
    (1 / 2 : ℂ) * (lgfSlice l p α β γ (e.1 0) * lgfSlice l p α β γ ((tip e) 0) -
      (star (lguSite l p e.1 0) * ((su2 α β γ).mulVec (lguSite l p (tip e))) 0 +
       star (lguSite l p e.1 1) * ((su2 α β γ).mulVec (lguSite l p (tip e))) 1) *
      (star (lguSite l p (tip e) 0) * ((su2 α β γ).mulVec (lguSite l p e.1)) 0 +
       star (lguSite l p (tip e) 1) * ((su2 α β γ).mulVec (lguSite l p e.1)) 1)) =
    if e.2 = 0 then ((gap l * lgsθ l p ^ 2 / 4 : ℝ) : ℂ) else 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h2chsh, _⟩ := lg_params hl hp1 hp2
  have hf_eq_inner := @lg_hf_eq_inner l p hl hp1 hp2
  set u := su2 α β γ
  set vx := lguSite l p e.1; set vy := lguSite l p (tip e)
  have hdet_id :
      (star (vx 0) * (u.mulVec vx) 0 + star (vx 1) * (u.mulVec vx) 1) *
      (star (vy 0) * (u.mulVec vy) 0 + star (vy 1) * (u.mulVec vy) 1) -
      (star (vx 0) * (u.mulVec vy) 0 + star (vx 1) * (u.mulVec vy) 1) *
      (star (vy 0) * (u.mulVec vx) 0 + star (vy 1) * (u.mulVec vx) 1) =
      (u 0 0 * u 1 1 - u 0 1 * u 1 0) *
        ((star (vx 0) * star (vy 1) - star (vx 1) * star (vy 0)) * (vx 0 * vy 1 - vx 1 * vy 0)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [← hf_eq_inner α β γ e.1, ← hf_eq_inner α β γ (tip e), hdet_id, su2_det α β γ, one_mul]
  simp only [vx, vy, lguSite, ↓reduceIte, one_ne_zero, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hfact : ((lgch l p : ℂ) * ((lgsh l p : ℂ) * conj (zPhase l (tip e))) - (lgsh l p : ℂ) * conj (zPhase l e.1) * (lgch l p : ℂ)) *
      ((lgch l p : ℂ) * ((lgsh l p : ℂ) * zPhase l (tip e)) - (lgsh l p : ℂ) * zPhase l e.1 * (lgch l p : ℂ)) =
      ((lgch l p * lgsh l p) ^ 2 : ℝ) * ((‖zPhase l (tip e) - zPhase l e.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub]
    push_cast; ring
  rw [hfact, norm_zPhase_tip_sub]
  split_ifs with h
  · have : (lgch l p * lgsh l p) ^ 2 = lgsθ l p ^ 2 / 4 := by
      rw [show lgch l p * lgsh l p = lgsθ l p / 2 by linarith [h2chsh]]; ring
    rw [this]; push_cast; ring
  · simp

lemma lg_hmid {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) :
    (star (su2 α β γ 0 0)) ^ lgS2 l p * cinner (lgΩ l p) (HState l (actAll (su2 α β γ) (lgΩ l p))) =
      ((gap l * lgsθ l p ^ 2 / 4 * (lgM l : ℝ) : ℝ) : ℂ) * ∑ k : ZMod (l + 3), lghSlice l p α β γ k := by
  have hf_eq_inner := @lg_hf_eq_inner l p hl hp1 hp2
  have hdet2 := @lg_det2 l p hl hp1 hp2
  simp only [lgΩ, actAll_prodState]
  have hH_sum := p3_cinner_HState_eq (prodState (lguSite l p)) (prodState (fun x => (su2 α β γ).mulVec (lguSite l p x)))
  rw [hH_sum]
  have he_term : ∀ e : E l,
      (1 / 2 : ℂ) * (cinner (prodState (lguSite l p)) (prodState (fun x => (su2 α β γ).mulVec (lguSite l p x))) -
        cinner (prodState (lguSite l p)) (swapState e.1 (tip e) (prodState (fun x => (su2 α β γ).mulVec (lguSite l p x))))) =
      if e.2 = 0 then ((gap l * lgsθ l p ^ 2 / 4 : ℝ) : ℂ) *
        ∏ z ∈ (Finset.univ.erase e.1).erase (tip e), lgfSlice l p α β γ (z 0) else 0 := by
    intro e
    rw [cinner_prodState, cinner_swapState_prodState e.1 (tip e) (tip_ne e).symm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e.1),
        ← Finset.mul_prod_erase (Finset.univ.erase e.1) _ (Finset.mem_erase.mpr ⟨tip_ne e, Finset.mem_univ (tip e)⟩)]
    set p_rest := ∏ z ∈ (Finset.univ.erase e.1).erase (tip e),
      (star (lguSite l p z 0) * ((su2 α β γ).mulVec (lguSite l p z)) 0 + star (lguSite l p z 1) * ((su2 α β γ).mulVec (lguSite l p z)) 1)
    have hpre : p_rest = ∏ z ∈ (Finset.univ.erase e.1).erase (tip e), lgfSlice l p α β γ (z 0) :=
      Finset.prod_congr rfl fun z _ => hf_eq_inner α β γ z
    rw [hf_eq_inner α β γ e.1, hf_eq_inner α β γ (tip e)]
    have hfac : ∀ a b : ℂ, (1 / 2 : ℂ) * (lgfSlice l p α β γ (e.1 0) * (lgfSlice l p α β γ ((tip e) 0) * p_rest) - a * b * p_rest) =
        ((1 / 2 : ℂ) * (lgfSlice l p α β γ (e.1 0) * lgfSlice l p α β γ ((tip e) 0) - a * b)) * p_rest :=
      fun _ _ => by ring
    rw [hfac, hpre]; rw [hdet2 α β γ e]
    by_cases he0 : e.2 = 0
    · simp only [he0, ↓reduceIte]
    · simp only [he0, ↓reduceIte, zero_mul]
  simp_rw [he_term]
  have hslice_prod : ∀ e : E l, e.2 = 0 →
      ∏ z ∈ (Finset.univ.erase e.1).erase (tip e), lgfSlice l p α β γ (z 0) =
        (lgfSlice l p α β γ (e.1 0)) ^ (lgM l - 1) * (lgfSlice l p α β γ (e.1 0 + 1)) ^ (lgM l - 1) *
        ∏ j ∈ (Finset.univ.erase (e.1 0)).erase (e.1 0 + 1), (lgfSlice l p α β γ j) ^ lgM l :=
    fun e he0 => p3_slice_prod (lgfSlice l p α β γ) e he0
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show (∑ x : X l, ((gap l * lgsθ l p ^ 2 / 4 : ℝ) : ℂ) *
        ∏ z ∈ (Finset.univ.erase x).erase (tip (x, 0)), lgfSlice l p α β γ (z 0)) =
      ∑ x : X l, ((gap l * lgsθ l p ^ 2 / 4 : ℝ) : ℂ) *
        ((lgfSlice l p α β γ (x 0)) ^ (lgM l - 1) * (lgfSlice l p α β γ (x 0 + 1)) ^ (lgM l - 1) *
         ∏ j ∈ (Finset.univ.erase (x 0)).erase (x 0 + 1), (lgfSlice l p α β γ j) ^ lgM l) by
    apply Finset.sum_congr rfl; intro x _; congr 1; exact hslice_prod (x, 0) rfl]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : X l => x 0) (fun _ _ => Finset.mem_univ _)]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardk : (Finset.univ.filter (fun x : X l => x 0 = k)).card = lgM l := p3_card_fiber l k
  rw [hcardk]; unfold lghSlice; push_cast; ring

lemma lg_E_vS {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l) :
    (cinner (lgvS l p) (HState l (lgvS l p))).re =
      gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) * (1 / R l) *
        ∑ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re := by
  obtain ⟨_, hVM, _, _, hsθ_sq, _, _, _, _, _, _, _, _, _, _, _⟩ := lg_params hl hp1 hp2
  have hmid := @lg_hmid l p hl hp1 hp2
  have hself : projS l p (lgvS l p) = lgvS l p := projS_self_on_K hp2 (lgvS l p)
    (fun B hB => projS_supp hp2 (lgΩ l p) B hB)
    (fun q hq C hC => by subst hq; exact projS_ker hp2 (lgΩ l (q + 1)) C hC)
  have hci : cinner (lgvS l p) (HState l (lgvS l p)) = cinner (lgΩ l p) (HState l (lgvS l p)) := by
    calc cinner (lgvS l p) (HState l (lgvS l p)) = cinner (projS l p (lgΩ l p)) (HState l (lgvS l p)) := rfl
      _ = cinner (lgΩ l p) (projS l p (HState l (lgvS l p))) := projS_isHermitian l p (lgΩ l p) (HState l (lgvS l p))
      _ = cinner (lgΩ l p) (HState l (projS l p (lgvS l p))) := by rw [projS_HState]
      _ = cinner (lgΩ l p) (HState l (lgvS l p)) := by rw [hself]
  have hexp : cinner (lgΩ l p) (HState l (lgvS l p)) =
      ((gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) * (1 / R l) : ℝ) : ℂ) *
        ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k) := by
    have hH_swap : cinner (lgΩ l p) (HState l (lgvS l p)) =
        ((lgS2 l p + 1 : ℕ) : ℂ) * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p *
          cinner (lgΩ l p) (HState l (actAll (su2 α β γ) (lgΩ l p)))) := by
      rw [show lgvS l p = projS l p (lgΩ l p) from rfl, ← projS_HState]
      have hfactor : ∑ A : Finset (X l), star (lgΩ l p A) * projS l p (HState l (lgΩ l p)) A =
          ((lgS2 l p + 1 : ℕ) : ℂ) * ∑ A : Finset (X l), star (lgΩ l p A) *
            hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p * actAll (su2 α β γ) (HState l (lgΩ l p)) A) := by
        simp only [projS, lgS2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _; ring
      change ∑ A : Finset (X l), star (lgΩ l p A) * projS l p (HState l (lgΩ l p)) A = _
      rw [hfactor]
      apply congrArg (((lgS2 l p + 1 : ℕ) : ℂ) * ·)
      rw [show ∑ A : Finset (X l), star (lgΩ l p A) *
            hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ lgS2 l p * actAll (su2 α β γ) (HState l (lgΩ l p)) A) =
          ∑ A : Finset (X l),
            hopfInt (fun α β γ => star (lgΩ l p A) * ((star (su2 α β γ 0 0)) ^ lgS2 l p * actAll (su2 α β γ) (HState l (lgΩ l p)) A)) by
        apply Finset.sum_congr rfl; intro A _; exact p3_hopf_mul _ _]
      rw [p3_hopf_sum_pull Finset.univ _ (fun A _ =>
        continuous_const.mul (((p3_cont_su2_entry 0 0).star.pow (lgS2 l p)).mul (p3_cont_actAll_su2 (HState l (lgΩ l p)) A)))]
      apply congrArg hopfInt; funext α β γ
      simp only [cinner, actAll_HState, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A _; ring
    rw [hH_swap]
    simp_rw [hmid]
    rw [← p3_hopf_mul]
    have hsum_h : hopfInt (fun α β γ => ∑ k : ZMod (l + 3), lghSlice l p α β γ k) =
        ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k) :=
      (p3_hopf_sum_pull Finset.univ (fun k α β γ => lghSlice l p α β γ k) fun k _ => lg_cont_hSlice l p k).symm
    rw [hsum_h]
    have hcoef : ((lgS2 l p + 1 : ℕ) : ℂ) * (((gap l * lgsθ l p ^ 2 / 4 * (lgM l : ℝ) : ℝ) : ℂ) *
          ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k)) =
        ((((lgS2 l p + 1 : ℕ) : ℝ) * (gap l * lgsθ l p ^ 2 / 4 * (lgM l : ℝ)) : ℝ) : ℂ) *
          ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k) := by push_cast; ring
    rw [hcoef]
    apply congrArg (· * ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k))
    have hMR : (lgM l : ℝ) = (V l : ℝ) / R l := by
      have hnat := congr_arg (Nat.cast (R := ℝ)) hVM
      rw [Nat.cast_mul] at hnat
      have hRl : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; ring
      rw [hRl] at hnat
      rw [hnat, mul_div_cancel_left₀ _ (R_pos l).ne']
    have hreal : ((lgS2 l p + 1 : ℕ) : ℝ) * (gap l * lgsθ l p ^ 2 / 4 * (lgM l : ℝ)) =
        gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) * (1 / R l) := by
      rw [hMR, hsθ_sq]; field_simp
    exact congrArg Complex.ofReal hreal
  rw [hci, hexp]
  have hcr : (((gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) * (1 / R l) : ℝ) : ℂ) *
        ∑ k : ZMod (l + 3), hopfInt (fun α β γ => lghSlice l p α β γ k)).re =
      gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) * (1 / R l) *
        ∑ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
  exact hcr

lemma lg_hf_norm_sq {l p : ℕ} (α β γ : ℝ) (k : ZMod (l + 3)) :
    ‖lgfSlice l p α β γ k‖ ^ 2 =
      (Real.cos α * Real.cos β) ^ 2 +
        (lgcθ l p * Real.cos α * Real.sin β + lgsθ l p * Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold lgfSlice
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  ring

lemma lg_hf_norm_le_one {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) (k : ZMod (l + 3)) : ‖lgfSlice l p α β γ k‖ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hcsθ, _, _, _, _, _, _, _⟩ := lg_params hl hp1 hp2
  have hsq : ‖lgfSlice l p α β γ k‖ ^ 2 ≤ 1 := by
    rw [lg_hf_norm_sq]
    have hcs : (lgcθ l p * Real.cos α * Real.sin β + lgsθ l p * Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 ≤
        (lgcθ l p ^ 2 + lgsθ l p ^ 2) * ((Real.cos α * Real.sin β) ^ 2 + (Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2) := by
      nlinarith [sq_nonneg (lgcθ l p * (Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) -
        lgsθ l p * (Real.cos α * Real.sin β))]
    rw [hcsθ, one_mul] at hcs
    have hsin1 : (Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β, sq_nonneg (Real.sin α)]
  nlinarith [norm_nonneg (lgfSlice l p α β γ k)]

lemma lg_ha_norm_le_one (α β γ : ℝ) : ‖star (su2 α β γ 0 0)‖ ≤ 1 := by
  simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', norm_mul,
    Complex.star_def, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.abs_cos_le_one α

lemma lg_prod_decay {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) :
    ∏ k : ZMod (l + 3), ‖lgfSlice l p α β γ k‖ ^ (lgM l - 1) ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β) := by
  obtain ⟨hM_ge, hVM, _, _, _, _, _, _, hcsθ, _, _, _, _, _, _, _⟩ := lg_params hl hp1 hp2
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hf_norm_sq := @lg_hf_norm_sq l p
  have hsum_deficit : ∑ k : ZMod (l + 3), (1 - ‖lgfSlice l p α β γ k‖ ^ 2) =
      R l * (lgsθ l p ^ 2 * (Real.cos α * Real.sin β) ^ 2 + (1 - lgsθ l p ^ 2 / 2) * Real.sin α ^ 2) := by
    have hterm : ∀ k : ZMod (l + 3),
        1 - ‖lgfSlice l p α β γ k‖ ^ 2 =
          Real.sin α ^ 2 + lgsθ l p ^ 2 * (Real.cos α * Real.sin β) ^ 2 -
          2 * lgcθ l p * lgsθ l p * (Real.cos α * Real.sin β) * Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l) -
          lgsθ l p ^ 2 * Real.sin α ^ 2 * (Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)) ^ 2 := by
      intro k; rw [hf_norm_sq]
      linear_combination (Real.cos α ^ 2) * (Real.cos_sq_add_sin_sq β).symm +
        (Real.cos_sq_add_sin_sq α).symm - (Real.cos α * Real.sin β) ^ 2 * hcsθ
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sin_zmod_zero, sum_sin_sq_zmod,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold R; push_cast; ring
  have hprod_sq : ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k‖ ^ 2) ^ (lgM l - 1) ≤
      Real.exp (-((lgM l - 1 : ℕ) : ℝ) * ∑ k : ZMod (l + 3), (1 - ‖lgfSlice l p α β γ k‖ ^ 2)) := by
    calc ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k‖ ^ 2) ^ (lgM l - 1)
        ≤ ∏ k : ZMod (l + 3), (Real.exp (-(1 - ‖lgfSlice l p α β γ k‖ ^ 2))) ^ (lgM l - 1) := by
            refine p3_prod_le_prod _ _ _ (fun _ _ => by positivity) fun k _ => ?_
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := Real.add_one_le_exp (-(1 - ‖lgfSlice l p α β γ k‖ ^ 2))
            linarith
      _ = ∏ k : ZMod (l + 3), Real.exp (-((lgM l - 1 : ℕ) : ℝ) * (1 - ‖lgfSlice l p α β γ k‖ ^ 2)) := by
            apply Finset.prod_congr rfl; intro k _; rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-((lgM l - 1 : ℕ) : ℝ) * ∑ k : ZMod (l + 3), (1 - ‖lgfSlice l p α β γ k‖ ^ 2)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
  have hM1_ge : (V l : ℝ) / 2 ≤ ((lgM l - 1 : ℕ) : ℝ) * R l := by
    have h2m : lgM l ≤ (lgM l - 1) * 2 := by omega
    have hMr : (lgM l : ℝ) / 2 ≤ ((lgM l - 1 : ℕ) : ℝ) := by
      have h : (lgM l : ℝ) ≤ (((lgM l - 1) * 2 : ℕ) : ℝ) := Nat.cast_le.mpr h2m
      push_cast at h; linarith
    have hMR : (lgM l : ℝ) * R l = (V l : ℝ) := by
      have h := congr_arg (Nat.cast (R := ℝ)) hVM; rw [Nat.cast_mul] at h
      have hRl : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; ring
      rw [hRl] at h; linarith
    have hRnn : 0 ≤ R l := (R_pos l).le
    calc (V l : ℝ) / 2 = (lgM l : ℝ) / 2 * R l := by rw [← hMR]; ring
      _ ≤ ((lgM l - 1 : ℕ) : ℝ) * R l := mul_le_mul_of_nonneg_right hMr hRnn
  have hQ_le : lgQ l p α β / 2 ≤ lgsθ l p ^ 2 * (Real.cos α * Real.sin β) ^ 2 + (1 - lgsθ l p ^ 2 / 2) * Real.sin α ^ 2 := by
    unfold lgQ; nlinarith [sq_nonneg (lgsθ l p), sq_nonneg (Real.sin α), sq_nonneg (Real.cos α * Real.sin β)]
  have hsq_le : (∏ k : ZMod (l + 3), ‖lgfSlice l p α β γ k‖ ^ (lgM l - 1)) ^ 2 ≤
      (Real.exp (-(V l : ℝ) / 8 * lgQ l p α β)) ^ 2 := by
    rw [← Finset.prod_pow, show (∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k‖ ^ (lgM l - 1)) ^ 2) =
        ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k‖ ^ 2) ^ (lgM l - 1) by
      apply Finset.prod_congr rfl; intro k _; rw [← pow_mul, ← pow_mul, mul_comm]]
    refine le_trans hprod_sq ?_
    rw [← Real.exp_nat_mul, hsum_deficit]
    apply Real.exp_le_exp.mpr
    have hQnn : 0 ≤ lgQ l p α β := by unfold lgQ; positivity
    have h1 : ((lgM l - 1 : ℕ) : ℝ) * R l * (lgQ l p α β / 2) ≤
        ((lgM l - 1 : ℕ) : ℝ) * R l * (lgsθ l p ^ 2 * (Real.cos α * Real.sin β) ^ 2 + (1 - lgsθ l p ^ 2 / 2) * Real.sin α ^ 2) :=
      mul_le_mul_of_nonneg_left hQ_le (mul_nonneg (Nat.cast_nonneg _) (R_pos l).le)
    have h2 : (V l : ℝ) / 2 * (lgQ l p α β / 2) ≤ ((lgM l - 1 : ℕ) : ℝ) * R l * (lgQ l p α β / 2) :=
      mul_le_mul_of_nonneg_right hM1_ge (by linarith only [hQnn])
    have hV3 : (V l : ℝ) = ((l : ℝ) + 3) ^ 3 := by rw [V_eq_R_pow l]; unfold R; ring
    norm_num; rw [hV3] at h2; linarith only [h1, h2]
  nlinarith [Finset.prod_nonneg fun k (_ : k ∈ Finset.univ) => pow_nonneg (norm_nonneg (lgfSlice l p α β γ k)) (lgM l - 1),
    Real.exp_pos (-(V l : ℝ) / 8 * lgQ l p α β)]

lemma lg_hg_norm_le {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) : ‖lggSlice l p α β γ‖ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β) := by
  have ha_norm_le_one := lg_ha_norm_le_one
  have hf_norm_le_one := @lg_hf_norm_le_one l p hl hp1 hp2
  have hprod_decay := @lg_prod_decay l p hl hp1 hp2
  unfold lggSlice; rw [norm_mul, norm_pow, norm_prod]
  calc ‖star (su2 α β γ 0 0)‖ ^ lgS2 l p * ∏ k : ZMod (l + 3), ‖lgfSlice l p α β γ k ^ lgM l‖
      ≤ 1 * ∏ k : ZMod (l + 3), ‖lgfSlice l p α β γ k‖ ^ (lgM l - 1) := by
          apply mul_le_mul (pow_le_one₀ (norm_nonneg _) (ha_norm_le_one α β γ)) _
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          apply p3_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
          intro k _; rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (hf_norm_le_one α β γ k) (by omega)
    _ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β) := by rw [one_mul]; exact hprod_decay α β γ

lemma lg_hh_norm_le {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (α β γ : ℝ) (k : ZMod (l + 3)) : ‖lghSlice l p α β γ k‖ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β) := by
  have ha_norm_le_one := lg_ha_norm_le_one
  have hf_norm_le_one := @lg_hf_norm_le_one l p hl hp1 hp2
  have hprod_decay := @lg_prod_decay l p hl hp1 hp2
  unfold lghSlice; rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
  have hne_k : k + 1 ≠ k := p3_zmod_add_one_ne l k
  have hprod_eq' : ‖lgfSlice l p α β γ k‖ ^ (lgM l - 1) * ‖lgfSlice l p α β γ (k + 1)‖ ^ (lgM l - 1) *
      ∏ j ∈ (Finset.univ.erase k).erase (k + 1), ‖lgfSlice l p α β γ j ^ lgM l‖ ≤
      ∏ j : ZMod (l + 3), ‖lgfSlice l p α β γ j‖ ^ (lgM l - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) _ (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ (k + 1)⟩),
        ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply p3_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
    intro j _; rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (hf_norm_le_one α β γ j) (by omega)
  calc ‖star (su2 α β γ 0 0)‖ ^ lgS2 l p * _
      ≤ 1 * ∏ j : ZMod (l + 3), ‖lgfSlice l p α β γ j‖ ^ (lgM l - 1) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) (ha_norm_le_one α β γ)) hprod_eq' (by positivity) zero_le_one
    _ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β) := by rw [one_mul]; exact hprod_decay α β γ

private lemma lg_phase_re {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (hplarge : (l + 3) ^ 11 < p ^ 4) (α β γ : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hr_sq : Real.sin α ^ 2 ≤ lgδ l)
    (hx3_sq8 : ((Real.cos α * Real.sin β) ^ 2) ^ 4 ≤ 1 / (16 * R l ^ 9))
    (hx3_le : |Real.cos α * Real.sin β| ≤ 1 / R l)
    (hr_le : Real.sin α ≤ 1 / R l)
    (hx0_ge : 1 / 2 ≤ Real.cos α * Real.cos β) :
    (1 / 2 : ℝ) * ‖lggSlice l p α β γ‖ ≤ (lggSlice l p α β γ).re := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVeq : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  obtain ⟨_, hVM, hcθ_nn, _, _, _, hsθ_sq_le_one, hsθ_pos, _, hcθ_le_one, _, _, _, _, _, hS2_eq⟩ := lg_params hl hp1 hp2
  set r : ℝ := Real.sin α
  set x0 : ℝ := Real.cos α * Real.cos β
  set x3 : ℝ := Real.cos α * Real.sin β
  have hr_nn : 0 ≤ r := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith only [hα.2, Real.pi_pos])
  have hx0_pos : 0 < x0 := by linarith only [hx0_ge]
  let yk : ZMod (l + 3) → ℝ := fun k => lgcθ l p * x3 + lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)
  have hyk_le : ∀ k, |yk k| ≤ 2 / R l := by
    intro k; dsimp [yk]
    have h1 : |lgcθ l p * x3| ≤ |x3| := by
      rw [abs_mul, abs_of_nonneg hcθ_nn]
      simpa using mul_le_mul_of_nonneg_right hcθ_le_one (abs_nonneg x3)
    have h2 : |lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)| ≤ r := by
      rw [abs_mul, abs_mul, abs_of_pos hsθ_pos, abs_of_nonneg hr_nn]
      have hs1 : lgsθ l p ≤ 1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one (by simpa using hsθ_sq_le_one)
      calc lgsθ l p * r * |Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)|
          ≤ (1 * r) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hs1 hr_nn) (Real.abs_sin_le_one _) (abs_nonneg _) (by linarith only [hr_nn])
        _ = r := by ring
    calc |lgcθ l p * x3 + lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)|
        ≤ |lgcθ l p * x3| + |lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)| := abs_add_le _ _
      _ ≤ |x3| + r := by linarith
      _ ≤ 1 / R l + 1 / R l := by linarith
      _ = 2 / R l := by ring
  let Φ : ℝ := (lgS2 l p : ℝ) * Real.arctan (-x3 / x0) + (lgM l : ℝ) * ∑ k : ZMod (l + 3), Real.arctan (yk k / x0)
  have hg_polar : lggSlice l p α β γ = (‖lggSlice l p α β γ‖ : ℂ) * Complex.exp (Complex.I * (Φ : ℂ)) := by
    have ha_eq : star (su2 α β γ 0 0) = (x0 : ℂ) + Complex.I * ((-x3 : ℝ) : ℂ) := by
      simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', Complex.star_def,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp only [x0, x3, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul]
      push_cast; ring
    have hf_eq : ∀ k : ZMod (l + 3), lgfSlice l p α β γ k = (x0 : ℂ) + Complex.I * (yk k : ℂ) := by
      intro k; simp only [lgfSlice, x0, x3, r, yk]; push_cast; ring
    have hna : Real.sqrt (x0 ^ 2 + (-x3) ^ 2) = ‖star (su2 α β γ 0 0)‖ := by
      rw [ha_eq, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring_nf
    have hnf : ∀ k, Real.sqrt (x0 ^ 2 + (yk k) ^ 2) = ‖lgfSlice l p α β γ k‖ := fun k => by
      rw [hf_eq k, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring_nf
    unfold lggSlice
    rw [ha_eq, complex_eq_norm_mul_exp_arctan x0 (-x3) hx0_pos, hna]
    simp_rw [hf_eq, complex_eq_norm_mul_exp_arctan x0 (yk _) hx0_pos, hnf]
    rw [mul_pow, ← Complex.exp_nat_mul]
    simp_rw [mul_pow, ← Complex.exp_nat_mul, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    apply congrArg₂ (· * ·)
    · have hn_exp : ‖Complex.exp (↑(lgS2 l p) * (Complex.I * ↑(Real.arctan (-x3 / x0))) +
          ∑ x : ZMod (l + 3), ↑(lgM l) * (Complex.I * ↑(Real.arctan (yk x / x0))))‖ = 1 := by
        rw [show ↑(lgS2 l p) * (Complex.I * ↑(Real.arctan (-x3 / x0))) +
            ∑ x : ZMod (l + 3), ↑(lgM l) * (Complex.I * ↑(Real.arctan (yk x / x0))) = (Φ : ℂ) * Complex.I by
          dsimp [Φ]; push_cast; rw [add_mul]
          apply congrArg₂ (· + ·) (by ring)
          rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring]
        exact Complex.norm_exp_ofReal_mul_I Φ
      have hcast : (↑‖star (su2 α β γ 0 0)‖ : ℂ) ^ lgS2 l p * ∏ x : ZMod (l + 3), (↑‖lgfSlice l p α β γ x‖ : ℂ) ^ lgM l =
          ((‖star (su2 α β γ 0 0)‖ ^ lgS2 l p * ∏ x : ZMod (l + 3), ‖lgfSlice l p α β γ x‖ ^ lgM l : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, norm_mul, hn_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · apply congrArg Complex.exp; dsimp [Φ]; push_cast; rw [mul_add]
      apply congrArg₂ (· + ·) (by ring)
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  have hΦ_abs : |Φ| ≤ Real.pi / 3 := by
    have hlin0 : (lgS2 l p : ℝ) * (-x3 / x0) + (lgM l : ℝ) * ∑ k : ZMod (l + 3), (yk k / x0) = 0 := by
      simp_rw [← Finset.sum_div, yk, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sin_zmod_zero,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [hS2_eq]
      have hMR : (lgM l : ℝ) * R l = (V l : ℝ) := by
        have h := congr_arg (Nat.cast (R := ℝ)) hVM; rw [Nat.cast_mul] at h
        have hRl : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; ring
        rw [hRl] at h; linarith only [h]
      have hRval : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; ring
      rw [hRval]; field_simp; linear_combination x3 * lgcθ l p * hMR
    have hΦ_eq : Φ = (lgS2 l p : ℝ) * (Real.arctan (-x3 / x0) - (-x3 / x0)) +
        (lgM l : ℝ) * ∑ k : ZMod (l + 3), (Real.arctan (yk k / x0) - yk k / x0) := by
      have : ∑ k : ZMod (l + 3), (Real.arctan (yk k / x0) - yk k / x0) =
          (∑ k, Real.arctan (yk k / x0)) - (∑ k, yk k / x0) := Finset.sum_sub_distrib _ _
      rw [this]; dsimp [Φ]; linarith
    rw [hΦ_eq]
    have h1 : |(lgS2 l p : ℝ) * (Real.arctan (-x3 / x0) - (-x3 / x0))| ≤ (V l : ℝ) * ((2 * |x3|) ^ 3 / 3) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hS2le : (lgS2 l p : ℝ) ≤ V l := by exact_mod_cast Nat.sub_le (V l) (2 * p)
      have harg : |-x3 / x0| ≤ 2 * |x3| := by
        rw [abs_div, abs_neg, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]; nlinarith [abs_nonneg x3]
      calc (lgS2 l p : ℝ) * |Real.arctan (-x3 / x0) - (-x3 / x0)|
          ≤ (V l : ℝ) * (|-x3 / x0| ^ 3 / 3) :=
              mul_le_mul hS2le (abs_arctan_sub_self_le _) (abs_nonneg _) hVpos.le
        _ ≤ (V l : ℝ) * ((2 * |x3|) ^ 3 / 3) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) harg 3) (by norm_num)) hVpos.le
    have h2 : |(lgM l : ℝ) * ∑ k : ZMod (l + 3), (Real.arctan (yk k / x0) - yk k / x0)| ≤
        (V l : ℝ) * ((2 * (|x3| + r)) ^ 3 / 3) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hMR : (lgM l : ℝ) * R l = (V l : ℝ) := by
        have h := congr_arg (Nat.cast (R := ℝ)) hVM; rw [Nat.cast_mul] at h
        have hRl : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; ring
        rw [hRl] at h; linarith only [h]
      calc (lgM l : ℝ) * |∑ k : ZMod (l + 3), (Real.arctan (yk k / x0) - yk k / x0)|
          ≤ (lgM l : ℝ) * ∑ k : ZMod (l + 3), |Real.arctan (yk k / x0) - yk k / x0| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
        _ ≤ (lgM l : ℝ) * ∑ _k : ZMod (l + 3), ((2 * (|x3| + r)) ^ 3 / 3) := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              apply Finset.sum_le_sum; intro k _
              have hyk_xr : |yk k| ≤ |x3| + r := by
                dsimp [yk]
                have ha1 : |lgcθ l p * x3| ≤ |x3| := by
                  rw [abs_mul, abs_of_nonneg hcθ_nn]
                  simpa using mul_le_mul_of_nonneg_right hcθ_le_one (abs_nonneg x3)
                have ha2 : |lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)| ≤ r := by
                  rw [abs_mul, abs_mul, abs_of_pos hsθ_pos, abs_of_nonneg hr_nn]
                  have hs1 : lgsθ l p ≤ 1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one (by simpa using hsθ_sq_le_one)
                  calc lgsθ l p * r * |Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)|
                      ≤ (1 * r) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hs1 hr_nn) (Real.abs_sin_le_one _) (abs_nonneg _) (by linarith only [hr_nn])
                    _ = r := by ring
                exact le_trans (abs_add_le _ _) (by linarith only [ha1, ha2])
              have harg : |yk k / x0| ≤ 2 * (|x3| + r) := by
                rw [abs_div, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]
                have hmul := mul_le_mul_of_nonneg_left hx0_ge (by positivity : 0 ≤ 2 * (|x3| + r))
                linarith only [hyk_xr, hmul]
              exact le_trans (abs_arctan_sub_self_le _)
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) harg 3) (by norm_num))
        _ = (V l : ℝ) * ((2 * (|x3| + r)) ^ 3 / 3) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
                show ((l + 3 : ℕ) : ℝ) = R l by unfold R; push_cast; ring, ← mul_assoc, hMR]
    have hVx3 : (V l : ℝ) * |x3| ^ 3 ≤ 1 / 50 := by
      have h8 : ((V l : ℝ) * |x3| ^ 3) ^ 8 ≤ (1 / 50 : ℝ) ^ 8 := by
        rw [mul_pow, show (|x3| ^ 3) ^ 8 = ((x3 ^ 2) ^ 4) ^ 3 by
          rw [← pow_mul, ← pow_mul, ← pow_mul, show (3 * 8 : ℕ) = 2 * 12 by norm_num, pow_mul, sq_abs, ← pow_mul]]
        have hpow3 : ((x3 ^ 2) ^ 4) ^ 3 ≤ (1 / (16 * R l ^ 9)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hx3_sq8 3
        have hV8 : (V l : ℝ) ^ 8 = R l ^ 24 := by rw [hVeq]; ring
        rw [hV8]
        calc R l ^ 24 * ((x3 ^ 2) ^ 4) ^ 3
            ≤ R l ^ 24 * (1 / (16 * R l ^ 9)) ^ 3 := mul_le_mul_of_nonneg_left hpow3 (by positivity)
          _ = 1 / (4096 * R l ^ 3) := by field_simp; ring
          _ ≤ (1 / 50 : ℝ) ^ 8 := by
              rw [one_div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hR_ge 3]
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
    have hVr : (V l : ℝ) * r ^ 3 ≤ 1 / 50 := by
      have h4 : ((V l : ℝ) * r ^ 3) ^ 4 ≤ (1 / 50 : ℝ) ^ 4 := by
        rw [mul_pow, show (r ^ 3) ^ 4 = (r ^ 2) ^ 6 by ring]
        have h6 : (r ^ 2) ^ 6 ≤ lgδ l ^ 6 := pow_le_pow_left₀ (by positivity) hr_sq 6
        have hδ6 : lgδ l ^ 6 = R l ^ 3 / R l ^ 18 := by
          unfold lgδ; rw [hVeq, div_pow, show Real.sqrt (R l) ^ 6 = (Real.sqrt (R l) ^ 2) ^ 3 by ring,
            Real.sq_sqrt hRpos.le]; ring
        have hV4 : (V l : ℝ) ^ 4 = R l ^ 12 := by rw [hVeq]; ring
        rw [hδ6] at h6; rw [hV4]
        calc R l ^ 12 * (r ^ 2) ^ 6
            ≤ R l ^ 12 * (R l ^ 3 / R l ^ 18) := mul_le_mul_of_nonneg_left h6 (pow_nonneg hRpos.le 12)
          _ = 1 / R l ^ 3 := by field_simp
          _ ≤ (1 / 50 : ℝ) ^ 4 := by
              rw [one_div_pow]
              exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (50 : ℝ) ^ 4 ≤ ((10 : ℝ) ^ 9) ^ 3)
                (pow_le_pow_left₀ (by norm_num) hR_ge 3))
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) h4
    have hcube : (|x3| + r) ^ 3 ≤ 4 * (|x3| ^ 3 + r ^ 3) := by
      have hm := mul_nonneg (add_nonneg (abs_nonneg x3) hr_nn) (sq_nonneg (|x3| - r))
      linarith only [hm, show 4 * (|x3| ^ 3 + r ^ 3) - (|x3| + r) ^ 3 = 3 * (|x3| + r) * (|x3| - r) ^ 2 by ring]
    have htot : (V l : ℝ) * ((2 * |x3|) ^ 3 / 3) + (V l : ℝ) * ((2 * (|x3| + r)) ^ 3 / 3) ≤ Real.pi / 3 := by
      have hstep : (V l : ℝ) * ((2 * |x3|) ^ 3 / 3) + (V l : ℝ) * ((2 * (|x3| + r)) ^ 3 / 3) ≤
          (40 / 3) * ((V l : ℝ) * |x3| ^ 3) + (32 / 3) * ((V l : ℝ) * r ^ 3) := by
        have hm := mul_le_mul_of_nonneg_left hcube hVpos.le; linarith only [hm]
      linarith only [hstep, hVx3, hVr, Real.pi_gt_three]
    calc _ ≤ |(lgS2 l p : ℝ) * (Real.arctan (-x3 / x0) - (-x3 / x0))| +
            |(lgM l : ℝ) * ∑ k : ZMod (l + 3), (Real.arctan (yk k / x0) - yk k / x0)| := abs_add_le _ _
      _ ≤ _ := by linarith only [h1, h2, htot]
  have hcos_ge : 1 / 2 ≤ Real.cos Φ := by
    have : Real.cos (Real.pi / 3) ≤ Real.cos |Φ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith only [hΦ_abs, Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hΦ_abs
    rw [Real.cos_abs, Real.cos_pi_div_three] at this
    exact this
  have hg_re : (1 / 2 : ℝ) * ‖lggSlice l p α β γ‖ ≤ (lggSlice l p α β γ).re := by
    have hre : (lggSlice l p α β γ).re = ‖lggSlice l p α β γ‖ * Real.cos Φ := by
      conv_lhs => rw [hg_polar, show Complex.I * (Φ : ℂ) = (Φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    rw [hre]
    have hm := mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg (lggSlice l p α β γ))
    linarith only [hm]

  exact hg_re

lemma lg_B_bounds {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (hplarge : (l + 3) ^ 11 < p ^ 4)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (β : ℝ) (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (γ : ℝ) (hQ : lgQ l p α β ≤ lgδ l) :
    (1 / 2 : ℝ) * ‖lggSlice l p α β γ‖ ≤ (lggSlice l p α β γ).re ∧
    ∀ k : ZMod (l + 3), (lghSlice l p α β γ k).re - (lggSlice l p α β γ).re ≤ (80 / R l) * (lggSlice l p α β γ).re := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVeq : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  obtain ⟨hM_ge, hVM, hcθ_nn, _, _, hsθ_sq_ge, hsθ_sq_le_one, hsθ_pos, _, hcθ_le_one, _, _, _, _, _, hS2_eq⟩ := lg_params hl hp1 hp2
  have hf_norm_sq := @lg_hf_norm_sq l p
  have hf_norm_le_one := @lg_hf_norm_le_one l p hl hp1 hp2
  have hδ_pos : 0 < lgδ l := by unfold lgδ; positivity
  set r : ℝ := Real.sin α
  set x0 : ℝ := Real.cos α * Real.cos β
  set x3 : ℝ := Real.cos α * Real.sin β
  have hr_nn : 0 ≤ r := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hx0_nn : 0 ≤ x0 := mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
    (Real.cos_nonneg_of_mem_Icc hβ)
  have hr_sq : r ^ 2 ≤ lgδ l := by unfold lgQ at hQ; linarith [mul_nonneg (sq_nonneg (lgsθ l p)) (sq_nonneg x3)]
  have hsθ_x3 : lgsθ l p ^ 2 * x3 ^ 2 ≤ lgδ l := by unfold lgQ at hQ; linarith [sq_nonneg r]
  have hsθ8 : 16 / R l ≤ (lgsθ l p ^ 2) ^ 4 := by
    have hp4 : R l ^ 11 < (p : ℝ) ^ 4 := by
      have h : (((l + 3) ^ 11 : ℕ) : ℝ) < ((p ^ 4 : ℕ) : ℝ) := Nat.cast_lt.mpr hplarge
      push_cast at h; unfold R; linarith
    have h1 : (2 * (p : ℝ) / V l) ^ 4 ≤ (lgsθ l p ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hsθ_sq_ge 4
    have h2 : 16 / R l ≤ (2 * (p : ℝ) / V l) ^ 4 := by
      rw [hVeq, show (2 * (p : ℝ) / R l ^ 3) ^ 4 = 16 * (p : ℝ) ^ 4 / R l ^ 12 by ring,
        div_le_div_iff₀ hRpos (by positivity)]
      have hR12 : R l ^ 12 = R l * R l ^ 11 := by ring
      rw [hR12]
      linarith [mul_le_mul_of_nonneg_left hp4.le (by positivity : (0 : ℝ) ≤ 16 * R l)]
    linarith
  have hx3_sq8 : (x3 ^ 2) ^ 4 ≤ 1 / (16 * R l ^ 9) := by
    have h1 : (lgsθ l p ^ 2) ^ 4 * (x3 ^ 2) ^ 4 ≤ lgδ l ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsθ_x3 4
    have hδ4 : lgδ l ^ 4 = 1 / R l ^ 10 := by
      unfold lgδ; rw [hVeq, div_pow, show Real.sqrt (R l) ^ 4 = (Real.sqrt (R l) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hRpos.le]; field_simp
    rw [hδ4] at h1
    have h2 : (16 / R l) * (x3 ^ 2) ^ 4 ≤ 1 / R l ^ 10 :=
      le_trans (mul_le_mul_of_nonneg_right hsθ8 (by positivity)) h1
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hRpos (by positivity)] at h2
    have hmul : R l * ((x3 ^ 2) ^ 4 * (16 * R l ^ 9)) ≤ R l * 1 := by
      calc R l * ((x3 ^ 2) ^ 4 * (16 * R l ^ 9)) = 16 * (x3 ^ 2) ^ 4 * R l ^ 10 := by ring
        _ ≤ 1 * R l := h2
        _ = R l * 1 := by ring
    exact le_of_mul_le_mul_left hmul hRpos
  have hx3_le : |x3| ≤ 1 / R l := by
    have h8 : |x3| ^ 8 ≤ (1 / R l) ^ 8 := by
      rw [show |x3| ^ 8 = (x3 ^ 2) ^ 4 by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs], one_div_pow]
      have hR1 : (1 : ℝ) ≤ R l := by linarith
      have hle : R l ^ 8 ≤ 16 * R l ^ 9 := by
        calc R l ^ 8 = R l ^ 8 * 1 := by ring
          _ ≤ R l ^ 8 * (16 * R l) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 16 * R l ^ 9 := by ring
      exact le_trans hx3_sq8 (one_div_le_one_div_of_le (by positivity) hle)
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  have hr_le : r ≤ 1 / R l := by
    have h2 : r ^ 2 ≤ (1 / R l) ^ 2 := by
      have hsqrt_le : Real.sqrt (R l) ≤ R l := by
        have hsq : Real.sqrt (R l) ^ 2 = R l := Real.sq_sqrt hRpos.le
        nlinarith [Real.sqrt_nonneg (R l), show (1 : ℝ) ≤ R l by linarith]
      have hδ_le : lgδ l ≤ 1 / R l ^ 2 := by
        unfold lgδ; rw [hVeq, div_le_div_iff₀ (by positivity) (by positivity)]
        calc Real.sqrt (R l) * R l ^ 2 ≤ R l * R l ^ 2 := mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
          _ = 1 * R l ^ 3 := by ring
      rw [one_div_pow]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h2
  have hx0_ge : 1 / 2 ≤ x0 := by
    have hsum : x0 ^ 2 + x3 ^ 2 + r ^ 2 = 1 := by
      dsimp [x0, x3, r]
      linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α
    have hx3s : x3 ^ 2 ≤ (1 / R l) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx3_le 2
    have hrs : r ^ 2 ≤ (1 / R l) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
    have hR10 : (10 : ℝ) ≤ R l := by linarith
    have hsmall : (1 / R l) ^ 2 ≤ 1 / 100 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h4 : (1 / 2 : ℝ) ^ 2 ≤ x0 ^ 2 := by linarith [hsum, hx3s, hrs, hsmall]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hx0_nn h4
  have hx0_pos : 0 < x0 := by linarith
  -- Phase bound: |Φ| ≤ π / 3
  have hg_re := lg_phase_re hl hp1 hp2 hplarge α β γ hα hβ hr_sq hx3_sq8 hx3_le hr_le hx0_ge
  let yk : ZMod (l + 3) → ℝ := fun k => lgcθ l p * x3 + lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)
  have hyk_le : ∀ k, |yk k| ≤ 2 / R l := fun k => by
    have h1 : |lgcθ l p * x3| ≤ |x3| := by
      rw [abs_mul, abs_of_nonneg hcθ_nn]; simpa using mul_le_mul_of_nonneg_right hcθ_le_one (abs_nonneg x3)
    have h2 : |lgsθ l p * r * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)| ≤ r := by
      rw [abs_mul, abs_mul, abs_of_pos hsθ_pos, abs_of_nonneg hr_nn]
      have hs1 : lgsθ l p ≤ 1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one (by simpa using hsθ_sq_le_one)
      calc lgsθ l p * r * |Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l)|
          ≤ (1 * r) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hs1 hr_nn) (Real.abs_sin_le_one _) (abs_nonneg _) (by linarith only [hr_nn])
        _ = r := by ring
    exact le_trans (abs_add_le _ _) (by
      have h2r : 1 / R l + 1 / R l = 2 / R l := by ring
      linarith only [h1, h2, hx3_le, hr_le, h2r])
  refine ⟨hg_re, fun k => ?_⟩
  -- |h_k - g| ≤ |h_k| * |1 - f_k f_{k+1}| ≤ 4 |g| * (4 * (2 / R)) = 32 / R * |g| ≤ 64 / R * Re(g) ≤ 80 / R * Re(g)!
  have hne_k : k + 1 ≠ k := p3_zmod_add_one_ne l k
  have hg_eq_h : lggSlice l p α β γ = lghSlice l p α β γ k * (lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)) := by
    unfold lggSlice lghSlice
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) _ (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ (k + 1)⟩)]
    have hM1 : lgM l = (lgM l - 1) + 1 := by omega
    rw [show lgfSlice l p α β γ k ^ lgM l = lgfSlice l p α β γ k ^ (lgM l - 1) * lgfSlice l p α β γ k by
        conv_lhs => rw [hM1]; rw [pow_succ],
      show lgfSlice l p α β γ (k + 1) ^ lgM l = lgfSlice l p α β γ (k + 1) ^ (lgM l - 1) * lgfSlice l p α β γ (k + 1) by
        conv_lhs => rw [hM1]; rw [pow_succ]]
    ring
  have hf_ge : ∀ j, 1 / 2 ≤ ‖lgfSlice l p α β γ j‖ := fun j => by
    have hsq : x0 ^ 2 ≤ ‖lgfSlice l p α β γ j‖ ^ 2 := by
      rw [hf_norm_sq]
      linarith only [sq_nonneg (lgcθ l p * Real.cos α * Real.sin β +
        lgsθ l p * Real.sin α * Real.sin (γ - 2 * Real.pi * (j.val : ℝ) / R l))]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _)
      (le_trans (pow_le_pow_left₀ (by norm_num) hx0_ge 2) hsq)
  have hh_le_4g : ‖lghSlice l p α β γ k‖ ≤ 4 * ‖lggSlice l p α β γ‖ := by
    have hn := congr_arg norm hg_eq_h
    rw [norm_mul, norm_mul] at hn
    have hprod_ge : (1 / 4 : ℝ) ≤ ‖lgfSlice l p α β γ k‖ * ‖lgfSlice l p α β γ (k + 1)‖ := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ ‖lgfSlice l p α β γ k‖ * ‖lgfSlice l p α β γ (k + 1)‖ :=
            mul_le_mul (hf_ge k) (hf_ge (k + 1)) (by norm_num) (norm_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg (lghSlice l p α β γ k))
    linarith only [hn, hm]
  have h1mf : ∀ j, ‖1 - lgfSlice l p α β γ j‖ ≤ 5 / R l := fun j => by
    have h1x : 1 - x0 ≤ 1 / R l := by
      have hsum : x0 ^ 2 + x3 ^ 2 + r ^ 2 = 1 := by
        dsimp [x0, x3, r]
        linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α
      have hx3s : x3 ^ 2 ≤ (1 / R l) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx3_le 2
      have hrs : r ^ 2 ≤ (1 / R l) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
      have h2r : 1 / R l ^ 2 + 1 / R l ^ 2 = 2 / R l ^ 2 := by ring
      have h1x2 : 1 - x0 ^ 2 ≤ 2 / R l ^ 2 := by rw [one_div_pow] at hx3s hrs; linarith only [hsum, hx3s, hrs, h2r]
      have hx1 : x0 ≤ 1 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one
        (by linarith only [hsum, sq_nonneg x3, sq_nonneg r])
      have h1x0 : 1 - x0 ≤ 1 - x0 ^ 2 := by
        have hm := mul_nonneg (sub_nonneg.mpr hx1) (by linarith only [hx0_ge] : 0 ≤ x0)
        linarith only [hm]
      have h2le : 2 / R l ^ 2 ≤ 1 / R l := by
        rw [div_le_div_iff₀ (pow_pos hRpos 2) hRpos]
        calc 2 * R l ≤ R l * R l := mul_le_mul_of_nonneg_right (by linarith only [hR_ge]) hRpos.le
          _ = 1 * R l ^ 2 := by ring
      linarith only [h1x0, h1x2, h2le]
    calc ‖1 - lgfSlice l p α β γ j‖
        = ‖((1 - x0 : ℝ) : ℂ) + (-(yk j : ℝ) : ℂ) * Complex.I‖ := by
            congr 1; simp only [lgfSlice, x0, x3, r, yk]; push_cast; ring
      _ ≤ ‖((1 - x0 : ℝ) : ℂ)‖ + ‖(-(yk j : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (1 - x0) + |yk j| := by
            have hx1 : x0 ≤ 1 := by
              have hsum : x0 ^ 2 + x3 ^ 2 + r ^ 2 = 1 := by
                dsimp [x0, x3, r]; linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α
              exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one (by linarith only [hsum, sq_nonneg x3, sq_nonneg r])
            rw [Complex.norm_real, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1)]
      _ ≤ 1 / R l + 2 / R l := by linarith only [h1x, hyk_le j]
      _ ≤ 5 / R l := by
            rw [show 1 / R l + 2 / R l = 3 / R l by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hRpos.le
  have hdiff_1 : ‖1 - lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)‖ ≤ 10 / R l := by
    calc ‖1 - lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)‖
        = ‖(1 - lgfSlice l p α β γ k) + lgfSlice l p α β γ k * (1 - lgfSlice l p α β γ (k + 1))‖ := by congr 1; ring
      _ ≤ ‖1 - lgfSlice l p α β γ k‖ + ‖lgfSlice l p α β γ k‖ * ‖1 - lgfSlice l p α β γ (k + 1)‖ := by
            exact le_trans (norm_add_le _ _) (by rw [norm_mul])
      _ ≤ 5 / R l + 1 * (5 / R l) := by
            have h1 := h1mf k
            have h2 := mul_le_mul (hf_norm_le_one α β γ k) (h1mf (k + 1)) (norm_nonneg _) zero_le_one
            linarith
      _ = 10 / R l := by ring
  calc (lghSlice l p α β γ k).re - (lggSlice l p α β γ).re
      = (lghSlice l p α β γ k - lggSlice l p α β γ).re := by simp
    _ ≤ ‖lghSlice l p α β γ k - lggSlice l p α β γ‖ := Complex.re_le_norm _
    _ = ‖lghSlice l p α β γ k‖ * ‖1 - lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)‖ := by
          rw [hg_eq_h, show lghSlice l p α β γ k - lghSlice l p α β γ k * (lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)) =
            lghSlice l p α β γ k * (1 - lgfSlice l p α β γ k * lgfSlice l p α β γ (k + 1)) by ring, norm_mul]
    _ ≤ (4 * ‖lggSlice l p α β γ‖) * (10 / R l) := mul_le_mul hh_le_4g hdiff_1 (norm_nonneg _) (by positivity)
    _ = (40 / R l) * ‖lggSlice l p α β γ‖ := by ring
    _ ≤ (80 / R l) * (lggSlice l p α β γ).re := by
          have : (40 / R l) * ‖lggSlice l p α β γ‖ = (80 / R l) * ((1 / 2) * ‖lggSlice l p α β γ‖) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hg_re (by positivity)

lemma lg_tail_small {l : ℕ} (hl : 10 ^ 9 ≤ l) :
    lgtailB l ≤ (1 / R l) * ((1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l)))) := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have h1 := exp_neg_le_div_pow_24 (Real.sqrt (R l) / 8) (by positivity)
  have hpow24 : (Real.sqrt (R l) / 8) ^ 24 = R l ^ 12 / 8 ^ 24 := by
    rw [div_pow, show Real.sqrt (R l) ^ 24 = (Real.sqrt (R l) ^ 2) ^ 12 by ring,
      Real.sq_sqrt hRpos.le]
  rw [hpow24] at h1
  have htail_le : lgtailB l ≤ (Nat.factorial 24 : ℝ) * 8 ^ 24 / R l ^ 12 := by
    unfold lgtailB; rw [show -Real.sqrt (R l) / 8 = -(Real.sqrt (R l) / 8) by ring]
    calc _ ≤ (Nat.factorial 24 : ℝ) / (R l ^ 12 / 8 ^ 24) := h1
      _ = (Nat.factorial 24 : ℝ) * 8 ^ 24 / R l ^ 12 := by field_simp
  have hsqrt_le : Real.sqrt (R l) ≤ R l := by
    have := Real.sq_sqrt hRpos.le; nlinarith [Real.sqrt_nonneg (R l)]
  have hR6 : 2000 * (Nat.factorial 24 : ℝ) * 8 ^ 24 ≤ R l ^ 6 := by
    have hpow6 : ((10 : ℝ) ^ 9) ^ 6 ≤ R l ^ 6 := pow_le_pow_left₀ (by norm_num) hR_ge 6
    have hconst : 2000 * (Nat.factorial 24 : ℝ) * 8 ^ 24 ≤ ((10 : ℝ) ^ 9) ^ 6 := by
      norm_num [Nat.factorial]
    linarith
  calc lgtailB l ≤ (Nat.factorial 24 : ℝ) * 8 ^ 24 / R l ^ 12 := htail_le
    _ ≤ 1 / (2000 * R l ^ 6) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hR_ge 6]
    _ ≤ (1 / R l) * ((1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l)))) := by
        rw [show (1 / R l) * ((1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l)))) =
            1 / (2000 * (R l ^ 5 * Real.sqrt (R l))) by ring]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        nlinarith [pow_nonneg hRpos.le 5]

lemma lg_shift_g {l p : ℕ} (hp2 : 2 * p ≤ V l) (α β γ : ℝ) :
    lggSlice l p α (β + Real.pi) (γ + Real.pi) = lggSlice l p α β γ := by
  have hVM : V l = (l + 3) * lgM l := by unfold V lgM; ring
  have hf_neg : ∀ k, lgfSlice l p α (β + Real.pi) (γ + Real.pi) k = -lgfSlice l p α β γ k := by
    intro k; simp only [lgfSlice, Real.cos_add_pi, Real.sin_add_pi,
      show γ + Real.pi - 2 * Real.pi * (k.val : ℝ) / R l =
        (γ - 2 * Real.pi * (k.val : ℝ) / R l) + Real.pi by ring]
    push_cast; ring
  have ha_neg : star (su2 α (β + Real.pi) (γ + Real.pi) 0 0) = -star (su2 α β γ 0 0) := by
    have := congr_fun (congr_fun (su2_shift_pi α β γ) 0) 0
    simpa [Matrix.neg_apply] using congr_arg star this
  unfold lggSlice
  rw [ha_neg, neg_eq_neg_one_mul (star (su2 α β γ 0 0)),
    show (∏ k : ZMod (l + 3), lgfSlice l p α (β + Real.pi) (γ + Real.pi) k ^ lgM l) =
      ∏ k : ZMod (l + 3), ((-1 : ℂ) ^ lgM l * lgfSlice l p α β γ k ^ lgM l) from
    Finset.prod_congr rfl fun k _ => by rw [hf_neg k, neg_eq_neg_one_mul, mul_pow]]
  rw [mul_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul]
  rw [show (-1 : ℂ) ^ lgS2 l p * star (su2 α β γ 0 0) ^ lgS2 l p *
      ((-1 : ℂ) ^ (lgM l * (l + 3)) * ∏ x : ZMod (l + 3), lgfSlice l p α β γ x ^ lgM l) =
      (-1 : ℂ) ^ (lgS2 l p + (l + 3) * lgM l) *
        (star (su2 α β γ 0 0) ^ lgS2 l p * ∏ x : ZMod (l + 3), lgfSlice l p α β γ x ^ lgM l) by
    rw [pow_add, mul_comm (lgM l) (l + 3)]; ring]
  have heven : Even (lgS2 l p + (l + 3) * lgM l) := by
    have h1 : (l + 3) * lgM l = V l := hVM.symm
    rw [h1]; unfold lgS2; exact ⟨V l - p, by omega⟩
  rw [heven.neg_one_pow, one_mul]

lemma lg_shift_h {l p : ℕ} (hp2 : 2 * p ≤ V l) (k : ZMod (l + 3)) (α β γ : ℝ) :
    lghSlice l p α (β + Real.pi) (γ + Real.pi) k = lghSlice l p α β γ k := by
  have hVM : V l = (l + 3) * lgM l := by unfold V lgM; ring
  have hf_neg : ∀ j, lgfSlice l p α (β + Real.pi) (γ + Real.pi) j = -lgfSlice l p α β γ j := by
    intro j; simp only [lgfSlice, Real.cos_add_pi, Real.sin_add_pi,
      show γ + Real.pi - 2 * Real.pi * (j.val : ℝ) / R l =
        (γ - 2 * Real.pi * (j.val : ℝ) / R l) + Real.pi by ring]
    push_cast; ring
  have ha_neg : star (su2 α (β + Real.pi) (γ + Real.pi) 0 0) = -star (su2 α β γ 0 0) := by
    have := congr_fun (congr_fun (su2_shift_pi α β γ) 0) 0
    simpa [Matrix.neg_apply] using congr_arg star this
  have hne_k : k + 1 ≠ k := p3_zmod_add_one_ne l k
  have hcard_er : ((Finset.univ.erase k).erase (k + 1)).card = l + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  unfold lghSlice
  rw [ha_neg, hf_neg k, hf_neg (k + 1),
    show (∏ j ∈ (Finset.univ.erase k).erase (k + 1), lgfSlice l p α (β + Real.pi) (γ + Real.pi) j ^ lgM l) =
      ∏ j ∈ (Finset.univ.erase k).erase (k + 1), ((-1 : ℂ) ^ lgM l * lgfSlice l p α β γ j ^ lgM l) from
    Finset.prod_congr rfl fun j _ => by rw [hf_neg j, neg_eq_neg_one_mul, mul_pow]]
  rw [neg_eq_neg_one_mul (star (su2 α β γ 0 0)), neg_eq_neg_one_mul (lgfSlice l p α β γ k),
    neg_eq_neg_one_mul (lgfSlice l p α β γ (k + 1)),
    mul_pow, mul_pow, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_const, hcard_er, ← pow_mul]
  have hsign : (-1 : ℂ) ^ lgS2 l p * ((-1 : ℂ) ^ (lgM l - 1) * (-1 : ℂ) ^ (lgM l - 1) * (-1 : ℂ) ^ ((l + 1) * lgM l)) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    have hev : Even (lgS2 l p + ((lgM l - 1) + (lgM l - 1) + (l + 1) * lgM l)) := by
      have h1 : (lgM l - 1) + (lgM l - 1) + (l + 1) * lgM l = V l - 2 := by
        have hM1 : 1 ≤ lgM l := by unfold lgM; exact Nat.one_le_pow 2 (l + 3) (by omega)
        have hmul : (l + 3) * lgM l = 2 * lgM l + (l + 1) * lgM l := by ring
        rw [hVM, hmul]; omega
      have hV2 : 2 ≤ V l := by have := V_ge_27 l; omega
      rw [h1]; unfold lgS2; exact ⟨V l - p - 1, by omega⟩
    exact hev.neg_one_pow
  linear_combination hsign * (star (su2 α β γ 0 0) ^ lgS2 l p * (lgfSlice l p α β γ k ^ (lgM l - 1) *
    lgfSlice l p α β γ (k + 1) ^ (lgM l - 1) * ∏ j ∈ (Finset.univ.erase k).erase (k + 1), lgfSlice l p α β γ j ^ lgM l))

lemma lg_per_f {l p : ℕ} (α β γ : ℝ) (k : ZMod (l + 3)) :
    lgfSlice l p α (β + 2 * Real.pi) γ k = lgfSlice l p α β γ k ∧
    lgfSlice l p α β (γ + 2 * Real.pi) k = lgfSlice l p α β γ k := by
  have hsin : Real.sin (γ + 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / R l) =
      Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l) := by
    rw [show γ + 2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / R l =
      (γ - 2 * Real.pi * (k.val : ℝ) / R l) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  constructor
  · unfold lgfSlice; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · unfold lgfSlice; rw [hsin]
lemma lg_Bmeas (l p : ℕ) : MeasurableSet (lgBset l p) :=
  isClosed_le (by unfold lgQ; fun_prop) continuous_const |>.measurableSet

lemma lg_sin_nn : ∀ q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)),
    0 ≤ Real.sin (2 * q.1) := fun q hq =>
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1.1]) (by linarith [hq.1.2])

lemma lg_hopf_vol3 (F : ℝ → ℝ → ℝ → ℂ)
    (hc : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) :
    (∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
      ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re) =
    ∫ q, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3 := by
  have hFi : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re) lgvol3 := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Complex.continuous_re.comp hc)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  unfold lgvol3
  rw [MeasureTheory.integral_prod _ hFi]
  congr 1; funext α
  have hFi2 : MeasureTheory.Integrable (fun p : ℝ × ℝ => Real.sin (2 * α) * (F α p.1 p.2).re)
      ((MeasureTheory.volume.restrict (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((continuous_const.mul (Complex.continuous_re.comp (hc.comp (continuous_const.prodMk continuous_id)))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_prod _ hFi2]
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext β
  rw [← MeasureTheory.integral_const_mul]

lemma lg_vol_unit :
    lgμ * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
      ∫ _β in (-(Real.pi / 2))..(Real.pi / 2), ∫ _γ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 1 := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring]
  have hs : ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) = 1 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α := fun α _ => by
      have h1 := ((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [show 2 * (Real.pi / 2) = Real.pi by ring]; norm_num
  rw [intervalIntegral.integral_mul_const, hs, one_mul]
  unfold lgμ; field_simp [Real.pi_ne_zero]; ring
lemma lg_Ig_vol (l p : ℕ) (hp2 : 2 * p ≤ V l) :
    (hopfInt (lggSlice l p)).re = lgμ * ∫ q, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3 := by
  have h1 : (hopfInt (lggSlice l p)).re = lgμ *
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), (lggSlice l p α β γ).re :=
    p3_hhalf (lggSlice l p) (lg_cont_gSlice l p)
      (fun α β γ => by unfold lggSlice; simp [su2_periodic_beta, (lg_per_f α β γ _).1])
      (fun α β γ => by unfold lggSlice; simp [su2_periodic_gamma, (lg_per_f α β γ _).2])
      (lg_shift_g hp2)
  rw [h1]; congr 1; exact lg_hopf_vol3 (lggSlice l p) (lg_cont_gSlice l p)

lemma lg_Ih_vol (l p : ℕ) (hp2 : 2 * p ≤ V l) (k : ZMod (l + 3)) :
    (hopfInt (fun α β γ => lghSlice l p α β γ k)).re =
      lgμ * ∫ q, Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re ∂lgvol3 := by
  have h1 : (hopfInt (fun α β γ => lghSlice l p α β γ k)).re = lgμ *
      ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), (lghSlice l p α β γ k).re :=
    p3_hhalf (fun α β γ => lghSlice l p α β γ k) (lg_cont_hSlice l p k)
      (fun α β γ => by unfold lghSlice; simp [su2_periodic_beta, (lg_per_f α β γ _).1])
      (fun α β γ => by unfold lghSlice; simp [su2_periodic_gamma, (lg_per_f α β γ _).2])
      (lg_shift_h hp2 k)
  rw [h1]; congr 1; exact lg_hopf_vol3 (fun α β γ => lghSlice l p α β γ k) (lg_cont_hSlice l p k)

lemma lg_g_int (l p : ℕ) :
    MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re) lgvol3 := by
  unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
    (Complex.continuous_re.comp (lg_cont_gSlice l p))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

lemma lg_h_int (l p : ℕ) (k : ZMod (l + 3)) :
    MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re) lgvol3 := by
  unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
    (Complex.continuous_re.comp (lg_cont_hSlice l p k))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

lemma lg_sin_int :
    MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1)) lgvol3 := by
  unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  exact ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

lemma lg_sin_vol : lgμ * ∫ q, Real.sin (2 * q.1) ∂lgvol3 = 1 := by
  have := lg_hopf_vol3 (fun _ _ _ => (1 : ℂ)) continuous_const
  simp only [Complex.one_re, mul_one] at this
  rw [← this]; exact lg_vol_unit

lemma lg_box_ae :
    ∀ᵐ q ∂lgvol3, q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
  unfold lgvol3
  exact (MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (MeasureTheory.ae_restrict_mem measurableSet_Ioc)).and
    ((MeasureTheory.Measure.quasiMeasurePreserving_fst.comp MeasureTheory.Measure.quasiMeasurePreserving_snd).ae (MeasureTheory.ae_restrict_mem measurableSet_Ioc) |>.and
      ((MeasureTheory.Measure.quasiMeasurePreserving_snd.comp MeasureTheory.Measure.quasiMeasurePreserving_snd).ae (MeasureTheory.ae_restrict_mem measurableSet_Ioc)))

lemma lg_tail_bound (l p : ℕ) (F : ℝ → ℝ → ℝ → ℂ)
    (hF : ∀ α β γ, ‖F α β γ‖ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p α β))
    (hc : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) :
    lgμ * |∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3| ≤ lgtailB l := by
  have hμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have hBmeas := lg_Bmeas l p
  have hsin_int := lg_sin_int
  have hsin_vol := lg_sin_vol
  have hbox_ae := lg_box_ae
  have hsin_nn := lg_sin_nn
  have hFi : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re) lgvol3 := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Complex.continuous_re.comp hc)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have h1 : |∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3| ≤
      ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * lgtailB l ∂lgvol3 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3‖
        ≤ ∫ q in (lgBset l p)ᶜ, ‖Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re‖ ∂lgvol3 :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * lgtailB l ∂lgvol3 := by
            refine MeasureTheory.integral_mono_ae hFi.norm.integrableOn
              (hsin_int.mul_const (lgtailB l)).integrableOn ?_
            filter_upwards [MeasureTheory.ae_restrict_of_ae hbox_ae,
              MeasureTheory.ae_restrict_mem hBmeas.compl] with q hbox hnot
            have hQgt : lgδ l < lgQ l p q.1 q.2.1 := lt_of_not_ge hnot
            have hsn : 0 ≤ Real.sin (2 * q.1) := hsin_nn q hbox
            rw [norm_mul, Real.norm_of_nonneg hsn, Real.norm_eq_abs]
            apply mul_le_mul_of_nonneg_left _ hsn
            calc |(F q.1 q.2.1 q.2.2).re| ≤ ‖F q.1 q.2.1 q.2.2‖ := Complex.abs_re_le_norm _
              _ ≤ Real.exp (-(V l : ℝ) / 8 * lgQ l p q.1 q.2.1) := hF _ _ _
              _ ≤ lgtailB l := Real.exp_le_exp.mpr (by
                  have heq : -(V l : ℝ) / 8 * lgδ l = -Real.sqrt (R l) / 8 := by unfold lgδ; field_simp
                  have hmul : -(V l : ℝ) / 8 * lgQ l p q.1 q.2.1 ≤ -(V l : ℝ) / 8 * lgδ l :=
                    mul_le_mul_of_nonpos_left hQgt.le (by linarith [V_real_pos l])
                  linarith)
  have h2 : ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * lgtailB l ∂lgvol3 ≤ (∫ q, Real.sin (2 * q.1) ∂lgvol3) * lgtailB l := by
    rw [MeasureTheory.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact MeasureTheory.setIntegral_le_integral hsin_int (by filter_upwards [hbox_ae] with q hq; exact hsin_nn q hq)
  calc lgμ * |∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3|
      ≤ lgμ * ((∫ q, Real.sin (2 * q.1) ∂lgvol3) * lgtailB l) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) hμ_pos.le
    _ = (lgμ * ∫ q, Real.sin (2 * q.1) ∂lgvol3) * lgtailB l := by ring
    _ = lgtailB l := by rw [hsin_vol, one_mul]

private lemma lg_B0_eval {l : ℕ} (hl : 10 ^ 9 ≤ l) :
    let α₀ : ℝ := Real.arcsin (1 / Real.sqrt (V l))
    let β₀ : ℝ := 1 / Real.sqrt (V l)
    let B0 : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 α₀ ×ˢ (Set.Ioc 0 β₀ ×ˢ Set.Ioc 0 (2 * Real.pi))
    ∫ q in B0, Real.sin (2 * q.1) * (1 / 120 : ℝ) ∂lgvol3 =
      (1 / (V l : ℝ)) * (1 / Real.sqrt (V l)) * (2 * Real.pi) * (1 / 120) := by
  intro α₀ β₀ B0
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hinvV_le : 1 / Real.sqrt (V l) ≤ 1 / 2 := by
    have hV4 : (4 : ℝ) ≤ V l := by exact_mod_cast (by have := V_ge_27 l; omega : 4 ≤ V l)
    have hsq : 2 ≤ Real.sqrt (V l) := by
      have := Real.sq_sqrt hVpos.le; nlinarith [Real.sqrt_nonneg (V l)]
    exact one_div_le_one_div_of_le (by norm_num) hsq
  have hα₀_nn : 0 ≤ α₀ := Real.arcsin_nonneg.mpr (by positivity)
  have hα₀_le : α₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hβ₀_nn : 0 ≤ β₀ := by positivity
  have hβ₀_le : β₀ ≤ Real.pi / 2 := by linarith only [hinvV_le, Real.pi_gt_three]
  have hrestr : lgvol3.restrict B0 =
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) α₀)).prod
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) β₀)).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    unfold lgvol3; dsimp only [B0]
    have hm : MeasurableSet (Set.Ioc (0 : ℝ) α₀ ×ˢ (Set.Ioc (0 : ℝ) β₀ ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
    have hsub : Set.Ioc (0 : ℝ) α₀ ×ˢ (Set.Ioc (0 : ℝ) β₀ ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) ⊆
        Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
      Set.prod_mono (Set.Ioc_subset_Ioc_right hα₀_le)
        (Set.prod_mono (Set.Ioc_subset_Ioc (by linarith only [Real.pi_pos]) hβ₀_le) subset_rfl)
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub,
      MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
  have hB0_i1 : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (1 / 120 : ℝ)) (lgvol3.restrict B0) :=
    (lg_sin_int.mul_const (1 / 120 : ℝ)).integrableOn
  have hB0_i2 : ∀ α : ℝ, MeasureTheory.Integrable (fun p : ℝ × ℝ => Real.sin (2 * α) * (1 / 120 : ℝ))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) β₀)).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    intro α; rw [MeasureTheory.Measure.prod_restrict]
    exact (continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [hrestr, MeasureTheory.integral_prod _ (hrestr ▸ hB0_i1)]
  have hsα : ∫ α in Set.Ioc (0 : ℝ) α₀, Real.sin (2 * α) = 1 / (V l : ℝ) := by
    rw [← intervalIntegral.integral_of_le hα₀_nn]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) α₀,
        HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α := fun α _ => by
      have h1 := ((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [Real.cos_two_mul, mul_zero, Real.cos_zero]
    have hsinα : Real.sin α₀ = 1 / Real.sqrt (V l) :=
      Real.sin_arcsin (by linarith only [show 0 ≤ 1 / Real.sqrt (V l) by positivity]) (by linarith only [hinvV_le])
    have hsq : Real.sin α₀ ^ 2 = 1 / (V l : ℝ) := by
      rw [hsinα, div_pow, one_pow, Real.sq_sqrt hVpos.le]
    nlinarith [Real.sin_sq_add_cos_sq α₀]
  rw [show (∫ α in Set.Ioc (0 : ℝ) α₀, ∫ p, Real.sin (2 * α) * (1 / 120 : ℝ)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) β₀)).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) =
      ∫ α in Set.Ioc (0 : ℝ) α₀, Real.sin (2 * α) * (β₀ * (2 * Real.pi) * (1 / 120)) by
    congr 1; funext α
    rw [MeasureTheory.integral_prod _ (hB0_i2 α)]
    simp only [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith only [Real.pi_pos] : 0 ≤ 2 * Real.pi),
      ENNReal.toReal_ofReal (by linarith only [hβ₀_nn] : 0 ≤ β₀), sub_zero, smul_eq_mul]
    ring]
  rw [MeasureTheory.integral_mul_const, hsα]; ring

private lemma lg_lb_coef (l : ℕ) :
    (1 / 1000 : ℝ) * (1 / (R l ^ 4 * Real.sqrt (R l))) ≤
      lgμ * ((1 / (V l : ℝ)) * (1 / Real.sqrt (V l)) * (2 * Real.pi) * (1 / 120)) := by
  have hRpos : 0 < R l := R_pos l
  have hVeq : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hVsqrt : (V l : ℝ) * Real.sqrt (V l) = R l ^ 4 * Real.sqrt (R l) := by
    rw [hVeq, show R l ^ 3 = R l ^ 2 * R l by ring, Real.sqrt_mul (sq_nonneg (R l)),
      Real.sqrt_sq hRpos.le]; ring
  have hcoef : lgμ * ((1 / (V l : ℝ)) * (1 / Real.sqrt (V l)) * (2 * Real.pi) * (1 / 120)) =
      (1 / (120 * Real.pi)) * (1 / (R l ^ 4 * Real.sqrt (R l))) := by
    unfold lgμ; rw [← hVsqrt]; field_simp [Real.pi_ne_zero]; ring
  rw [hcoef]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (mul_pos (by norm_num) Real.pi_pos) (by linarith only [Real.pi_lt_d2]))
    (div_nonneg zero_le_one (mul_nonneg (pow_nonneg hRpos.le 4) (Real.sqrt_nonneg _)))

lemma lg_IgB_lo {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (hplarge : (l + 3) ^ 11 < p ^ 4) :
    (1 / 1000) * (1 / (R l ^ 4 * Real.sqrt (R l))) ≤ lgμ * lgIgB l p := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVeq : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  obtain ⟨_, hVM, _, _, _, _, hsθ_sq_le_one, _, _, _, _, _, _, _, _, _⟩ := lg_params hl hp1 hp2
  have hμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have hBmeas := lg_Bmeas l p
  have hsin_int := lg_sin_int
  have hg_int := lg_g_int l p
  have hbox_ae := lg_box_ae
  have hsin_nn := lg_sin_nn
  have hf_norm_sq := @lg_hf_norm_sq l p
  have hB_bounds := @lg_B_bounds l p hl hp1 hp2 hplarge
  set α₀ : ℝ := Real.arcsin (1 / Real.sqrt (V l))
  set β₀ : ℝ := 1 / Real.sqrt (V l)
  have hinvV_le : 1 / Real.sqrt (V l) ≤ 1 / 2 := by
    have hV4 : (4 : ℝ) ≤ V l := by exact_mod_cast (by have := V_ge_27 l; omega : 4 ≤ V l)
    have hsq : 2 ≤ Real.sqrt (V l) := by
      have := Real.sq_sqrt hVpos.le; nlinarith [Real.sqrt_nonneg (V l)]
    exact one_div_le_one_div_of_le (by norm_num) hsq
  have hα₀_nn : 0 ≤ α₀ := Real.arcsin_nonneg.mpr (by positivity)
  have hα₀_le : α₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hβ₀_nn : 0 ≤ β₀ := by positivity
  have hβ₀_le : β₀ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  let B0 : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 α₀ ×ˢ (Set.Ioc 0 β₀ ×ˢ Set.Ioc 0 (2 * Real.pi))
  have hB0_val : ∀ q ∈ B0, q ∈ lgBset l p ∧ (1 / 120 : ℝ) ≤ (lggSlice l p q.1 q.2.1 q.2.2).re := by
    rintro ⟨α, β, γ⟩ ⟨hα, hβ, _⟩
    have hα' : α ∈ Set.Icc 0 α₀ := Set.Ioc_subset_Icc_self hα
    have hβ' : β ∈ Set.Icc 0 β₀ := Set.Ioc_subset_Icc_self hβ
    have hsin_le : Real.sin α ≤ 1 / Real.sqrt (V l) := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hα'.1]) hα₀_le hα'.2
      rwa [Real.sin_arcsin (by linarith [show 0 ≤ 1 / Real.sqrt (V l) by positivity]) (by linarith)] at this
    have hr_sq : Real.sin α ^ 2 ≤ 1 / (V l : ℝ) := by
      have := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hα'.1 (by linarith [hα'.2, hα₀_le, Real.pi_pos])) hsin_le 2
      rwa [div_pow, one_pow, Real.sq_sqrt hVpos.le] at this
    have hx3_sq : (Real.cos α * Real.sin β) ^ 2 ≤ 1 / (V l : ℝ) := by
      have h1 : |Real.cos α * Real.sin β| ≤ β := by
        calc |Real.cos α * Real.sin β| = |Real.cos α| * |Real.sin β| := abs_mul _ _
          _ ≤ 1 * |β| := mul_le_mul (Real.abs_cos_le_one α) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
          _ = β := by rw [one_mul, abs_of_nonneg hβ'.1]
      have := pow_le_pow_left₀ (abs_nonneg _) (le_trans h1 hβ'.2) 2
      rw [sq_abs] at this
      rwa [div_pow, one_pow, Real.sq_sqrt hVpos.le] at this
    have hQ_le : lgQ l p α β ≤ lgδ l := by
      have hsqrtR2 : 2 ≤ Real.sqrt (R l) := by
        have := Real.sq_sqrt hRpos.le; nlinarith [Real.sqrt_nonneg (R l)]
      calc lgQ l p α β ≤ 1 * (1 / (V l : ℝ)) + 1 / (V l : ℝ) := by
            unfold lgQ; linarith [mul_le_mul hsθ_sq_le_one hx3_sq (sq_nonneg _) zero_le_one]
        _ = 2 / (V l : ℝ) := by ring
        _ ≤ lgδ l := by unfold lgδ; exact div_le_div_of_nonneg_right hsqrtR2 hVpos.le
    refine ⟨hQ_le, ?_⟩
    have hg_re := (hB_bounds α ⟨hα'.1, le_trans hα'.2 hα₀_le⟩ β ⟨by linarith [hβ'.1, Real.pi_pos], le_trans hβ'.2 hβ₀_le⟩ γ hQ_le).1
    have h1m : Real.exp (-4 / (V l : ℝ)) ≤ 1 - 2 / (V l : ℝ) := by
      have hV4 : (4 : ℝ) ≤ V l := by exact_mod_cast (by have := V_ge_27 l; omega : 4 ≤ V l)
      have h2V : 2 / (V l : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hVpos]; linarith
      have h := Real.add_one_le_exp (4 / (V l : ℝ))
      have hinv : (1 + 4 / (V l : ℝ))⁻¹ ≤ 1 - 2 / (V l : ℝ) := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        have h4V : 4 / (V l : ℝ) = 2 * (2 / (V l : ℝ)) := by ring
        rw [h4V]; nlinarith [h2V, show 0 ≤ 2 / (V l : ℝ) by positivity]
      calc Real.exp (-4 / (V l : ℝ)) = (Real.exp (4 / (V l : ℝ)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (1 + 4 / (V l : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ ≤ 1 - 2 / (V l : ℝ) := hinv
    have h12V : 2 / (V l : ℝ) = 2 * (1 / (V l : ℝ)) := by ring
    have ha_lb : 1 - 2 / (V l : ℝ) ≤ ‖star (su2 α β γ 0 0)‖ ^ 2 := by
      have hnorm : ‖star (su2 α β γ 0 0)‖ ^ 2 = 1 - Real.sin α ^ 2 := by
        simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, star_mul', norm_mul,
          Complex.star_def, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
        linarith [Real.cos_sq_add_sin_sq α]
      rw [hnorm]; linarith [hr_sq, h12V, show 0 ≤ 1 / (V l : ℝ) by positivity]
    have hf_lb : ∀ k, 1 - 2 / (V l : ℝ) ≤ ‖lgfSlice l p α β γ k‖ ^ 2 := fun k => by
      rw [hf_norm_sq]
      have hcs : (Real.cos α * Real.cos β) ^ 2 = 1 - Real.sin α ^ 2 - (Real.cos α * Real.sin β) ^ 2 := by
        have ha1 := Real.cos_sq_add_sin_sq α
        have hb1 := Real.cos_sq_add_sin_sq β
        linear_combination (Real.cos α ^ 2) * hb1 + ha1
      have hsq := sq_nonneg (lgcθ l p * Real.cos α * Real.sin β + lgsθ l p * Real.sin α * Real.sin (γ - 2 * Real.pi * (k.val : ℝ) / R l))
      linarith [hcs, hr_sq, hx3_sq, h12V, hsq]
    have hgn_sq : Real.exp (-8) ≤ ‖lggSlice l p α β γ‖ ^ 2 := by
      have hpos_m : 0 ≤ 1 - 2 / (V l : ℝ) := le_trans (Real.exp_pos _).le h1m
      have hle_m : 1 - 2 / (V l : ℝ) ≤ 1 := by linarith [show 0 ≤ 2 / (V l : ℝ) by positivity]
      unfold lggSlice; rw [norm_mul, norm_pow, norm_prod, mul_pow, ← pow_mul, ← Finset.prod_pow]
      have hprod_lb : (1 - 2 / (V l : ℝ)) ^ (V l) ≤ ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k ^ lgM l‖) ^ 2 := by
        calc (1 - 2 / (V l : ℝ)) ^ (V l)
            = ∏ _k : ZMod (l + 3), (1 - 2 / (V l : ℝ)) ^ lgM l := by
                rw [Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul, hVM, mul_comm]
          _ ≤ _ := p3_prod_le_prod _ _ _ (fun _ _ => by positivity) fun k _ => by
                rw [norm_pow, ← pow_mul, mul_comm (lgM l) 2, pow_mul]
                exact pow_le_pow_left₀ hpos_m (hf_lb k) (lgM l)
      have ha_pow : (1 - 2 / (V l : ℝ)) ^ lgS2 l p ≤ (‖star (su2 α β γ 0 0)‖ ^ 2) ^ lgS2 l p :=
        pow_le_pow_left₀ hpos_m ha_lb (lgS2 l p)
      calc Real.exp (-8) = (Real.exp (-4 / (V l : ℝ))) ^ (2 * V l) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
        _ ≤ (1 - 2 / (V l : ℝ)) ^ (2 * V l) := pow_le_pow_left₀ (Real.exp_pos _).le h1m (2 * V l)
        _ ≤ (1 - 2 / (V l : ℝ)) ^ (lgS2 l p + V l) :=
            pow_le_pow_of_le_one hpos_m hle_m (by have : lgS2 l p ≤ V l := Nat.sub_le _ _; omega)
        _ = (1 - 2 / (V l : ℝ)) ^ lgS2 l p * (1 - 2 / (V l : ℝ)) ^ (V l) := pow_add _ _ _
        _ ≤ (‖star (su2 α β γ 0 0)‖ ^ 2) ^ lgS2 l p * ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k ^ lgM l‖) ^ 2 :=
            mul_le_mul ha_pow hprod_lb (by positivity) (by positivity)
        _ = ‖star (su2 α β γ 0 0)‖ ^ (lgS2 l p * 2) * ∏ k : ZMod (l + 3), (‖lgfSlice l p α β γ k ^ lgM l‖) ^ 2 := by
            rw [← pow_mul, mul_comm 2 (lgS2 l p)]
    have hexp8 : (1 / 60 : ℝ) ^ 2 ≤ Real.exp (-8) := by
      have h1 : Real.exp 4 ≤ 60 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
          _ ≤ 60 := by norm_num
      have hsq : Real.exp (-8) = (Real.exp (-4)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      exact pow_le_pow_left₀ (by norm_num) (by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 4) h1) 2
    have hgn_lb : 1 / 60 ≤ ‖lggSlice l p α β γ‖ :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) (le_trans hexp8 hgn_sq)
    linarith [hg_re, hgn_lb]
  have hB0_sub : B0 ⊆ lgBset l p := fun q hq => (hB0_val q hq).1
  have hB0_int : ∫ q in B0, Real.sin (2 * q.1) * (1 / 120 : ℝ) ∂lgvol3 ≤ lgIgB l p := by
    have h1 : ∫ q in B0, Real.sin (2 * q.1) * (1 / 120 : ℝ) ∂lgvol3 ≤
        ∫ q in B0, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3 := by
      have hB0m : MeasurableSet B0 := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
      exact MeasureTheory.setIntegral_mono_on (hsin_int.mul_const (1 / 120 : ℝ)).integrableOn
        hg_int.integrableOn hB0m fun q hq =>
          mul_le_mul_of_nonneg_left (hB0_val q hq).2 (Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith only [hq.1.1]) (by linarith only [hq.1.2, hα₀_le, Real.pi_pos]))
    have h2 : ∫ q in B0, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3 ≤ lgIgB l p := by
      refine MeasureTheory.setIntegral_mono_set hg_int.integrableOn ?_ (Filter.Eventually.of_forall hB0_sub)
      filter_upwards [MeasureTheory.ae_restrict_of_ae hbox_ae,
        MeasureTheory.ae_restrict_mem hBmeas] with q hbox hq
      have hre := (hB_bounds q.1 (Set.Ioc_subset_Icc_self hbox.1) q.2.1 (Set.Ioc_subset_Icc_self hbox.2.1) q.2.2 hq).1
      exact mul_nonneg (hsin_nn q hbox) (by linarith [norm_nonneg (lggSlice l p q.1 q.2.1 q.2.2)])
    exact le_trans h1 h2
  have hlb_coef := lg_lb_coef l
  rw [← lg_B0_eval hl] at hlb_coef
  exact le_trans hlb_coef (mul_le_mul_of_nonneg_left hB0_int hμ_pos.le)

end FerroSpinGap
