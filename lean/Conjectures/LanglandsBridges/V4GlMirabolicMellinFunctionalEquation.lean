import Mathlib
import Conjectures.Liuxiv.MirabolicOppositeGeneration
open Filter Topology 
set_option maxHeartbeats 1900000 in
private theorem mcUniq (a : ℤ → ℂ) (σ : ℤ → ℤ) (hi : Function.Injective σ)
    (b : ℤ) (hb : ∀ z, σ z < b → a z = 0) (P : ℤ →₀ ℂ)
    (r : ℝ) (hr : 0 < r)
    (h : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r →
        HasSum (fun m => a m * t ^ (σ m)) (∑ m ∈ P.support, P m * t ^ (σ m))) :
    ∀ m, a m = P m := by
  classical
  let c : ℤ → ℂ := fun m => a m - P m
  have hh (t : ℂ) (ht : 0 < ‖t‖) (htr : ‖t‖ < r) (s : ℤ) :
      HasSum (fun m => c m * t ^ (σ m - s)) 0 := by
    have hP : HasSum (fun m => P m * t ^ (σ m)) (∑ m ∈ P.support, P m * t ^ (σ m)) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by
        simp [Finsupp.notMem_support_iff.mp hm]
    have hz := ((h t ht htr).sub hP).mul_right (t ^ (-s))
    simpa only [c, sub_eq_add_neg (σ _) s, zpow_add₀ (norm_pos_iff.mp ht),
      sub_mul, mul_assoc, sub_self, zero_mul] using hz
  intro m
  by_contra hne
  obtain ⟨d,hd⟩ := (P.support.finite_toSet.image σ).bddBelow
  obtain ⟨s,⟨i,hci,rfl⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun s => ∃ i, c i ≠ 0 ∧ σ i = s) (by
      refine ⟨min b d, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      by_cases he : σ z < b
      · exact le_trans (min_le_right _ _) (hd ⟨z,Finsupp.mem_support_iff.mpr (by
          simpa [c,hb z he] using hz),rfl⟩)
      exact le_trans (min_le_left _ _) (le_of_not_gt he))
    ⟨σ m,m,sub_ne_zero.mpr hne,rfl⟩
  let u : ℂ := (r / 2 : ℝ)
  have hu : ‖u‖ = r / 2 := by simp [u,abs_of_pos hr]
  have hu' : 0 < ‖u‖ := by rw [hu];linarith
  let F (t : ℂ) (j : ℤ) := c j * t ^ (σ j - σ i)
  have hl : Tendsto (fun t => ∑' j, F t j) (𝓝[≠] (0 : ℂ))
      (𝓝 (∑' j, F 0 j)) := by
    refine tendsto_tsum_of_dominated_convergence
      (hh u hu' (by rw [hu];linarith) (σ i)).summable.norm ?_ ?_
    · intro j
      by_cases h0 : c j = 0
      · simp [F,h0]
      have le := hmin _ ⟨j,h0,rfl⟩
      have hcont : Continuous (fun t => F t j) := by
        simp only [F, show ∀ t : ℂ, t ^ (σ j - σ i) = t ^ (σ j - σ i).toNat from fun t => by rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le)]]
        fun_prop
      exact hcont.continuousAt.continuousWithinAt
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < ‖u‖ from
        continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hu')))] with t ht j
    by_cases h0 : c j = 0
    · simp [F,h0]
    have le := hmin _ ⟨j,h0,rfl⟩
    simp only [F, show ∀ t : ℂ, t ^ (σ j - σ i) = t ^ (σ j - σ i).toNat from fun t => by rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le)],norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le _) (norm_nonneg _)
  have hz : Tendsto (fun t => ∑' j, F t j) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < r from
        continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr)))] with t ht hr'
    exact (hh t (norm_pos_iff.mpr ht) hr' (σ i)).tsum_eq.symm
  have eq := tendsto_nhds_unique hl hz
  rw [tsum_eq_single i] at eq
  · exact hci (by simpa [F] using eq)
  · intro j hj
    simp [F,zero_zpow _ (sub_ne_zero.mpr (hi.ne hj))]
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4GlMirabolicMellinFunctionalEquation : (by
  classical
  exact
    ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] (n : ℕ),
    let G := Matrix.GeneralLinearGroup (Fin n) F
    ∀ (i : Fin n) (π : Representation ℂ G V) (B : Set V)
      (X J : V → Type) (x₀ : ∀ v, X v) (deg : ∀ v, X v → ℤ)
      (shift : ∀ v, X v → (V ≃ₗ[ℂ] V)) (weight : ∀ v, X v → ℂ)
      (tests : ∀ v, J v → X v → ℂ) (e f : V →ₗ[ℂ] ℂ),
    2 ≤ n → Submodule.span ℂ B = ⊤ →
    (∀ g : G, (∀ j, g.val i j = if i = j then 1 else 0) → ∀ v, e (π g v) = e v) →
    (∀ g : G, (∀ j, g.val j i = if j = i then 1 else 0) → ∀ v, f (π g v) = f v) →
    (∀ v ∈ B,
      let d := deg v
      let y := fun x => shift v x v
      let moment := fun (l : V →ₗ[ℂ] ℂ) (j : J v) (m : ℤ) =>
        ∑ᶠ x : X v, if d x = m then weight v x * tests v j x * l (y x) else 0
      shift v (x₀ v) = 1 ∧ d (x₀ v) = 0 ∧ Function.Surjective d ∧ (∀ x, weight v x ≠ 0) ∧
      (∀ m, Set.Finite {x | d x = m ∧ (e (y x) ≠ 0 ∨ f (y x) ≠ 0)}) ∧
      (∃ b : ℤ, (∀ x, d x < b → e (y x) = 0) ∧ (∀ x, -d x < b → f (y x) = 0)) ∧
      (∀ (m : ℤ) (S : Finset (X v)), (∀ x ∈ S, d x = m) → ∀ a : X v → ℂ,
        ∃ c : J v →₀ ℂ, ∀ x ∈ S, (∑ j ∈ c.support, c j * tests v j x) = a x) ∧
      ∀ j : J v, ∃ (P : ℤ →₀ ℂ) (r : ℝ), 0 < r ∧
        ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r →
          HasSum (fun m : ℤ => moment e j m * t ^ m)
            (∑ m ∈ P.support, P m * t ^ m) ∧
          HasSum (fun m : ℤ => moment f j m * t ^ (-m))
            (∑ m ∈ P.support, P m * t ^ (-m))) →
    e = f ∧ ∀ g : G, ∀ v, e (π g v) = e v) := by
  classical
  intro F V _ _ _ n G i π B X J x₀ deg shift weight tests e f hn hB he hf hm
  have ef : e = f := by
    apply LinearMap.ext_on hB
    intro v hv
    specialize hm v hv
    extract_lets d y moment at hm
    obtain ⟨hx,hd,_,hw,hfin,⟨b,hbe,hbf⟩,htest,h⟩ := hm
    have eq (j : J v) : moment e j 0 = moment f j 0 := by
      obtain ⟨P,r,hr,hs⟩ := h j
      have ae (m : ℤ) (hm : m < b) : moment e j m = 0 := by
        unfold moment
        apply finsum_eq_zero_of_forall_eq_zero
        intro x
        split_ifs with h
        · rw [hbe x (h.trans_lt hm),mul_zero]
        · rfl
      have af (m : ℤ) (hm : -m < b) : moment f j m = 0 := by
        unfold moment
        apply finsum_eq_zero_of_forall_eq_zero
        intro x
        split_ifs with h
        · rw [hbf x (by rw [h];exact hm),mul_zero]
        · rfl
      exact (mcUniq _ id Function.injective_id b ae P r hr
        (fun t ht hr' => (hs t ht hr').1) 0).trans
        (mcUniq _ Neg.neg neg_injective b af P r hr (fun t ht hr' => (hs t ht hr').2) 0).symm
    let S := insert (x₀ v) (hfin 0).toFinset
    have hs (x) (hx' : x ∈ S) : d x = 0 := by
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact hd
      exact ((hfin 0).mem_toFinset.mp hx').1
    obtain ⟨c,hc⟩ := htest 0 S hs (fun x => if x = x₀ v then 1 else 0)
    have sm (l : V →ₗ[ℂ] ℂ) (hl : l = e ∨ l = f) :
        ∑ j ∈ c.support, c j * moment l j 0 = weight v (x₀ v) * l v := by
      have me (j : J v) : moment l j 0 =
          ∑ x ∈ S, weight v x * tests v j x * l (y x) := by
        unfold moment
        rw [finsum_eq_sum_of_support_subset _ (s := S)]
        · exact Finset.sum_congr rfl fun x hx => if_pos (hs x hx)
        intro x h
        rw [Function.mem_support] at h
        refine Finset.mem_insert_of_mem ((hfin 0).mem_toFinset.mpr ?_)
        split_ifs at h with h1
        · refine ⟨h1, ?_⟩
          have hn := right_ne_zero_of_mul h
          rcases hl with rfl|rfl
          · exact .inl hn
          · exact .inr hn
        · contradiction
      simp_rw [me,Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ x ∈ S, weight v x * (if x = x₀ v then 1 else 0) * l (y x)
      · apply Finset.sum_congr rfl
        intro x hx'
        rw [← hc x hx',Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp [ite_mul,mul_ite,S,y,hx]
    apply mul_left_cancel₀ (hw (x₀ v))
    rw [← sm e (.inl rfl),← sm f (.inr rfl)]
    simp_rw [eq]
  refine ⟨ef,?_⟩
  rw [← ef] at hf
  intro g v
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ :=
    (Conjectures.Liuxiv.MirabolicOppositeGeneration F n hn i).1 g
  simp only [map_mul, Module.End.mul_apply,he a ha, hf b hb, he c hc, hf d hd]
