import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV2SphericalPeterssonSemisimplicity : (by
  classical
  exact
    ∀ (G V W k I : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : k ≃+* ℂ) (e : W → V) (ρ : Representation ℂ G V)
      (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (b : G →* ℂˣ)
      (K : Subgroup G) (g : I → G) (d : I → I) (n : I → ℕ)
      (r : ∀ i, Fin (n i) → G) (A : I → Module.End k W),
      Function.Injective e → (∀ x y, e (x+y) = e x + e y) →
      (∀ a : k, ∀ x, e (a • x) = σ a • e x) →
      (∀ x, x ≠ 0 → 0 < (P x x).re) →
      (∀ x y, P x y = star (P y x)) →
      (∀ h x y, P (ρ h x) (ρ h y) = ((‖(b h : ℂ)‖ ^ 2 : ℝ) : ℂ) * P x y) →
      (∀ h ∈ K, ‖(b h : ℂ)‖ = 1) →
      (∀ h ∈ K, ∀ x, ρ h (e x) = e x) →
      (∀ i, g (d i) = (g i)⁻¹) →
      (∀ i, 0 < n i) →
      (∀ i j, ∃ u ∈ K, ∃ v ∈ K, r i j = u * g i * v) →
      (∀ i x, e (A i x) = ∑ j, ρ (r i j) (e x)) →
      (∀ i j, Commute (A i) (A j)) →
      (∀ i x y, (n (d i) : ℂ) * P (e (A i x)) (e y) =
        (n i : ℂ) * ((‖(b (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) * P (e x) (e (A (d i) y))) ∧
      (∀ i, (A i).IsSemisimple) ∧
      ∀ (s : Finset I) (a : I → k), (∑ i ∈ s, a i • A i).IsSemisimple) := by
  classical
  intro G V W k I _ _ _ _ _ _ _ σ e ρ P b K g d n r A inj ea es pos herm sim kn fix gd np rr acts comm
  have ez : e 0 = 0 := by simpa using es 0 (0 : W)
  have eval (i : I) (x y : W) :
      P (e (A i x)) (e y) = (n i : ℂ) * P (ρ (g i) (e x)) (e y) := by
    rw [acts,map_sum,LinearMap.sum_apply]
    have eq (j : Fin (n i)) : P (ρ (r i j) (e x)) (e y) = P (ρ (g i) (e x)) (e y) := by
      obtain ⟨u,hu,v,hv,he⟩ := rr i j
      rw [he,map_mul,map_mul,Module.End.mul_apply,fix v hv,Module.End.mul_apply]
      simpa only [fix u hu,kn u hu,one_pow,Complex.ofReal_one,one_mul] using
        sim u (ρ (g i) (e x)) (e y)
    simp [eq]
  have pair (i : I) (x y : W) :
      (n (d i) : ℂ) * P (e (A i x)) (e y) =
      (n i : ℂ) * ((‖(b (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) * P (e x) (e (A (d i) y)) := by
    have ep : P (e x) (e (A (d i) y)) = (n (d i) : ℂ) * P (e x) (ρ ((g i)⁻¹) (e y)) := by
      rw [herm,eval,gd,herm (e x) (ρ ((g i)⁻¹) (e y))]
      simp [star_mul,mul_comm]
    have ew := sim (g i) (e x) (ρ ((g i)⁻¹) (e y))
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at ew
    rw [eval,ep,ew]
    ring
  refine ⟨pair,?_⟩
  letI : CharZero k := charZero_of_inj_zero (fun t ht => by
    have hh := congrArg σ ht
    simpa using hh)
  let B := Algebra.adjoin k (Set.range A)
  have am (i : I) : A i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  have adj (T : Module.End k W) (ht : T ∈ B) :
      ∃ U ∈ B, ∀ x y, P (e (T x)) (e y) = P (e x) (e (U y)) := by
    change T ∈ Algebra.adjoin k (Set.range A) at ht
    induction ht using Algebra.adjoin_induction with
    | mem T h =>
      obtain ⟨i,rfl⟩ := h
      let q := (n i : ℂ) * ((‖(b (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) / (n (d i) : ℂ)
      refine ⟨σ.symm q • A (d i),B.smul_mem (am _) _,?_⟩
      intro x y
      rw [LinearMap.smul_apply,es,σ.apply_symm_apply,map_smul,smul_eq_mul]
      have ne : (n (d i) : ℂ) ≠ 0 := by exact_mod_cast (np _).ne'
      dsimp [q]
      rw [div_mul_eq_mul_div,eq_div_iff ne,mul_comm _ (n (d i) : ℂ)]
      exact pair i x y
    | algebraMap a =>
      refine ⟨algebraMap k (Module.End k W) (σ.symm (star (σ a))),B.algebraMap_mem _,?_⟩
      intro x y
      simp only [Module.algebraMap_end_apply,es,σ.apply_symm_apply,map_smulₛₗ,
        RingHom.id_apply,starRingEnd_apply,LinearMap.smul_apply,map_smul,smul_eq_mul]
    | add T R _ _ ht hr =>
      obtain ⟨U,hu,h⟩ := ht
      obtain ⟨S,hs,j⟩ := hr
      exact ⟨U+S,B.add_mem hu hs,fun x y => by
        simp only [LinearMap.add_apply,ea,map_add,h,j]⟩
    | mul T R _ _ ht hr =>
      obtain ⟨U,hu,h⟩ := ht
      obtain ⟨S,hs,j⟩ := hr
      exact ⟨S*U,B.mul_mem hs hu,fun x y => by rw [Module.End.mul_apply,h,j,Module.End.mul_apply]⟩
  have definite (x : W) (hx : P (e x) (e x) = 0) : x = 0 := by
    by_contra hn
    have hp := pos (e x) (fun hz => hn (inj (hz.trans ez.symm)))
    simp [hx] at hp
  have sem (T : Module.End k W) (ht : T ∈ B) : T.IsSemisimple := by
    obtain ⟨N,hN,S,_,nil,ss,eq⟩ := T.exists_isNilpotent_isSemisimple
    have hn : N ∈ B := Algebra.adjoin_le (S := B) (Set.singleton_subset_iff.mpr ht) hN
    obtain ⟨U,hu,ha⟩ := adj N hn
    have hnu : Commute N U := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hu
      rintro _ ⟨i,rfl⟩
      apply Commute.symm
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hn
      rintro _ ⟨j,rfl⟩
      exact comm i j
    have kn (x : W) (hx : N x = 0) : U x = 0 := by
      apply definite
      rw [← ha,← Module.End.mul_apply,hnu.eq,Module.End.mul_apply,hx,map_zero,ez,map_zero]
      rfl
    have drop (x : W) (hx : N (N x) = 0) : N x = 0 := by
      apply definite
      rw [ha,kn _ hx,ez,map_zero]
    obtain ⟨m,hm⟩ := nil
    have kill (t : ℕ) (x : W) (h : (N ^ t) x = 0) : N x = 0 := by
      induction t generalizing x with
      | zero => simp at h; simp [h]
      | succ t ih =>
        rw [pow_succ,Module.End.mul_apply] at h
        exact drop x (ih _ h)
    have h0 : N = 0 := LinearMap.ext (fun x => kill m x (by rw [hm];rfl))
    rw [eq,h0,zero_add]
    exact ss
  exact ⟨fun i => sem _ (am i),fun s a => sem _ (B.sum_mem fun i _ => B.smul_mem (am i) _)⟩
