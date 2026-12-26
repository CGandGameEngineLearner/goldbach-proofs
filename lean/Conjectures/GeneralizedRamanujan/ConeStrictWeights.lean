import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeStrictWeights : (by
  classical
  exact ∀ (d : ℕ) (T : Fin d → Module.End ℂ ((Fin d → ℕ) → ℂ)), (∀ i f x, T i f x=f (x+Pi.single i 1)) → ∀ (s : Finset (Fin d → ℂ)) (v : (Fin d → ℂ) → (Fin d → ℕ) → ℂ), (∀ z ∈ s, ∀ i, ∃ k : ℕ, ((T i-z i • 1)^k) (v z)=0) → Summable (fun x => ‖∑ z ∈ s, v z x‖^2) → ∀ z ∈ s, v z ≠ 0 → ∀ i, ‖z i‖ < 1) := by
  classical
  -- Separate one joint weight modulo a stable space by annihilating the others.
  have separate (V : Type) [AddCommGroup V] [Module ℂ V] (I J : Type)
      (T : I → Module.End ℂ V) (a : J → I → ℂ)
      (hc : ∀ i j, Commute (T i) (T j))
      (ha : ∀ x y, x ≠ y → ∃ i, a x i ≠ a y i)
      (U : Submodule ℂ V) (hu : ∀ i, ∀ x ∈ U, T i x ∈ U)
      (s : Finset J) (v : J → V)
      (he : ∀ y ∈ s, ∀ i, ∃ k : ℕ, ((T i - a y i • 1)^k) (v y) = 0)
      (hs : (∑ y ∈ s, v y) ∈ U) (z : J) (hz : z ∈ s) : v z ∈ U := by
    let D := fun (i : I) (b : ℂ) => T i - b • (1 : Module.End ℂ V)
    have cd (i j : I) (x y : ℂ) : Commute (D i x) (D j y) := by
      unfold D Commute SemiconjBy
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, (hc i j).eq]
      simp only [smul_sub, smul_smul]
      rw [mul_comm x y]
      abel
    have keep (i : I) (b : ℂ) (x : V) (hx : x ∈ U) : D i b x ∈ U :=
      U.sub_mem (hu i x hx) (U.smul_mem b hx)
    have undo (i : I) (b c : ℂ) (hbc : b ≠ c) (m k : ℕ) (x : V)
        (hk : (D i b ^ k) x = 0) (hm : (D i c ^ m) x ∈ U) : x ∈ U := by
      induction m generalizing x with
      | zero => simpa using hm
      | succ m ih =>
        rw [pow_succ, mul_apply_eq_comp] at hm
        have hk' : (D i b ^ k) (D i c x) = 0 := by
          change (D i b ^ k * D i c) x = 0
          rw [((cd i i b c).pow_left k).eq, mul_apply_eq_comp, hk, map_zero]
        have hx := ih _ hk' hm
        clear hm hk' ih
        induction k generalizing x with
        | zero =>
          rw [pow_zero, one_apply_eq_self] at hk
          rw [hk]
          exact U.zero_mem
        | succ k ih =>
          rw [pow_succ, mul_apply_eq_comp] at hk
          have hdb : D i b x ∈ U := by
            apply ih _ hk
            change (D i c * D i b) x ∈ U
            rw [(cd i i c b).eq, mul_apply_eq_comp]
            exact keep i b _ hx
          have eq : D i c x - D i b x = (b-c) • x := by
            simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
            abel
          have hsub := U.sub_mem hx hdb
          rw [eq] at hsub
          simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hbc)] using U.smul_mem (b-c)⁻¹ hsub
    suffices aux : ∀ t : Finset J, z ∉ t → t ⊆ s → ∀ w : J → V,
        (∀ y ∈ s, ∀ i, ∃ k : ℕ, (D i (a y i)^k) (w y) = 0) →
        (w z + ∑ y ∈ t, w y) ∈ U → w z ∈ U by
      apply aux (s.erase z) (Finset.notMem_erase _ _) (Finset.erase_subset _ _) v he
      rwa [Finset.add_sum_erase _ _ hz]
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _ w _ hw
      simpa using hw
    | @insert y t hy ih =>
      intro hz' hsub w hw hsum
      have hne : z ≠ y := fun h => hz' (Finset.mem_insert.mpr (.inl h))
      have hzt : z ∉ t := fun h => hz' (Finset.mem_insert.mpr (.inr h))
      obtain ⟨i,hi⟩ := ha z y hne
      obtain ⟨m,hm⟩ := hw y (hsub (Finset.mem_insert_self _ _)) i
      obtain ⟨k,hk⟩ := hw z hz i
      let A := D i (a y i)^m
      refine undo i _ _ hi m k _ hk ?_
      apply ih hzt (Finset.Subset.trans (Finset.subset_insert _ _) hsub) (fun r => A (w r))
      · intro r hr j
        obtain ⟨l,hl⟩ := hw r hr j
        refine ⟨l,?_⟩
        change (D j (a r j)^l * D i (a y i)^m) (w r) = 0
        rw [(((cd j i _ _).pow_left l).pow_right m).eq,mul_apply_eq_comp,hl,map_zero]
      · have hA (n : ℕ) : (D i (a y i)^n) (w z + ∑ r ∈ insert y t, w r) ∈ U := by
          induction n with
          | zero => simpa using hsum
          | succ n h =>
            rw [pow_succ',mul_apply_eq_comp]
            exact keep _ _ _ h
        have h := hA m
        rw [Finset.sum_insert hy, map_add, map_add, hm, zero_add, map_sum] at h
        exact h
  -- Fix a direction and use the subspace of functions vanishing on every ray in it.
  intro d T hT s v he hs z hz hn i
  let R := fun (x : Fin d → ℕ) (n : ℕ) => x + Pi.single i n
  let U : Submodule ℂ ((Fin d → ℕ) → ℂ) := Submodule.ofLinearComb
    { f | ∀ x, Filter.Tendsto (fun n => f (R x n)) Filter.atTop (nhds 0) }
    (by
      refine ⟨0, ?_⟩
      intro x
      change Filter.Tendsto (fun _ : ℕ => (0 : ℂ)) Filter.atTop (nhds 0)
      exact tendsto_const_nhds)
    (by
      intro f hf g hg a b x
      change Filter.Tendsto (fun n => a • f (R x n) + b • g (R x n)) Filter.atTop (nhds 0)
      simpa only [smul_zero,zero_add] using ((hf x).const_smul a).add ((hg x).const_smul b))
  have hu (j : Fin d) (f : (Fin d → ℕ) → ℂ) (hf : f ∈ U) : T j f ∈ U := by
    intro x
    change Filter.Tendsto (fun n => T j f (R x n)) Filter.atTop (nhds 0)
    have h : (fun n => T j f (R x n)) = (fun n => f (R (x+Pi.single j 1) n)) := by
      funext n
      rw [hT]
      exact congrArg f (add_right_comm x _ _)
    rw [h]
    exact hf _
  have hsum : (∑ y ∈ s, v y) ∈ U := by
    intro x
    have inj : Function.Injective (R x) := by
      intro a b h
      have heq := congrFun (add_left_cancel h : Pi.single i a = (Pi.single i b : Fin d → ℕ)) i
      simpa using heq
    change Filter.Tendsto (fun n => (∑ y ∈ s, v y) (R x n)) Filter.atTop (nhds 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def,Finset.sum_apply,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (hs.comp_injective inj).tendsto_atTop_zero.sqrt
  have hc (j l : Fin d) : Commute (T j) (T l) := by
    unfold Commute SemiconjBy
    apply LinearMap.ext
    intro f
    funext x
    simp only [mul_apply_eq_comp,hT]
    exact congrArg f (add_right_comm _ _ _)
  have diff (a b : Fin d → ℂ) (h : a ≠ b) : ∃ j, a j ≠ b j := by
    by_contra! e
    exact h (funext e)
  have hv : v z ∈ U := separate _ (Fin d) (Fin d → ℂ) T (fun a => a)
    hc diff U hu s v he hsum z hz
  by_contra! hbad
  apply hn
  obtain ⟨k,hk⟩ := he z hz i
  suffices decay : ∀ (f : (Fin d → ℕ) → ℂ), f ∈ U → ((T i-z i • 1)^k) f=0 → f=0 from decay _ hv hk
  clear hk
  induction k with
  | zero =>
    intro f _ hf
    simpa using hf
  | succ k ih =>
    intro f hf heq
    rw [pow_succ, mul_apply_eq_comp] at heq
    have hstep : (T i-z i • 1) f = 0 := ih _ (U.sub_mem (hu i f hf) (U.smul_mem (z i) hf)) heq
    have e : T i f = z i • f := sub_eq_zero.mp hstep
    funext x
    have hmono : Monotone (fun n => ‖f (R x n)‖) := by
      apply monotone_nat_of_le_succ
      intro n
      change ‖f (R x n)‖ ≤ ‖f (R x (n+1))‖
      have step : R x (n+1) = R x n + Pi.single i 1 := by
        unfold R
        rw [Pi.single_add,add_assoc]
      rw [step,← hT i f (R x n),e,Pi.smul_apply,smul_eq_mul,norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hbad
    have hz0 : ‖f (R x 0)‖ ≤ 0 :=
      ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp (hf x))
        (Filter.Eventually.of_forall fun n => hmono (Nat.zero_le n))
    have hx := norm_eq_zero.mp (le_antisymm hz0 (norm_nonneg _))
    simpa [R] using hx
