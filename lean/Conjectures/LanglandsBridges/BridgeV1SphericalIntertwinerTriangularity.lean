import Mathlib

theorem si_coeff {X : Type} [CommGroup X] (f : MulAut X) (t : MonoidAlgebra ℂ X) (x : X) :
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f.toMonoidHom t).coeff (f x) = t.coeff x := by
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective f.injective t.coeff x

theorem si_sum {X ι : Type} [Fintype ι] (g : ι → X) (c : ι → ℝ) (hc : ∀ a, 0 < c a) (x : X) :
    (∑ a, (MonoidAlgebra.single (g a) (c a : ℂ) : MonoidAlgebra ℂ X)).coeff x ≠ 0 ↔
      ∃ a, g a = x := by
  classical
  let co : MonoidAlgebra ℂ X →+ ℂ :=
    { toFun := fun f => f.coeff x
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have h1 : (∑ a, (MonoidAlgebra.single (g a) (c a : ℂ) : MonoidAlgebra ℂ X)).coeff x =
      ((∑ a, if g a = x then c a else 0 : ℝ) : ℂ) := by
    change co _ = _
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Finsupp.single (g a) (c a : ℂ)) x = _
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [h1, Complex.ofReal_ne_zero]
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨a, by by_contra h2; exact ha (if_neg h2)⟩
  · rintro ⟨a, ha⟩
    refine (Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩).ne'
    · split_ifs
      · exact (hc b).le
      · exact le_rfl
    · rw [if_pos ha]
      exact hc a

theorem Conjectures.LanglandsBridges.BridgeV1SphericalIntertwinerTriangularity : (by
  classical
  exact
    ∀ (G X W I F : Type) [Group G] [CommGroup X] [Group W] [Field F]
      (K B : Subgroup G) (b : G → B) (l : B →* X) (d : B →* ℝ)
      (σ : W →* MulAut X) (ht : X → ℕ) (test : I → X → ℤ)
      (n : G → ℕ) (p : ∀ j, Fin (n j) → G)
      (E : MonoidAlgebra ℂ X →+* F),
    Function.Injective E →
    (∀ x, (b x).val⁻¹ * x ∈ K) →
    (∀ u : B, u.val ∈ K → l u = 1 ∧ d u = 1) →
    (∀ u, 0 < d u) →
    (∀ j, ∀ k ∈ K, ∃ e : Equiv.Perm (Fin (n j)), ∀ a, (p j (e a))⁻¹*k*p j a ∈ K) →
    (∀ j a, ∃ k ∈ K, ∃ h ∈ K, p j a = k*j*h) →
    (∀ j, ∃ a, j⁻¹ * p j a ∈ K) →
    let wt := fun x => l (b x)
    let f := fun x => MonoidAlgebra.single (wt x) (d (b x) : ℂ)
    let P := fun j => ∑ a, f (p j a)
    let twist := fun w => MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom
    (∀ w, ∃ L : (G → F) →ₗ[F] F, L (fun x => E (f x)) ≠ 0 ∧
      ∀ (u : B) (g : G), L (fun x => E (f (x*u.val*g))) =
        E (twist w (f u.val)) * L (fun x => E (f (x*g)))) →
    (∀ w x, ht (σ w x) = ht x) →
    (∀ x y, (∀ w i, test i (σ w x) ≤ test i y) →
      ht x < ht y ∨ ∃ w, x = σ w y) →
    (∀ m, ∃ j, (∃ w, wt j = σ w m) ∧
      ∀ k ∈ K, ∀ i, test i (wt (k*j)) ≤ test i (wt j)) →
    (∀ j x, (∑ a, f (x*p j a)) = f x * P j) ∧
    (∀ j w, twist w (P j) = P j) ∧
    (∀ j x, (P j).coeff x ≠ 0 ↔ ∃ a, wt (p j a) = x) ∧
    (∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m)) := by
  classical
  intro G X W I F _ _ _ _ K B b l d σ ht test n p E hE hb hKl hd hperm hdc hjj wt f P twist hL hht hdom hm
  have key : ∀ (u : B) (x : G), u.val⁻¹ * x ∈ K → l (b x) = l u ∧ d (b x) = d u := by
    intro u x h
    have h1 := K.mul_mem h (K.inv_mem (hb x))
    have h2 : u.val⁻¹ * x * ((b x).val⁻¹ * x)⁻¹ = (u⁻¹ * b x).val := by
      show _ = u.val⁻¹ * (b x).val
      group
    rw [h2] at h1
    obtain ⟨h3, h4⟩ := hKl _ h1
    have h5 : b x = u * (u⁻¹ * b x) := (mul_inv_cancel_left _ _).symm
    constructor
    · rw [h5, map_mul, h3, mul_one]
    · rw [h5, map_mul, h4, mul_one]
  let φ : B → MonoidAlgebra ℂ X := fun u => MonoidAlgebra.single (l u) (d u : ℂ)
  have hfφ : ∀ (u : B) (x : G), u.val⁻¹ * x ∈ K → f x = φ u := by
    intro u x h
    show MonoidAlgebra.single (l (b x)) (d (b x) : ℂ) = MonoidAlgebra.single (l u) (d u : ℂ)
    rw [(key u x h).1, (key u x h).2]
  have hφm : ∀ u v, φ (u*v) = φ u * φ v := by
    intro u v
    show MonoidAlgebra.single (l (u*v)) (d (u*v) : ℂ) =
      MonoidAlgebra.single (l u) (d u : ℂ) * MonoidAlgebra.single (l v) (d v : ℂ)
    rw [MonoidAlgebra.single_mul_single, map_mul, map_mul, Complex.ofReal_mul]
  have hfb : ∀ x, f x = φ (b x) := fun x => rfl
  have hfu : ∀ u : B, f u.val = φ u := fun u => hfφ u _ (by rw [inv_mul_cancel]; exact K.one_mem)
  have hfl : ∀ (u : B) x, f (u.val * x) = φ u * f x := by
    intro u x
    rw [hfb x, ← hφm]
    refine hfφ _ _ ?_
    have : (u * b x).val⁻¹ * (u.val * x) = (b x).val⁻¹ * x := by
      show (u.val * (b x).val)⁻¹ * _ = _
      group
    rw [this]
    exact hb x
  have hfK : ∀ x y, x⁻¹ * y ∈ K → f y = f x ∧ wt y = wt x := by
    intro x y h
    have h1 : (b x).val⁻¹ * y ∈ K := by
      have := K.mul_mem (hb x) h
      rwa [mul_assoc, mul_inv_cancel_left] at this
    exact ⟨hfφ _ _ h1, (key _ _ h1).1⟩
  have c1 : ∀ j x, (∑ a, f (x * p j a)) = f x * P j := by
    intro j x
    obtain ⟨e, he⟩ := hperm j _ (hb x)
    show _ = f x * ∑ a, f (p j a)
    rw [Finset.mul_sum, ← Equiv.sum_comp e fun a => f x * f (p j a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : x * p j a = (b x).val * ((b x).val⁻¹ * x * p j a) := by group
    rw [h1, hfl, hfb x, (hfK (p j (e a)) ((b x).val⁻¹ * x * p j a) (by
      have := he a
      rwa [mul_assoc] at this)).1]
  have c2 : ∀ j w, twist w (P j) = P j := by
    intro j w
    obtain ⟨L, hL0, hL1⟩ := hL w
    apply hE
    apply mul_right_cancel₀ hL0
    have h1 : L (fun x => E (∑ a, f (x * p j a))) = E (P j) * L (fun x => E (f x)) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      funext x
      rw [c1, map_mul, mul_comm]
      rfl
    have h2 : L (fun x => E (∑ a, f (x * p j a))) = E (twist w (P j)) * L (fun x => E (f x)) := by
      have h3 : (fun x => E (∑ a, f (x * p j a))) = ∑ a, fun x => E (f (x * p j a)) := by
        funext x
        rw [map_sum, Finset.sum_apply]
      rw [h3, map_sum]
      show _ = E (twist w (∑ a, f (p j a))) * _
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h4 : (fun x => E (f (x * p j a))) = fun x => E (f (x * (b (p j a)).val * 1)) := by
        funext x
        rw [(hfK (x * (b (p j a)).val * 1) (x * p j a) (by
          have h5 : (x * (b (p j a)).val * 1)⁻¹ * (x * p j a) = (b (p j a)).val⁻¹ * p j a := by group
          rw [h5]
          exact hb _)).1]
      rw [h4, hL1, hfu]
      simp only [mul_one]
      rfl
    rw [← h1, ← h2]
  have c3 : ∀ j x, (P j).coeff x ≠ 0 ↔ ∃ a, wt (p j a) = x := fun j x =>
    si_sum (fun a => wt (p j a)) (fun a => d (b (p j a))) (fun a => hd _) x
  have cw : ∀ j w x, (P j).coeff (σ w x) = (P j).coeff x := by
    intro j w x
    have h1 : (twist w (P j)).coeff (σ w x) = (P j).coeff x := si_coeff (σ w) (P j) x
    rwa [c2] at h1
  refine ⟨c1, c2, c3, fun m => ?_⟩
  obtain ⟨j, ⟨w0, hw0⟩, hj⟩ := hm m
  refine ⟨j, ?_, fun x hx => ?_⟩
  · rw [← cw j w0, c3]
    obtain ⟨a, ha⟩ := hjj j
    exact ⟨a, by rw [(hfK _ _ ha).2, hw0]⟩
  · have h1 : ∀ w i, test i (σ w x) ≤ test i (wt j) := by
      intro w i
      rw [← cw j w, c3] at hx
      obtain ⟨a, ha⟩ := hx
      obtain ⟨k, hk, h, hh, hp⟩ := hdc j a
      rw [← ha, (hfK (k*j) (p j a) (by rw [hp, inv_mul_cancel_left]; exact hh)).2]
      exact hj k hk i
    rcases hdom x (wt j) h1 with h2 | ⟨w, h2⟩
    · left
      rwa [hw0, hht] at h2
    · right
      exact ⟨w * w0, by rw [h2, hw0, map_mul]; rfl⟩
