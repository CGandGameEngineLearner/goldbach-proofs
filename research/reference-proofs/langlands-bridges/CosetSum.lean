import Mathlib

namespace V1Assembly

theorem cosetSum (G M V : Type) [Group G] [Group M] [AddCommMonoid V]
    (P K : Subgroup G) (D : Subgroup M) (q : ↥P →* M) (s : M →* ↥P)
    (f : G → ℂ) (T : Finset M) (R : M → Finset (↥P)) (n : ℕ) (r : Fin n → ↥P)
    (F : ↥P → V)
    (hqs : ∀ m, q (s m) = m)
    (hq : ∀ p ∈ K.comap P.subtype, q p ∈ D)
    (hs : ∀ m ∈ D, s m ∈ K.comap P.subtype)
    (hf : ∀ x, ∀ k ∈ K, f (x*k) = f x)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x⁻¹*y ∈ D → x = y)
    (hc : ∀ p : ↥P, f p.val ≠ 0 → ∃ m ∈ T, m⁻¹*q p ∈ D)
    (hR : ∀ m, (∀ a ∈ R m, q a = 1 ∧ f (s m * a).val ≠ 0) ∧
          (∀ a ∈ R m, ∀ r ∈ R m, a.val⁻¹*r.val ∈ K → a = r) ∧
          (∀ a : ↥P, q a = 1 → f (s m * a).val ≠ 0 →
            ∃ r ∈ R m, r.val⁻¹*a.val ∈ K))
    (hr : ∀ j, f (r j).val ≠ 0)
    (hi : ∀ i j, (r i).val⁻¹*(r j).val ∈ K → i = j)
    (hu : ∀ p : ↥P, f p.val ≠ 0 → ∃ j, (r j).val⁻¹*p.val ∈ K)
    (hF : ∀ p, ∀ k ∈ K.comap P.subtype, F (p*k) = F p) :
    ∑ j, F (r j) = ∑ m ∈ T, ∑ a ∈ R m, F (s m*a) := by
  classical
  let J := K.comap P.subtype
  let A := T.sigma (fun m => R m)
  let p : (Σ _ : M, ↥P) → ↥P := fun x => s x.1 * x.2
  have hrep : ∀ x ∈ A, ∃ j, (r j)⁻¹ * p x ∈ J := by
    intro x hx
    exact hu (p x) ((hR x.1).1 x.2 (Finset.mem_sigma.mp hx).2).2
  let idx := fun x hx => (hrep x hx).choose
  have hidx : ∀ x (hx : x ∈ A), (r (idx x hx))⁻¹ * p x ∈ J :=
    fun x hx => (hrep x hx).choose_spec
  rw [Finset.sum_sigma' T (fun m => R m) (fun m a => F (s m * a))]
  symm
  refine Finset.sum_bij idx (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨m,a⟩ hx ⟨l,b⟩ hy he
    have h₁ := hidx _ hx
    rw [he] at h₁
    have h₂ := J.mul_mem (J.inv_mem h₁) (hidx _ hy)
    change ((r (idx ⟨l,b⟩ hy))⁻¹ * (s m * a))⁻¹ * ((r (idx ⟨l,b⟩ hy))⁻¹ * (s l * b)) ∈ J at h₂
    have hab : (s m * a)⁻¹ * (s l * b) ∈ J := by
      simpa [mul_assoc] using h₂
    obtain ⟨hm,ha⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hl,hb⟩ := Finset.mem_sigma.mp hy
    have hd := hq _ hab
    simp only [map_mul, map_inv, hqs, ((hR m).1 a ha).1, ((hR l).1 b hb).1, mul_one] at hd
    have e : m = l := hT m hm l hl hd
    subst l
    have hab' : a⁻¹ * b ∈ J := by simpa [mul_assoc] using hab
    have e' : a = b := (hR m).2.1 a ha b hb hab'
    subst b
    rfl
  · intro j _
    obtain ⟨m,hm,hd⟩ := hc (r j) (hr j)
    let k := s (m⁻¹ * q (r j))
    have hk : k ∈ J := hs _ hd
    let a := (s m)⁻¹ * (r j * k⁻¹)
    have qa : q a = 1 := by
      simp [a, k, hqs]
    have fa : f (s m * a).val ≠ 0 := by
      have hf' : f (r j * k⁻¹).val = f (r j).val := hf _ _ (show (k⁻¹).val ∈ K from J.inv_mem hk)
      rw [show s m * a = r j * k⁻¹ by simp [a], hf']
      exact hr j
    obtain ⟨b,hb,hba⟩ := (hR m).2.2 a qa fa
    let x : Σ _ : M, ↥P := ⟨m,b⟩
    have hx : x ∈ A := Finset.mem_sigma.mpr ⟨hm,hb⟩
    refine ⟨x,hx,hi _ _ ?_⟩
    have hbj : (p x)⁻¹ * r j ∈ J := by
      have hba' : b⁻¹ * a ∈ J := hba
      simpa [p, x, a, mul_assoc] using J.mul_mem hba' hk
    have hij : (r (idx x hx))⁻¹ * r j ∈ J := by
      simpa [mul_assoc] using J.mul_mem (hidx x hx) hbj
    exact hij
  · intro x hx
    simpa only [mul_inv_cancel_left] using hF (r (idx x hx)) _ (hidx x hx)

#print axioms cosetSum
end V1Assembly
