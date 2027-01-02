import Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization

theorem LiuLocal.orbitPinning : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [Group Γ] [TopologicalSpace Γ] (r n : ℕ),
    let J := Fin r
    let X := J → ℤ
    let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pair := fun a b : X => ∑ i, a i * b i
    let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
    let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
    let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
      (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
        (fun i => Polynomial.C (coord (1 : M m) 1 i) +
          (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
    let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
      t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
      ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
    let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
      ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
    let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
      let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
      let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
      (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
      (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
      (∀ t, ∃ g ∈ G, g.val = T w t) ∧
      (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
      (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
        ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X) (D : Finset (X × X))
      (α : Γ →* MulAut G) (d : Γ →* (X ≃ₗ[ℤ] X))
      (F : Γ → Z n → MvPolynomial (Z n) k),
    0 < n → Finite ↥(α.range) → model G w D →
    (∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j) →
    (∀ g (x : G) t, x.val.val = T w t →
      (α g x).val.val = T (fun i => d g⁻¹ (w i)) t) →
    IsOpen (α.ker : Set Γ) → (∀ g, d g = 1 → α g = 1) →
    ∀ R : Set X,
    (∀ a ∈ R, ∀ t, pin G w a t → ∀ g, d g a = a →
      (Matrix.of fun p q => diff (F g (true,p,q)) t) = t) →
    ∀ m : ℕ, Nat.card ↥(α.range) * n ≤ m →
    ∃ (H : Subgroup (M m)ˣ) (W : Fin m → X) (e : G ≃* H)
      (σ : Γ →* Equiv.Perm (Fin m)),
    model H W D ∧ IsOpen (σ.ker : Set Γ) ∧
    (∀ g, σ g = 1 ↔ α g = 1) ∧
    (∀ g i, W (σ g i) = d g (W i)) ∧
    (∀ g, (∀ i, W (σ g i) = W i) → σ g = 1) ∧
    (∀ g x i j, (e (α g x)).val.val (σ g i) (σ g j) = (e x).val.val i j) ∧
    (integral G → (∀ g i, ∃ f : MvPolynomial (Z n) ℤ, ∀ x : G,
      pt (α g x).val i = MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) f) → integral H) ∧
    ∀ a ∈ R, ∀ y, pin H W a y → ∀ g, d g a = a →
      ∀ i j, y (σ g i) (σ g j) = y i j) := by
  classical
  intro k Γ hk ha hΓ ht r n J X M Z pair ev T coord pt diff pin integral model
    G w D α d F hn fin mdl pol tor op faithful R fixed m hm
  obtain ⟨H,W,e,σ,b,A,modH,_,perm,weights,pad,ker,_,_,equiv,_,_,intH,_,pins,_,der⟩ :=
    Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization k Γ r n G w D α d F
      hn fin mdl pol tor m hm
  refine ⟨H,W,e,σ,modH,?_,fun g => (ker g).1,?_,?_,equiv,intH,?_⟩
  · have eq : (σ.ker : Set Γ) = (α.ker : Set Γ) := Set.ext fun g => (ker g).1
    rwa [eq]
  · intro g i
    by_cases h : ∃ h j, i = b h j
    · obtain ⟨h,j,rfl⟩ := h
      rw [perm,weights,weights,map_mul]
      rfl
    · obtain ⟨hw,hp⟩ := pad i (by rintro ⟨u,j,_,hi,_⟩; exact h ⟨u,j,hi⟩)
      rw [hp,hw,map_zero]
  · exact fun g h => (ker g).1.mpr (faithful g ((ker g).2.mp h))
  · intro a ha y hy g hg
    obtain ⟨t,hp,rfl⟩ := (pins a y).mp hy
    have h := (der a t hp g).2
    rw [fixed a ha t hp g hg] at h
    exact h
#print axioms LiuLocal.orbitPinning
