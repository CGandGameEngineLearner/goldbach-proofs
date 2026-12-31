import Mathlib

theorem ra_gen {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (X B : A) :
    X * B = B * X ↔ ∀ t : ℂ, NormedSpace.exp (t • X) * B = B * NormedSpace.exp (t • X) := by
  constructor
  · intro h t
    have h1 : Commute B (t • X) := Commute.smul_right (show B * X = X * B from h.symm) t
    exact (h1.exp_right).eq.symm
  · intro h
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
    have h2 := h1.mul_const B
    have h3 := h1.const_mul B
    have h4 : (fun t : ℂ => NormedSpace.exp (t • X) * B) =
        fun t : ℂ => B * NormedSpace.exp (t • X) := funext h
    rw [h4] at h2
    have h5 := h2.unique h3
    simpa [NormedSpace.exp_zero] using h5

theorem ra_mat {n : ℕ} (X B : Matrix (Fin n) (Fin n) ℂ) :
    X * B = B * X ↔ ∀ t : ℂ, NormedSpace.exp (t • X) * B = B * NormedSpace.exp (t • X) := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  exact ra_gen X B

theorem Conjectures.LanglandsBridges.BridgeV2ReducedAdjointExponential : (by
  classical
  exact
    ∀ (G : Type) [Group G] (N : Subgroup G) (n : ℕ),
    let M := Matrix (Fin n) (Fin n) ℂ
    ∀ (ι : G →* Mˣ) (V : Submodule ℂ M),
    Function.Injective ι →
    (∀ g x, x ∈ V → (ι g).val * x * (ι g).inv ∈ V) →
    (∀ x ∈ V, (∀ g, x * (ι g).val = (ι g).val * x) → x = 0) →
    (∀ x ∈ V, ∃ g ∈ N, (ι g).val = NormedSpace.exp x) →
    ∃ (ad : Representation ℂ G V) (e : V → G),
      (∀ g x, (ad g x).val = (ι g).val * x.val * (ι g).inv) ∧
      (∀ x, e x ∈ N ∧ (ι (e x)).val = NormedSpace.exp x.val) ∧
      (∀ (k : ℕ) x, e (k • x) = e x ^ k) ∧
      (∀ g x, ad g x = x ↔ ∀ t : ℂ, e (t • x) * g = g * e (t • x)) ∧
      (∀ x, (∀ g, ad g x = x) → x = 0) ∧
      ∀ (X : M) (x : V),
        (∀ g, (X - x.val) * (ι g).val = (ι g).val * (X - x.val)) →
        (∃ g, X * (ι g).val ≠ (ι g).val * X) →
        x ≠ 0 ∧ (∀ g : G, ad g x = x ↔
          ∀ t : ℂ, NormedSpace.exp (t • X) * (ι g).val = (ι g).val * NormedSpace.exp (t • X))) := by
  classical
  intro G _ N n M ι V hι hV hV0 hN
  have hinv : ∀ g, (ι g).inv * (ι g).val = 1 := fun g => (ι g).inv_val
  have hval : ∀ g, (ι g).val * (ι g).inv = 1 := fun g => (ι g).val_inv
  let ad : Representation ℂ G V :=
    { toFun := fun g =>
        { toFun := fun x => ⟨(ι g).val * x.val * (ι g).inv, hV g _ x.2⟩
          map_add' := fun x y => Subtype.ext (by
            show (ι g).val * (x.val + y.val) * (ι g).inv = _ + _
            rw [mul_add, add_mul])
          map_smul' := fun c x => Subtype.ext (by
            show (ι g).val * (c • x.val) * (ι g).inv = c • _
            rw [mul_smul_comm, smul_mul_assoc]) }
      map_one' := by
        ext1 x
        apply Subtype.ext
        show (ι 1).val * x.val * (ι 1).inv = x.val
        rw [map_one]
        show 1 * x.val * 1 = x.val
        rw [one_mul, mul_one]
      map_mul' := fun g h => by
        ext1 x
        apply Subtype.ext
        show (ι (g*h)).val * x.val * (ι (g*h)).inv =
          (ι g).val * ((ι h).val * x.val * (ι h).inv) * (ι g).inv
        rw [map_mul]
        show (ι g).val * (ι h).val * x.val * ((ι h).inv * (ι g).inv) = _
        simp only [mul_assoc] }
  have had : ∀ g x, (ad g x).val = (ι g).val * x.val * (ι g).inv := fun g x => rfl
  have hfix : ∀ g x, ad g x = x ↔ x.val * (ι g).val = (ι g).val * x.val := by
    intro g x
    rw [← Subtype.val_inj, had]
    constructor
    · intro h
      have h1 := congrArg (· * (ι g).val) h
      simp only [mul_assoc, hinv, mul_one] at h1
      exact h1.symm
    · intro h
      rw [← h, mul_assoc, hval, mul_one]
  choose e he1 he2 using fun x : V => hN x.val x.2
  have hfix0 : ∀ x, (∀ g, ad g x = x) → x = 0 := fun x h =>
    Subtype.ext (hV0 x.val x.2 fun g => (hfix g x).1 (h g))
  refine ⟨ad, e, had, fun x => ⟨he1 x, he2 x⟩, ?_, ?_, hfix0, ?_⟩
  · intro k x
    apply hι
    apply Units.ext
    rw [he2, map_pow, Units.val_pow_eq_pow_val, he2]
    exact Matrix.exp_nsmul k x.val
  · intro g x
    rw [hfix, ra_mat]
    refine forall_congr' fun t => ?_
    rw [← hι.eq_iff, ← Units.val_inj, map_mul, map_mul, Units.val_mul, Units.val_mul, he2]
    rfl
  · intro X x hc hne
    constructor
    · rintro rfl
      obtain ⟨g, hg⟩ := hne
      apply hg
      have h1 := hc g
      rwa [Submodule.coe_zero, sub_zero] at h1
    · intro g
      rw [hfix, ← ra_mat]
      have h1 := hc g
      rw [sub_mul, mul_sub] at h1
      constructor
      · intro h
        rw [h] at h1
        exact sub_left_injective h1
      · intro h
        rw [h] at h1
        exact sub_right_injective h1
