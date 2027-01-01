import Mathlib

theorem Conjectures.LanglandsBridges.V3LeviShapiroArithmeticReturn : (by
  classical
  exact
    ∀ (Γ Δ D B : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group B]
      (p : Γ →* Δ) (H : Subgroup Δ) (q : D →* B),
    let X := Δ ⧸ H
    let o : X := (1 : Δ)
    ∀ (α : Δ →* MulAut (X → D)) (β : H →* MulAut D)
      (t : H.comap p →* SemidirectProduct D H β),
    let T := Set.range (fun h : H.comap p => q (t h).left)
    Function.Surjective p → Continuous p →
    (∀ d : Δ, Continuous (fun f : X → D => α d f)) →
    (∀ (d : Δ) (x : X) (f g : X → D), f x = g x → α d f (d • x) = α d g (d • x)) →
    (∀ (d : Δ) (x : X) (f g : X → D), q (f x) = q (g x) →
      q (α d f (d • x)) = q (α d g (d • x))) →
    (∀ (h : H) (f : X → D), α h.val f o = β h (f o)) →
    (∀ h, (t h).right = p.subgroupComap H h) → Continuous (fun h => (t h).left) →
    ∃ s : Γ →* SemidirectProduct (X → D) Δ α,
      (∀ g, (s g).right = p g) ∧ (∀ h : H.comap p, (s h.val).left o = (t h).left) ∧
      Continuous (fun g => (s g).left) ∧
      (∀ N : Subgroup Γ, N.Normal → N ≤ p.ker →
        Iff (N ≤ s.ker) (∀ h : H.comap p, h.val ∈ N → t h = 1)) ∧
      (T.Finite → let S := Set.range (fun g : Γ => (fun x => q ((s g).left x), p g))
                  S.Finite ∧ S.ncard ≤ Fintype.card Δ * T.ncard ^ Nat.card X) ∧
      ∀ y g : Γ, ∀ n : ℕ, ∀ h : H.comap p, h.val = y⁻¹ * g ^ n * y →
        let b := α (p y)⁻¹ (s y).left o
        b * (t h).left = α (p y)⁻¹ ((s g) ^ n).left o * β (t h).right b) := by
  classical
  intro Γ Δ D B _ _ _ _ _ _ _ _ _ _ _ p H q X o α β t T hp cp ca loc qloc base tr ct
  have orbit (d : Δ) : d • o = (d : X) := by
    change ((d * 1 : Δ) : X) = _
    rw [mul_one]
  have fix (d : Δ) : d • o = o ↔ d ∈ H := by
    rw [orbit, eq_comm]
    change ((1 : Δ) : X) = (d : X) ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul]
  have reps (x : X) : ∃ a : Γ, p a • o = x ∧ (x = o → a = 1) := by
    by_cases e : x = o
    · exact ⟨1, by rw [map_one, one_smul, e], fun _ => rfl⟩
    obtain ⟨a,ha⟩ := hp (Quotient.out x)
    exact ⟨a, by rw [ha, orbit]; exact Quotient.out_eq x, fun h => (e h).elim⟩
  choose r hr using reps
  have ro := (hr o).2 rfl
  have rx (x : X) := (hr x).1
  let z := fun (g : Γ) (x : X) => (p g)⁻¹ • x
  let k : Γ → X → H.comap p := fun g x => ⟨(r x)⁻¹ * g * r (z g x), by
    change p _ ∈ H
    apply (fix _).mp
    rw [map_mul, map_mul, map_inv, mul_smul, rx, mul_smul]
    dsimp only [z]
    rw [smul_inv_smul]
    exact (congrArg (fun w : X => (p (r x))⁻¹ • w) (rx x).symm).trans (inv_smul_smul _ _)⟩
  have km (g a : Γ) (x : X) : k (g*a) x = k g x * k a (z g x) := by
    apply Subtype.ext
    change (r x)⁻¹ * (g*a) * r (z (g*a) x) = (r x)⁻¹ * g * r (z g x) * ((r (z g x))⁻¹ * a * r (z a (z g x)))
    have ez : z (g*a) x = z a (z g x) := by simp only [z, map_mul, mul_inv_rev, mul_smul]
    rw [ez]
    group
  let L := fun (x : X) (v : D) => α (p (r x)) (fun _ => v) x
  have localL (x : X) (f u : X → D) (e : f o = u o) :
      α (p (r x)) f x = α (p (r x)) u x := by
    simpa only [rx] using loc (p (r x)) o f u e
  have lm (x : X) (u v : D) : L x (u*v) = L x u * L x v := by
    change α (p (r x)) ((fun _ : X => u) * (fun _ => v)) x = _
    rw [map_mul]; rfl
  let c := fun (g : Γ) (x : X) => L x (t (k g x)).left
  have transport (g a : Γ) (x : X) :
      α (p g) (c a) x = L x (β (t (k g x)).right (t (k a (z g x))).left) := by
    let f : X → D := fun _ => (t (k a (z g x))).left
    have e := loc (p g) (z g x) (c a) (α (p (r (z g x))) f) rfl
    have ex : p g • z g x = x := smul_inv_smul _ _
    rw [ex] at e
    have ed : p g * p (r (z g x)) = p (r x) * (t (k g x)).right.val := by
      rw [tr]
      change _ = p (r x) * p ((r x)⁻¹ * g * r (z g x))
      rw [map_mul, map_mul, map_inv]; group
    have act (d b : Δ) : α d (α b f) = α (d*b) f := by rw [map_mul]; rfl
    rw [e, act, ed, ← act]
    exact localL x _ _ (base (t (k g x)).right f)
  have cm (g a : Γ) : c (g*a) = c g * α (p g) (c a) := by
    funext x
    change L x (t (k (g*a) x)).left = c g x * α (p g) (c a) x
    rw [km, map_mul, SemidirectProduct.mul_left, lm, transport]
  let s : Γ →* SemidirectProduct (X → D) Δ α :=
    { toFun := fun g => ⟨c g, p g⟩
      map_one' := by
        have hc : c 1 = 1 := by
          have e := cm 1 1
          rw [one_mul, map_one p, map_one α] at e
          exact mul_left_cancel (show c 1 * c 1 = c 1 * 1 from e.symm.trans (mul_one _).symm)
        simp only [hc, map_one]; rfl
      map_mul' := by
        intro g a
        simp only [cm, map_mul]; rfl }
  have sr (g : Γ) : (s g).right = p g := rfl
  have so (h : H.comap p) : (s h.val).left o = (t h).left := by
    have ez : z h.val o = o := (fix _).mpr (H.inv_mem h.property)
    have ek : k h.val o = h := by
      apply Subtype.ext
      change (r o)⁻¹ * h.val * r (z h.val o) = h.val
      rw [ez, ro, inv_one, one_mul, mul_one]
    change L o (t (k h.val o)).left = _
    simp only [ek, L, ro, map_one]; rfl
  refine ⟨s, sr, so, ?_, ?_, ?_, ?_⟩
  · change Continuous c
    apply continuous_pi
    intro x
    have cr : Continuous (fun g : Γ => r (z g x)) :=
      (continuous_of_discreteTopology (f := fun d : Δ => r (d⁻¹ • x))).comp cp
    have ck : Continuous (fun g => k g x) :=
      ((continuous_const.mul continuous_id).mul cr).subtype_mk _
    have cf : Continuous (fun g : Γ => fun _ : X => (t (k g x)).left) :=
      continuous_pi fun _ => ct.comp ck
    exact (continuous_apply x).comp ((ca (p (r x))).comp cf)
  · intro N hn np
    constructor
    · intro ns h hh
      have es : s h.val = 1 := ns hh
      have el : (t h).left = 1 := by rw [← so, es]; rfl
      have er : (t h).right = 1 := by
        rw [tr]; apply Subtype.ext; exact np hh
      exact SemidirectProduct.ext el er
    · intro ht g hg
      have pg : p g = 1 := np hg
      change s g = 1
      refine SemidirectProduct.ext ?_ pg
      funext x
      have ek : (k g x).val ∈ N := by
        change (r x)⁻¹ * g * r (z g x) ∈ N
        have ez : z g x = x := by simp [z, pg]
        rw [ez]
        simpa only [inv_inv] using hn.conj_mem g hg (r x)⁻¹
      change L x (t (k g x)).left = 1
      rw [ht _ ek]
      change α (p (r x)) (1 : X → D) x = 1
      rw [map_one]; rfl
  · intro ft S
    let _ : Fintype T := ft.fintype
    let _ : Fintype X := Fintype.ofFinite X
    have liftT (b : T) : ∃ v : D, q v = b.val := by
      obtain ⟨h,e⟩ := b.property
      exact ⟨(t h).left,e⟩
    choose v hv using liftT
    let F : Δ × (X → T) → (X → B) × Δ := fun w => (fun x => q (L x (v (w.2 x))), w.1)
    have sub : S ⊆ Set.range F := by
      rintro _ ⟨g,rfl⟩
      let u : X → T := fun x => ⟨q (t (k g x)).left, k g x, rfl⟩
      refine ⟨(p g,u), Prod.ext ?_ rfl⟩
      funext x
      change q (L x (v (u x))) = q (L x (t (k g x)).left)
      simpa only [rx, L] using qloc (p (r x)) o (fun _ => v (u x))
        (fun _ => (t (k g x)).left) (hv (u x))
    refine ⟨(Set.finite_range F).subset sub, (Set.ncard_le_ncard sub (Set.finite_range F)).trans ?_⟩
    calc
      _ ≤ Nat.card (Δ × (X → T)) := by
        let G : Δ × (X → T) → Set.range F := fun w => ⟨F w, w, rfl⟩
        have onto : Function.Surjective G := by
          rintro ⟨_, w, rfl⟩
          exact ⟨w, rfl⟩
        rw [← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_surjective G onto
      _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Δ), Nat.card_coe_set_eq]
  · intro y g n h eh b
    have ey : y * h.val = g ^ n * y := by rw [eh]; group
    have e := congrArg s ey
    rw [map_mul, map_mul, map_pow] at e
    have l := congrArg (fun w : SemidirectProduct (X → D) Δ α => α (p y)⁻¹ w.left o) e
    have act (d a : Δ) (f : X → D) : α d (α a f) = α (d*a) f := by rw [map_mul]; rfl
    have ed : (p y)⁻¹ * ((s g)^n).right = (t h).right.val * (p y)⁻¹ := by
      rw [← map_pow, sr, tr]
      change _ = p h.val * (p y)⁻¹
      rw [eh, map_mul, map_mul, map_inv]; group
    simp only [SemidirectProduct.mul_left, sr, map_mul, Pi.mul_apply] at l
    rw [act, inv_mul_cancel, map_one, act, ed, ← act, base] at l
    rw [← so]
    exact l
