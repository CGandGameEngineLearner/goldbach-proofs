import Mathlib

theorem Conjectures.LanglandsBridges.BridgeReynoldsOnCoordinates : (by
  classical
  exact
    ∀ (k G A : Type) [Field k] [Group G] [CommRing A] [Algebra k A]
      (ρ : G →* (A ≃ₐ[k] A)),
      let fixed := fun a => ∀ g, ρ g a = a
      let stable := fun W : Submodule k A => ∀ g x, x ∈ W → ρ g x ∈ W
      (∀ a, ∃ W : Submodule k A, FiniteDimensional k W ∧ stable W ∧ a ∈ W) →
      (∀ W : Submodule k A, FiniteDimensional k W → stable W →
        ∀ U : Submodule k A, U ≤ W → stable U →
          ∃ V : Submodule k A, stable V ∧ U ⊔ V = W ∧ Disjoint U V) →
      ∃ E : A →ₗ[k] A, E 1 = 1 ∧ (∀ a, fixed (E a)) ∧
        (∀ a, fixed a → E a = a) ∧ (∀ g a, E (ρ g a) = E a) ∧
        (∀ a b, fixed a → E (a*b) = a * E b) ∧
        ∀ a, E a ∈ Submodule.span k (Set.range fun g => ρ g a)) := by
  classical
  intro k G A _ _ _ _ ρ fixed stable hloc hss
  have hmul : ∀ g h a, ρ (g * h) a = ρ g (ρ h a) := fun g h a => by
    rw [map_mul]
    rfl
  let F : Submodule k A := ⨅ g : G, LinearMap.ker ((ρ g).toLinearMap - LinearMap.id)
  have hF : ∀ a, a ∈ F ↔ fixed a := by
    intro a
    refine (Submodule.mem_iInf _).trans (forall_congr' fun g => ?_)
    change ρ g a - a = 0 ↔ _
    exact sub_eq_zero
  let D : Submodule k A → Submodule k A := fun W => Submodule.span k {z | ∃ g : G, ∃ w ∈ W, z = ρ g w - w}
  have hDmem : ∀ (W : Submodule k A) g w, w ∈ W → ρ g w - w ∈ D W := fun W g w hw => Submodule.subset_span ⟨g, w, hw, rfl⟩
  have hDmono : ∀ W W', W ≤ W' → D W ≤ D W' := by
    intro W W' h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, w, hw, rfl⟩
    exact hDmem W' g w (h hw)
  have hDst : ∀ W, stable (D W) := by
    intro W h
    have h1 : D W ≤ (D W).comap (ρ h).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, w, hw, rfl⟩
      change ρ h (ρ g w - w) ∈ D W
      have h2 : ρ h (ρ g w - w) = (ρ (h * g) w - w) - (ρ h w - w) := by
        rw [map_sub, hmul, sub_sub_sub_cancel_right]
      rw [h2]
      exact (D W).sub_mem (hDmem W _ w hw) (hDmem W _ w hw)
    exact fun x hx => h1 hx
  have hDle : ∀ W, stable W → D W ≤ W := by
    intro W hW
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, w, hw, rfl⟩
    exact W.sub_mem (hW g w hw) hw
  have hdec : ∀ W : Submodule k A, FiniteDimensional k W → stable W → ∀ a ∈ W, ∃ v ∈ W, fixed v ∧ a - v ∈ D W := by
    intro W hfd hW a ha
    obtain ⟨V, hV, hsup, hdis⟩ := hss W hfd hW (D W) (hDle W hW) (hDst W)
    have hVW : V ≤ W := by
      rw [← hsup]
      exact le_sup_right
    rw [← hsup] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ha
    refine ⟨v, hVW hv, fun g => ?_, ?_⟩
    · exact sub_eq_zero.1 (Submodule.disjoint_def.1 hdis _ (hDmem W g v (hVW hv)) (V.sub_mem (hV g v hv) hv))
    · rw [add_sub_cancel_right]
      exact hu
  let K : Submodule k A := D ⊤
  have hKex : ∀ x ∈ K, ∃ W : Submodule k A, FiniteDimensional k W ∧ stable W ∧ x ∈ D W := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∃ W : Submodule k A, FiniteDimensional k W ∧ stable W ∧ x ∈ D W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, w, _, rfl⟩
      obtain ⟨W, h1, h2, h3⟩ := hloc w
      exact ⟨W, h1, h2, hDmem W g w h3⟩
    · obtain ⟨W, h1, h2, _⟩ := hloc 0
      exact ⟨W, h1, h2, (D W).zero_mem⟩
    · rintro x y _ _ ⟨W, h1, h2, h3⟩ ⟨W', h1', h2', h3'⟩
      refine ⟨W ⊔ W', Submodule.finiteDimensional_sup W W', ?_, (D _).add_mem (hDmono _ _ le_sup_left h3) (hDmono _ _ le_sup_right h3')⟩
      intro g z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
      rw [map_add]
      exact Submodule.add_mem_sup (h2 g u hu) (h2' g v hv)
    · rintro c x _ ⟨W, h1, h2, h3⟩
      exact ⟨W, h1, h2, (D W).smul_mem c h3⟩
  have hFK : ∀ x, x ∈ F → x ∈ K → x = 0 := by
    intro x hxF hxK
    obtain ⟨W, h1, h2, h3⟩ := hKex x hxK
    have hx := (hF x).1 hxF
    obtain ⟨V, hV, hsup, hdis⟩ := hss W h1 h2 (Submodule.span k {x})
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hDle W h2 h3)) (by
        intro g y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [map_smul, hx g]
        exact hy)
    have h4 : D W ≤ V := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, w, hw, rfl⟩
      rw [← hsup] at hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have h5 : ρ g (c • x + v) - (c • x + v) = ρ g v - v := by
        rw [map_add, map_smul, hx g, add_sub_add_left_eq_sub]
      change ρ g (c • x + v) - (c • x + v) ∈ V
      rw [h5]
      exact V.sub_mem (hV g v hv) hv
    exact Submodule.disjoint_def.1 hdis x (Submodule.mem_span_singleton_self x) (h4 h3)
  have hE0 : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun g => ρ g a) ∧ v ∈ F ∧ a - v ∈ K := by
    intro a
    let S : Submodule k A := Submodule.span k (Set.range fun g => ρ g a)
    have haS : a ∈ S := Submodule.subset_span ⟨1, by
      change ρ 1 a = a
      rw [map_one]
      rfl⟩
    have hSs : stable S := by
      intro h
      have h1 : S ≤ S.comap (ρ h).toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨h * g, hmul h g a⟩
      exact fun x hx => h1 hx
    obtain ⟨W, h1, h2, h3⟩ := hloc a
    have hSW : S ≤ W := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      exact h2 g a h3
    obtain ⟨v, hv, hv2, hv3⟩ := hdec S (Submodule.finiteDimensional_of_le hSW) hSs a haS
    exact ⟨v, hv, (hF v).2 hv2, hDmono _ _ le_top hv3⟩
  choose E hE1 hE2 hE3 using hE0
  have huniq : ∀ a f, f ∈ F → a - f ∈ K → E a = f := by
    intro a f hf haf
    refine sub_eq_zero.1 (hFK _ (F.sub_mem (hE2 a) hf) ?_)
    have h1 : E a - f = (a - f) - (a - E a) := by abel
    rw [h1]
    exact K.sub_mem haf (hE3 a)
  let El : A →ₗ[k] A :=
    { toFun := E
      map_add' := fun a b => by
        refine huniq _ _ (F.add_mem (hE2 a) (hE2 b)) ?_
        rw [add_sub_add_comm]
        exact K.add_mem (hE3 a) (hE3 b)
      map_smul' := fun c a => by
        refine huniq _ _ (F.smul_mem c (hE2 a)) ?_
        change c • a - c • E a ∈ K
        rw [← smul_sub]
        exact K.smul_mem c (hE3 a) }
  have hfix : ∀ a, fixed a → E a = a := fun a ha => huniq a a ((hF a).2 ha) (by
    rw [sub_self]
    exact K.zero_mem)
  refine ⟨El, hfix 1 fun g => map_one _, fun a => (hF _).1 (hE2 a), hfix, ?_, ?_, hE1⟩
  · intro g a
    refine huniq _ _ (hE2 a) ?_
    change ρ g a - E a ∈ K
    rw [← sub_add_sub_cancel (ρ g a) a (E a)]
    exact K.add_mem (hDmem ⊤ g a Submodule.mem_top) (hE3 a)
  · intro a b ha
    refine huniq _ _ ((hF _).2 fun g => ?_) ?_
    · change ρ g (a * E b) = a * E b
      rw [map_mul, ha g, (hF _).1 (hE2 b) g]
    · change a * b - a * E b ∈ K
      rw [← mul_sub]
      have h1 : K ≤ K.comap (LinearMap.mulLeft k a) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, w, _, rfl⟩
        change a * (ρ g w - w) ∈ K
        have h2 : a * (ρ g w - w) = ρ g (a * w) - a * w := by
          rw [map_mul, ha g, mul_sub]
        rw [h2]
        exact hDmem ⊤ g _ Submodule.mem_top
      exact h1 (hE3 b)
