import Mathlib

theorem cts_lc {Y : Type} (f : Y → ℂ) (z : Y →₀ ℂ) (s : Finset Y) (hs : ∀ y, y ∉ s → z y * f y = 0) :
    Finsupp.linearCombination ℂ f z = ∑ y ∈ s, z y * f y := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have h1 : ∑ y ∈ z.support, z y • f y = ∑ y ∈ z.support ∪ s, z y * f y :=
    Finset.sum_subset Finset.subset_union_left fun y _ hy => by
      rw [Finsupp.notMem_support_iff.mp hy, zero_smul]
  rw [h1]
  exact (Finset.sum_subset Finset.subset_union_right fun y _ hy => hs y hy).symm

theorem cts_lc' {Y : Type} (f : Y → ℂ) (z : Y →₀ ℂ) :
    Finsupp.linearCombination ℂ f z = ∑ y ∈ z.support, z y * f y :=
  cts_lc f z _ fun y hy => by rw [Finsupp.notMem_support_iff.mp hy, zero_mul]

theorem cts_plus {Y : Type} (f g : Y → ℂ) (z : Y →₀ ℂ) :
    Finsupp.linearCombination ℂ (f + g) z = Finsupp.linearCombination ℂ f z + Finsupp.linearCombination ℂ g z := by
  rw [cts_lc', cts_lc', cts_lc', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => mul_add _ _ _

theorem cts_smul {Y : Type} (c : ℂ) (f : Y → ℂ) (z : Y →₀ ℂ) :
    Finsupp.linearCombination ℂ (c • f) z = c * Finsupp.linearCombination ℂ f z := by
  rw [cts_lc', cts_lc', Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem cts_zero {Y : Type} (z : Y →₀ ℂ) : Finsupp.linearCombination ℂ (0 : Y → ℂ) z = 0 := by
  rw [cts_lc']
  exact Finset.sum_eq_zero fun y _ => mul_zero _

theorem cts_star {Y : Type} (f : Y → ℂ) (z : Y →₀ ℂ) (hz : ∀ y, star (z y) = z y) :
    Finsupp.linearCombination ℂ (fun y => star (f y)) z = star (Finsupp.linearCombination ℂ f z) := by
  rw [cts_lc', cts_lc', star_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [star_mul', hz]

theorem cts_fin {Y : Type} (mass : Y → ℝ) (hm : ∀ y, 0 < mass y) (ker ker' : Y → (Y →₀ ℂ))
    (hsym : ∀ x y, (mass x : ℂ) * ker x y = (mass y : ℂ) * ker' y x) (f : Y → ℂ)
    (hf : (Function.support f).Finite) :
    (Function.support fun y => Finsupp.linearCombination ℂ f (ker y)).Finite := by
  classical
  refine (hf.biUnion fun z _ => (ker' z).support.finite_toSet).subset fun y hy => ?_
  have h1 : Finsupp.linearCombination ℂ f (ker y) ≠ 0 := hy
  rw [cts_lc'] at h1
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine Set.mem_iUnion₂.mpr ⟨z, right_ne_zero_of_mul hz, ?_⟩
  refine Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h0 => ?_)
  have h2 := hsym y z
  rw [h0, mul_zero] at h2
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hm y).ne') (left_ne_zero_of_mul hz) h2

theorem cts_adj {Y : Type} (mass : Y → ℝ) (ker ker' : Y → (Y →₀ ℂ))
    (hsym : ∀ x y, (mass x : ℂ) * ker x y = (mass y : ℂ) * ker' y x) (f G : Y → ℂ) (s s' : Finset Y)
    (hs : Function.support f ⊆ (s : Set Y))
    (hs' : (Function.support fun y => Finsupp.linearCombination ℂ f (ker y)) ⊆ (s' : Set Y)) :
    ∑ z ∈ s', Finsupp.linearCombination ℂ f (ker z) * ((mass z : ℂ) * G z)
      = ∑ y ∈ s, f y * ((mass y : ℂ) * Finsupp.linearCombination ℂ G (ker' y)) := by
  classical
  let U : Finset Y := s' ∪ s.biUnion fun y => (ker' y).support
  have h1 : ∑ z ∈ s', Finsupp.linearCombination ℂ f (ker z) * ((mass z : ℂ) * G z)
      = ∑ z ∈ U, Finsupp.linearCombination ℂ f (ker z) * ((mass z : ℂ) * G z) := by
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => ?_
    have h2 : Finsupp.linearCombination ℂ f (ker z) = 0 := by
      by_contra h; exact hz (Finset.mem_coe.mp (hs' h))
    rw [h2, zero_mul]
  have h3 : ∀ z, Finsupp.linearCombination ℂ f (ker z) = ∑ y ∈ s, ker z y * f y := fun z =>
    cts_lc f (ker z) s fun y hy => by
      have h2 : f y = 0 := by
        by_contra h; exact hy (Finset.mem_coe.mp (hs h))
      rw [h2, mul_zero]
  have h4 : ∀ y ∈ s, Finsupp.linearCombination ℂ G (ker' y) = ∑ z ∈ U, ker' y z * G z := fun y hy =>
    cts_lc G (ker' y) U fun z hz => by
      have h2 : ker' y z = 0 := by
        by_contra h
        exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, Finsupp.mem_support_iff.mpr h⟩))
      rw [h2, zero_mul]
  have h5 : ∑ y ∈ s, f y * ((mass y : ℂ) * Finsupp.linearCombination ℂ G (ker' y))
      = ∑ y ∈ s, f y * ((mass y : ℂ) * ∑ z ∈ U, ker' y z * G z) :=
    Finset.sum_congr rfl fun y hy => by rw [h4 y hy]
  rw [h1, h5]
  simp_rw [h3, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  linear_combination (f y * G z) * hsym z y

theorem cts_theta {Y X : Type} (V : Submodule ℂ (Y → ℂ)) (hV : ∀ f ∈ V, (Function.support f).Finite)
    (w : Y → (X →₀ ℂ)) :
    ∃ θ : V →ₗ[ℂ] (X →₀ ℂ), ∀ (f : V) (s : Finset Y), Function.support f.val ⊆ (s : Set Y) →
      θ f = ∑ y ∈ s, f.val y • w y := by
  classical
  have key : ∀ (f : V) (s : Finset Y), Function.support f.val ⊆ (s : Set Y) →
      ∑ y ∈ (hV f.val f.property).toFinset, f.val y • w y = ∑ y ∈ s, f.val y • w y := by
    intro f s hs
    refine Finset.sum_subset (fun y hy => hs ((hV f.val f.property).mem_toFinset.mp hy)) fun y _ hy => ?_
    have h2 : f.val y = 0 := by
      by_contra h; exact hy ((hV f.val f.property).mem_toFinset.mpr h)
    rw [h2, zero_smul]
  refine ⟨{ toFun := fun f => ∑ y ∈ (hV f.val f.property).toFinset, f.val y • w y
            map_add' := fun f g => ?_
            map_smul' := fun c f => ?_ }, key⟩
  · let s := (hV f.val f.property).toFinset ∪ (hV g.val g.property).toFinset
    have hf : Function.support f.val ⊆ (s : Set Y) := fun y hy =>
      Finset.mem_coe.mpr (Finset.mem_union_left _ ((hV f.val f.property).mem_toFinset.mpr hy))
    have hg : Function.support g.val ⊆ (s : Set Y) := fun y hy =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ ((hV g.val g.property).mem_toFinset.mpr hy))
    have hfg : Function.support (f+g).val ⊆ (s : Set Y) :=
      (Function.support_add f.val g.val).trans (Set.union_subset hf hg)
    rw [key f s hf, key g s hg, key (f+g) s hfg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => add_smul _ _ _
  · have hf : Function.support f.val ⊆ ((hV f.val f.property).toFinset : Set Y) := fun y hy =>
      Finset.mem_coe.mpr ((hV f.val f.property).mem_toFinset.mpr hy)
    have hcf : Function.support (c•f).val ⊆ ((hV f.val f.property).toFinset : Set Y) := fun y hy =>
      hf (right_ne_zero_of_mul (show c * f.val y ≠ 0 from hy))
    rw [key (c•f) _ hcf, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_smul _ _ _

theorem cts_sep {X : Type} (z z' : X →₀ ℂ)
    (h : ∀ F : X → ℂ, Finsupp.linearCombination ℂ F z = Finsupp.linearCombination ℂ F z') : z = z' := by
  classical
  ext x
  have h1 := h (Pi.single x 1)
  have h2 : ∀ z : X →₀ ℂ, Finsupp.linearCombination ℂ (Pi.single x 1 : X → ℂ) z = z x := by
    intro z
    rw [cts_lc _ z {x} fun y hy => by
      rw [Pi.single_eq_of_ne (fun h => hy (Finset.mem_singleton.mpr h)), mul_zero], Finset.sum_singleton,
      Pi.single_eq_same, mul_one]
  rwa [h2, h2] at h1

theorem Conjectures.LanglandsBridges.BridgeV1ConstantTermTransposeSpanning : (by
  classical
  exact
    ∀ (X I S Q : Type) [PartialOrder Q] [OrderTop Q] [Finite Q] (Y Z : Q → Type)
      [∀ q, Zero (Z q)] (deg : ∀ q, Y q → Z q)
      [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)]
      (place : S → I) (rev : S → S) (op : I → Module.End ℂ (X → ℂ))
      (act : ∀ q, MvPolynomial S ℂ →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
      (row : ∀ q, Y q → (X →₀ ℂ))
      (step : ∀ p q, p < q → Y p → (Y q →₀ ℂ))
      (mass : ∀ q, Y q → ℝ) (ker : ∀ q, S → Y q → (Y q →₀ ℂ)),
      let pair := fun (f : X → ℂ) (z : X →₀ ℂ) => Finsupp.linearCombination ℂ f z
      let C := fun q (f : X → ℂ) (y : Y q) => pair f (row q y)
      let D := fun p q (h : p < q) (f : Y q → ℂ) (x : Y p) =>
        Finsupp.linearCombination ℂ f (step p q h x)
      let cusp := fun q f => ∀ p (h : p < q), D p q h f = 0
      let T := fun q j => act q (MvPolynomial.X j)
      Function.Involutive rev →
      (∀ i f z, pair f ((MvPolynomial.X i : MvPolynomial I ℂ) • z) = pair (op i f) z) →
      (∀ x : X, ∃ y : Y ⊤, row ⊤ y = Finsupp.single x 1) →
      (∀ p q h f, D p q h (C q f) = C p f) →
      (∀ p q h x y, step p q h x y ≠ 0 →
        (∀ z, step p q h x z ≠ 0 → deg q y = deg q z) ∧ star (step p q h x y) = step p q h x y) →
      (∀ q a, ∃ s : Finset (Y q), ∀ f, cusp q f → ∀ y, deg q y = a → f y ≠ 0 → y ∈ s) →
      (∀ q y, 0 < mass q y) →
      (∀ q j f y, T q j f y = Finsupp.linearCombination ℂ f (ker q j y)) →
      (∀ q j x y, (mass q x : ℂ) * ker q j x y = (mass q y : ℂ) * ker q (rev j) y x) →
      (∀ q j f, C q (op (place j) f) = T q j (C q f)) →
      (∀ p q h j f, D p q h (T q j f) = T p j (D p q h f)) →
      ∃ (V : ∀ q, Submodule ℂ (Y q → ℂ)) (θ : ∀ q, ↥(V q) →ₗ[ℂ] (X →₀ ℂ)),
        (∀ q f, Iff (f ∈ V q) (cusp q f ∧ (Function.support f).Finite)) ∧
        (∀ q, ∀ f ∈ V q, (∀ p, act q p f ∈ V q) ∧
          ∀ a, (fun y => if deg q y = a then f y else 0) ∈ V q) ∧
        (∀ q, ∃ A : Finset (Y q), ∀ f ∈ V q, ∀ y, deg q y = 0 → f y ≠ 0 → y ∈ A) ∧
        (∀ q (f : ↥(V q)) (s : Finset (Y q)), Function.support f.val ⊆ (s : Set (Y q)) →
          θ q f = ∑ y ∈ s, ((mass q y : ℂ) * f.val y) • row q y) ∧
        (∀ q p (f g : ↥(V q)), g.val = act q p f.val →
          θ q g = (MvPolynomial.rename (fun j => place (rev j)) p) • θ q f) ∧
        (∀ f : X → ℂ, f ≠ 0 → ∃ (q : Q) (a : Z q) (v : ↥(V q)),
          (∀ y, v.val y = if deg q y = a then star (C q f y) else 0) ∧
          0 < (pair f (θ q v)).re) ∧
        Submodule.span ℂ (⋃ q, Set.range (θ q)) = ⊤) := by
  classical
  intro X I S Q _ _ _ Y Z _ deg _ _ place rev op act row step mass ker pair C D cusp T hrev hop htop hDC hstep hfin
    hmass hker hsym hCT hDT
  have hD : ∀ p q h f x, D p q h f x = Finsupp.linearCombination ℂ f (step p q h x) := fun _ _ _ _ _ => rfl
  let V : ∀ q, Submodule ℂ (Y q → ℂ) := fun q =>
    Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk {f | cusp q f ∧ (Function.support f).Finite}
      (fun {f g} hf hg => ⟨fun p h => funext fun x => by
          rw [hD, cts_plus, ← hD, ← hD, hf.1 p h, hg.1 p h]; exact zero_add _,
        (hf.2.union hg.2).subset (Function.support_add f g)⟩))
      ⟨fun p h => funext fun x => cts_zero _, by
        rw [Function.support_zero]; exact Set.finite_empty⟩)
      (fun c f hf => ⟨fun p h => funext fun x => by
          rw [hD, cts_smul, ← hD, hf.1 p h]; exact mul_zero _,
        hf.2.subset fun y hy => right_ne_zero_of_mul (show c * f y ≠ 0 from hy)⟩)
  have hVm : ∀ q f, f ∈ V q ↔ (cusp q f ∧ (Function.support f).Finite) := fun _ _ => Iff.rfl
  choose θ hθ using fun q => cts_theta (V q) (fun f hf => hf.2) (fun y => (mass q y : ℂ) • row q y)
  have hC : ∀ q f y, C q f y = Finsupp.linearCombination ℂ f (row q y) := fun _ _ _ => rfl
  have hpair : ∀ q (F : X → ℂ) (f : V q) (s : Finset (Y q)), Function.support f.val ⊆ (s : Set (Y q)) →
      pair F (θ q f) = ∑ y ∈ s, f.val y * ((mass q y : ℂ) * C q F y) := by
    intro q F f s hs
    change Finsupp.linearCombination ℂ F (θ q f) = _
    rw [hθ q f s hs, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hC]
  have hTfun : ∀ q j f, T q j f = fun y => Finsupp.linearCombination ℂ f (ker q j y) := fun q j f =>
    funext fun y => hker q j f y
  have hTV : ∀ q j, ∀ f ∈ V q, T q j f ∈ V q := by
    intro q j f hf
    refine ⟨fun p h => ?_, ?_⟩
    · rw [hDT, hf.1 p h, map_zero]
    · rw [hTfun]
      exact cts_fin (mass q) (hmass q) (ker q j) (ker q (rev j)) (hsym q j) f hf.2
  have hactC : ∀ q c f, act q (MvPolynomial.C c) f = c • f := by
    intro q c f
    rw [MvPolynomial.algHom_C, Module.algebraMap_end_apply]
  have hactV : ∀ q p, ∀ f ∈ V q, act q p f ∈ V q := by
    intro q p
    induction p using MvPolynomial.induction_on with
    | C c => intro f hf; rw [hactC]; exact (V q).smul_mem c hf
    | add p p' h h' => intro f hf; rw [map_add, LinearMap.add_apply]; exact (V q).add_mem (h f hf) (h' f hf)
    | mul_X p j h => intro f hf; rw [map_mul, Module.End.mul_apply]; exact h _ (hTV q j f hf)
  have htr : ∀ q (a : Z q) f, cusp q f → cusp q (fun y => if deg q y = a then f y else 0) := by
    intro q a f hf p h
    funext x
    rw [hD]
    by_cases hx : ∃ y, step p q h x y ≠ 0 ∧ deg q y = a
    · obtain ⟨y, hy, hya⟩ := hx
      have h1 := congrFun (hf p h) x
      rw [hD, cts_lc'] at h1
      rw [cts_lc']
      refine Eq.trans (Finset.sum_congr rfl fun z hz => ?_) h1
      rw [if_pos]
      rw [← hya]
      exact ((hstep p q h x y hy).1 z (Finsupp.mem_support_iff.mp hz)).symm
    · rw [cts_lc']
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [if_neg fun hza => hx ⟨z, Finsupp.mem_support_iff.mp hz, hza⟩, mul_zero]
  have hthT : ∀ q j (f g : V q), g.val = T q j f.val →
      θ q g = (MvPolynomial.X (place (rev j)) : MvPolynomial I ℂ) • θ q f := by
    intro q j f g hg
    refine cts_sep _ _ fun F => ?_
    have h1 := hop (place (rev j)) F (θ q f)
    refine Eq.trans ?_ h1.symm
    have hfs : Function.support f.val ⊆ (f.property.2.toFinset : Set (Y q)) := fun y hy =>
      Finset.mem_coe.mpr (f.property.2.mem_toFinset.mpr hy)
    have hgs : Function.support g.val ⊆ (g.property.2.toFinset : Set (Y q)) := fun y hy =>
      Finset.mem_coe.mpr (g.property.2.mem_toFinset.mpr hy)
    refine (hpair q F g _ hgs).trans (Eq.trans ?_ (hpair q _ f _ hfs).symm)
    have h2 := cts_adj (mass q) (ker q j) (ker q (rev j)) (hsym q j) f.val (C q F) f.property.2.toFinset
      g.property.2.toFinset hfs (by rw [← hTfun, ← hg]; exact hgs)
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (h2.trans (Finset.sum_congr rfl fun y _ => ?_))
    · rw [hg, hTfun]
    · rw [hCT, hTfun]
  have hthA : ∀ q p (f g : V q), g.val = act q p f.val →
      θ q g = (MvPolynomial.rename (fun j => place (rev j)) p) • θ q f := by
    intro q p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro f g hg
      have h1 : g = c • f := Subtype.ext (hg.trans (hactC q c f.val))
      rw [h1, map_smul, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    | add p p' h h' =>
      intro f g hg
      have h1 : g = (⟨act q p f.val, hactV q p _ f.property⟩ : V q) + ⟨act q p' f.val, hactV q p' _ f.property⟩ :=
        Subtype.ext (hg.trans (by rw [map_add]; rfl))
      rw [h1, map_add, h f ⟨act q p f.val, hactV q p _ f.property⟩ rfl, h' f ⟨act q p' f.val, hactV q p' _ f.property⟩ rfl, map_add, add_smul]
    | mul_X p j h =>
      intro f g hg
      have h1 : g.val = act q p (⟨T q j f.val, hTV q j _ f.property⟩ : V q).val :=
        hg.trans (by rw [map_mul]; rfl)
      rw [h _ g h1, hthT q j f _ rfl, map_mul, MvPolynomial.rename_X, mul_smul]
  have hpos : ∀ f : X → ℂ, f ≠ 0 → ∃ (q : Q) (a : Z q) (v : ↥(V q)),
      (∀ y, v.val y = if deg q y = a then star (C q f y) else 0) ∧ 0 < (pair f (θ q v)).re := by
    intro f hf
    have hne : {q | C q f ≠ 0}.Nonempty := by
      refine ⟨⊤, fun h0 => hf (funext fun x => ?_)⟩
      obtain ⟨y, hy⟩ := htop x
      have h1 := congrFun h0 y
      rw [hC, hy, Finsupp.linearCombination_single, one_smul] at h1
      exact h1
    obtain ⟨q, hq, hmin⟩ := (Set.toFinite {q | C q f ≠ 0}).exists_minimal hne
    have hcz : ∀ p, p < q → C p f = 0 := by
      intro p hp
      by_contra h
      exact absurd (hmin h hp.le) (not_le_of_gt hp)
    have hcu : cusp q (fun y => star (C q f y)) := by
      intro p h
      funext x
      rw [hD, cts_star, ← hD p q h (C q f) x, hDC, hcz p h]
      · exact star_zero _
      · intro y
        by_cases hy : step p q h x y = 0
        · rw [hy, star_zero]
        · exact (hstep p q h x y hy).2
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hq
    have hvc := htr q (deg q y₀) _ hcu
    obtain ⟨s, hs⟩ := hfin q (deg q y₀)
    have hsup : Function.support (fun y => if deg q y = deg q y₀ then star (C q f y) else 0) ⊆ (s : Set (Y q)) := by
      intro y hy
      have hy' : (if deg q y = deg q y₀ then star (C q f y) else 0) ≠ 0 := hy
      by_cases hd : deg q y = deg q y₀
      · rw [if_pos hd] at hy'
        exact Finset.mem_coe.mpr (hs _ hcu y hd hy')
      · rw [if_neg hd] at hy'
        exact absurd rfl hy'
    refine ⟨q, deg q y₀, ⟨_, hvc, s.finite_toSet.subset hsup⟩, fun _ => rfl, ?_⟩
    rw [hpair q f _ s hsup, Complex.re_sum]
    have hterm : ∀ y, ((if deg q y = deg q y₀ then star (C q f y) else 0) * ((mass q y : ℂ) * C q f y)).re
        = if deg q y = deg q y₀ then mass q y * Complex.normSq (C q f y) else 0 := by
      intro y
      split_ifs
      · have h1 : star (C q f y) * ((mass q y : ℂ) * C q f y) = ((mass q y * Complex.normSq (C q f y) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
          exact mul_left_comm _ _ _
        rw [h1, Complex.ofReal_re]
      · rw [zero_mul, Complex.zero_re]
    refine Finset.sum_pos' (fun y _ => ?_) ⟨y₀, hs _ hcu y₀ rfl (star_ne_zero.mpr hy₀), ?_⟩
    · refine le_of_le_of_eq ?_ (hterm y).symm
      split_ifs
      · exact mul_nonneg (hmass q y).le (Complex.normSq_nonneg _)
      · exact le_rfl
    · refine lt_of_lt_of_eq ?_ (hterm y₀).symm
      rw [if_pos rfl]
      exact mul_pos (hmass q y₀) (Complex.normSq_pos.mpr hy₀)
  refine ⟨V, θ, hVm, fun q f hf => ⟨fun p => hactV q p f hf, fun a => ⟨htr q a f hf.1, hf.2.subset fun y hy h0 => ?_⟩⟩,
    fun q => ?_, fun q f s hs => ?_, hthA, hpos, ?_⟩
  · refine hy ?_
    change (if deg q y = a then f y else 0) = 0
    rw [h0, ite_self]
  · obtain ⟨s, hs⟩ := hfin q 0
    exact ⟨s, fun f hf y hy hfy => hs f hf.1 y hy hfy⟩
  · rw [hθ q f s hs]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, mul_comm]
  · by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hφp : ∀ z, φ z = pair (fun x => φ (Finsupp.single x 1)) z := by
      intro z
      have h1 : φ = Finsupp.linearCombination ℂ (fun x => φ (Finsupp.single x 1)) := by
        refine Finsupp.lhom_ext fun x c => ?_
        rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact congrArg (fun ψ => ψ z) h1
    have hf0 : (fun x => φ (Finsupp.single x 1)) ≠ 0 := by
      intro h0
      refine hφ (LinearMap.ext fun z => ?_)
      rw [hφp, h0]
      exact cts_zero z
    obtain ⟨q, a, v, -, hv⟩ := hpos _ hf0
    rw [← hφp] at hv
    have h2 : φ (θ q v) = 0 := hle (Submodule.subset_span (Set.mem_iUnion.mpr ⟨q, v, rfl⟩))
    rw [h2, Complex.zero_re] at hv
    exact lt_irrefl _ hv
