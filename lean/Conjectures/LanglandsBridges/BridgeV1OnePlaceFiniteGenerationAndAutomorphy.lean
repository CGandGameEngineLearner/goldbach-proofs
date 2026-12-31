import Mathlib

theorem Opf.lat {A R T W : Type} [CommRing A] [CommRing R] [CommRing T] [Group W] [Finite W] [MulSemiringAction W T]
    [Algebra A R] [Algebra A T] [SMulCommClass W A T] [Algebra.IsInvariant A T W] (inc : R →ₐ[A] T)
    (hinc : Function.Injective inc) {r : ℕ} (L : Multiplicative (Fin r → ℤ) →* R) :
    ∃ R0 : Subalgebra A R, Module.Finite A R0 ∧ (∀ z, L z ∈ R0) ∧ R0 ≤ Algebra.adjoin A (Set.range L) := by
  have hint : ∀ z, IsIntegral A (L z) := fun z =>
    (isIntegral_algHom_iff inc hinc).mp (Algebra.IsInvariant.isIntegral A T W |>.isIntegral _)
  let s : Set R := Set.range (fun i : Fin r => L (Multiplicative.ofAdd (Pi.single i 1))) ∪
    Set.range (fun i : Fin r => L (Multiplicative.ofAdd (-Pi.single i 1)))
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hsL : s ⊆ Set.range L := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
  have hfg := fg_adjoin_of_finite (R := A) hs (fun x hx => by
    obtain ⟨z, rfl⟩ := hsL hx
    exact hint z)
  let H : AddSubgroup (Fin r → ℤ) := AddSubgroup.ofSub
    {z | L (Multiplicative.ofAdd z) ∈ Algebra.adjoin A s ∧ L (Multiplicative.ofAdd (-z)) ∈ Algebra.adjoin A s}
    ⟨0, by
      have h1 : L (Multiplicative.ofAdd (0 : Fin r → ℤ)) = 1 := map_one L
      refine ⟨?_, ?_⟩
      · rw [h1]; exact Subalgebra.one_mem _
      · rw [neg_zero, h1]; exact Subalgebra.one_mem _⟩ (by
    rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [ofAdd_add, map_mul]; exact Subalgebra.mul_mem _ h1 h4
    · rw [neg_add, neg_neg, ofAdd_add, map_mul]; exact Subalgebra.mul_mem _ h2 h3)
  have hH : ∀ z : Fin r → ℤ, z ∈ H := by
    intro z
    rw [pi_eq_sum_univ' z]
    refine H.sum_mem fun i _ => H.zsmul_mem ?_ _
    exact ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  exact ⟨Algebra.adjoin A s, Module.Finite.iff_fg.mpr hfg, fun z => (hH (Multiplicative.toAdd z)).1, Algebra.adjoin_mono hsL⟩

theorem Opf.gen {A R F : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup F] [Module R F] [Module A F]
    [IsScalarTower A R F] (R0 : Subalgebra A R) [Module.Finite A R0] (V : Submodule A F) (s : Finset F)
    (hs : ∀ v ∈ s, v ∈ V) (hV : ∀ r ∈ R0, ∀ v ∈ V, r • v ∈ V) (hg : ∀ f ∈ V, f ∈ Submodule.span R0 (s : Set F)) :
    V.FG := by
  let N := Submodule.span R0 (s : Set F)
  have h1 : Module.Finite R0 N := Module.Finite.iff_fg.mpr ⟨s, rfl⟩
  have h2 : Module.Finite A N := Module.Finite.trans R0 N
  have h4 : ∀ x ∈ Submodule.span R0 (s : Set F), x ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact hs x h
    | zero => exact V.zero_mem
    | add x y hx hy h h' => exact V.add_mem h h'
    | smul r x hx h => exact hV r.1 r.2 x h
  have h3 : V = N.restrictScalars A := le_antisymm hg h4
  rw [h3]
  exact Module.Finite.iff_fg.mp h2

theorem Opf.chars {B Z : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B] [Group Z] (L : Z →* B) :
    ∃ (b : ℕ) (χ : Fin b → (Z →* ℂˣ)), ∀ a : Fin b → Z,
      (List.ofFn fun i => L (a i) - algebraMap ℂ B (χ i (a i))).prod = 0 := by
  have one : ∀ p : PrimeSpectrum B, ∃ χ : Z →* ℂˣ, ∀ a, L a - algebraMap ℂ B (χ a) ∈ p.asIdeal := by
    intro p
    have := p.isPrime
    have h1 : Function.Bijective (algebraMap ℂ (B ⧸ p.asIdeal)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e := RingEquiv.ofBijective _ h1
    let f : Z →* ℂ := ((e.symm : (B ⧸ p.asIdeal) →* ℂ).comp (Ideal.Quotient.mk p.asIdeal : B →* _)).comp L
    refine ⟨f.toHomUnits, fun a => ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact (e.apply_symm_apply (Ideal.Quotient.mk p.asIdeal (L a))).symm
  have key : ∀ l : List (PrimeSpectrum B), ∃ (b : ℕ) (χ : Fin b → (Z →* ℂˣ)), ∀ a : Fin b → Z,
      (List.ofFn fun i => L (a i) - algebraMap ℂ B (χ i (a i))).prod ∈ (l.map PrimeSpectrum.asIdeal).prod := by
    intro l
    induction l with
    | nil =>
      refine ⟨0, fun i => i.elim0, fun a => ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
    | cons p l ih =>
      obtain ⟨b, χ, h⟩ := ih
      obtain ⟨χ0, h0⟩ := one p
      refine ⟨b + 1, Fin.cons χ0 χ, fun a => ?_⟩
      rw [List.ofFn_succ, List.prod_cons, List.map_cons, List.prod_cons]
      exact Ideal.mul_mem_mul (h0 _) (h fun i => a i.succ)
  have : IsNoetherianRing B := isNoetherian_of_isNoetherianRing_of_finite ℂ B |> fun h => isNoetherian_of_tower ℂ h
  obtain ⟨Z0, hZ⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le B (⊥ : Ideal B)
  obtain ⟨b, χ, h⟩ := key Z0.toList
  refine ⟨b, χ, fun a => ?_⟩
  have h2 : (Z0.toList.map PrimeSpectrum.asIdeal).prod = (Z0.map PrimeSpectrum.asIdeal).prod := by
    conv_rhs => rw [← Multiset.coe_toList Z0]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have h3 := hZ (h2 ▸ h a)
  exact h3

theorem Opf.kill {A R F Z : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
    [AddCommGroup F] [Module ℂ F] [Module R F] [Module A F] [IsScalarTower A R F] [IsScalarTower ℂ R F] [Group Z]
    (R0 : Subalgebra A R) [Module.Finite A R0] (L : Z →* R) (hL : ∀ z, L z ∈ R0) (E : Submodule ℂ F) [FiniteDimensional ℂ E]
    (g : F) (hg : g ∈ E) (hE : ∀ (p : A), ∀ e ∈ E, p • e ∈ E) :
    ∃ (b : ℕ) (χ : Fin b → (Z →* ℂˣ)), ∀ a : Fin b → Z,
      (List.ofFn fun i => L (a i) - algebraMap ℂ R (χ i (a i))).prod • g = 0 := by
  classical
  let φ : R0 →ₗ[R0] F := LinearMap.toSpanSingleton R0 F g
  let K : Ideal R0 := LinearMap.ker φ
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A R0).FG)
  let m : R0 → F →ₗ[ℂ] F := fun u =>
    { toFun := fun x => u.1 • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun c x => smul_comm _ _ _ }
  let N : Submodule ℂ F := s.sup fun u => E.map (m u)
  have hN : FiniteDimensional ℂ N := Submodule.finiteDimensional_finset_sup s _
  have hφ : ∀ r : R0, φ r ∈ N := by
    intro r
    have hr : r ∈ Submodule.span A (s : Set R0) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp hr
    rw [map_sum]
    refine N.sum_mem fun u hu => ?_
    refine (Finset.le_sup (f := fun u => E.map (m u)) hu) ⟨c u • g, hE _ _ hg, ?_⟩
    change u.1 • c u • g = (c u • u.1) • g
    rw [smul_comm, smul_assoc]
  let ψ : (R0 ⧸ K) →ₗ[ℂ] N := LinearMap.codRestrict N ((K.liftQ φ le_rfl).restrictScalars ℂ) (by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
    exact hφ r)
  have hψ : Function.Injective ψ := by
    intro x y h
    have h1 : Function.Injective (K.liftQ φ le_rfl) := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    exact h1 (congrArg Subtype.val h)
  have hfin : Module.Finite ℂ (R0 ⧸ K) := Module.Finite.of_injective ψ hψ
  let L0 : Z →* R0 := L.codRestrict R0 hL
  obtain ⟨b, χ, h⟩ := Opf.chars ((Ideal.Quotient.mk K : R0 →* (R0 ⧸ K)).comp L0)
  refine ⟨b, χ, fun a => ?_⟩
  have h1 : Ideal.Quotient.mk K (List.ofFn fun i => L0 (a i) - algebraMap ℂ R0 (χ i (a i))).prod = 0 := by
    rw [map_list_prod, List.map_ofFn, ← h a]
    rfl
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 : (List.ofFn fun i => L0 (a i) - algebraMap ℂ R0 (χ i (a i))).prod.1 • g = 0 := h1
  have h3 : R0.val (List.ofFn fun i => L0 (a i) - algebraMap ℂ R0 (χ i (a i))).prod =
      (List.ofFn fun i => L (a i) - algebraMap ℂ R (χ i (a i))).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [← h3]
  exact h2

theorem Opf.V {A R Y : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
    {r : ℕ} (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (L : Multiplicative (Fin r → ℤ) →* R)
    (R0 : Subalgebra A R) [Module.Finite A R0] (hL : ∀ z, L z ∈ R0) (hR0 : R0 ≤ Algebra.adjoin A (Set.range L))
    (V : Submodule ℂ (Y → ℂ)) (deg : Y → Fin r → ℤ) (shift : (Fin r → ℤ) → Y → Y)
    (hdeg : ∀ a y, deg (shift a y) = a + deg y)
    (htr : ∀ a f y, ρ (L (Multiplicative.ofAdd a)) f y = 0 ↔ f (shift a y) = 0)
    (hV : ∀ f ∈ V, (Function.support f).Finite ∧ (∀ a, ρ (L (Multiplicative.ofAdd a)) f ∈ V) ∧
      (∀ p, ρ (algebraMap A R p) f ∈ V) ∧ (fun y => if deg y = 0 then f y else 0) ∈ V)
    (A0 : Finset Y) (hA : ∀ f ∈ V, ∀ y, deg y = 0 → f y ≠ 0 → y ∈ A0) :
    ∃ s : Finset (Y → ℂ), (∀ v ∈ s, v ∈ V) ∧ ∀ f ∈ V, ∃ c : (Y → ℂ) → A, f = ∑ v ∈ s, ρ (algebraMap A R (c v)) v := by
  classical
  letI i1 : Module R (Y → ℂ) := Module.compHom _ ρ.toRingHom
  letI i2 : Module A (Y → ℂ) := Module.compHom _ (algebraMap A R)
  have hR : ∀ (r : R) (f : Y → ℂ), r • f = ρ r f := fun _ _ => rfl
  have hA' : ∀ (r : A) (f : Y → ℂ), r • f = ρ (algebraMap A R r) f := fun _ _ => rfl
  haveI i3 : IsScalarTower A R (Y → ℂ) := ⟨fun a r f => by
    rw [hR, hA', hR, Algebra.smul_def, map_mul]; rfl⟩
  let V0 : Submodule ℂ (Y → ℂ) := V ⊓ Submodule.pi ((A0 : Set Y)ᶜ) (fun _ => ⊥)
  have hV0 : ∀ f, f ∈ V0 ↔ f ∈ V ∧ ∀ y, y ∉ A0 → f y = 0 := by
    intro f
    rw [Submodule.mem_inf, Submodule.mem_pi]
    rfl
  have hfin : Module.Finite ℂ V0 := by
    refine Module.Finite.of_injective ((LinearMap.funLeft ℂ ℂ (Subtype.val : A0 → Y)).comp V0.subtype) ?_
    intro f g h
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ A0
    · exact congrFun h ⟨y, hy⟩
    · rw [((hV0 _).mp f.2).2 y hy, ((hV0 _).mp g.2).2 y hy]
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfin
  have hsV : ∀ v ∈ s, v ∈ V := fun v hv => ((hV0 v).mp (hs ▸ Submodule.subset_span hv)).1
  let VA : Submodule A (Y → ℂ) := { V.toAddSubmonoid with smul_mem' := fun p f hf => (hV f hf).2.2.1 p }
  have hstab : ∀ r ∈ R0, ∀ v ∈ VA, r • v ∈ VA := by
    intro r hr0
    have hr := hR0 hr0
    clear hr0
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact fun v hv => (hV v hv).2.1 (Multiplicative.toAdd z)
    | algebraMap p => exact fun v hv => (hV v hv).2.2.1 p
    | add x y _ _ hx hy =>
      intro v hv
      rw [add_smul]
      exact VA.add_mem (hx v hv) (hy v hv)
    | mul x y _ _ hx hy =>
      intro v hv
      rw [mul_smul]
      exact hx _ (hy v hv)
  have hspan : ∀ f ∈ V0, f ∈ Submodule.span R0 (s : Set (Y → ℂ)) := by
    intro f hf
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span h
    | zero => exact Submodule.zero_mem _
    | add x y _ _ h h' => exact Submodule.add_mem _ h h'
    | smul c x _ h =>
      have h1 : c • x = (algebraMap A R0 (algebraMap ℂ A c)) • x := by
        change c • x = ρ (algebraMap A R (algebraMap ℂ A c)) x
        rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
        rfl
      rw [h1]
      exact Submodule.smul_mem _ _ h
  have hg : ∀ f ∈ VA, f ∈ Submodule.span R0 (s : Set (Y → ℂ)) := by
    intro f hf
    obtain ⟨hf1, hf2, -, -⟩ := hV f hf
    let P : (Fin r → ℤ) → (Y → ℂ) := fun a => fun y => if deg y = 0 then ρ (L (Multiplicative.ofAdd a)) f y else 0
    have hP : ∀ a, P a ∈ V0 := by
      intro a
      have h1 : P a ∈ V := (hV _ (hf2 a)).2.2.2
      refine (hV0 _).mpr ⟨h1, fun y hy => ?_⟩
      by_contra hne
      by_cases hd : deg y = 0
      · exact hy (hA _ h1 y hd hne)
      · exact hne (ite_eq_right hd)
    have hinv : ∀ a, ρ (L (Multiplicative.ofAdd (-a))) (ρ (L (Multiplicative.ofAdd a)) f) = f := by
      intro a
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one]
      rfl
    have hcomp : ∀ a y, ρ (L (Multiplicative.ofAdd (-a))) (P a) y = if deg y = a then f y else 0 := by
      intro a y
      split_ifs with h
      · have h1 : ρ (L (Multiplicative.ofAdd (-a))) (ρ (L (Multiplicative.ofAdd a)) f - P a) y = 0 := by
          rw [htr, Pi.sub_apply, sub_eq_zero]
          refine (ite_eq_left ?_).symm
          rw [hdeg, h, neg_add_cancel]
        rw [map_sub, hinv, Pi.sub_apply, sub_eq_zero] at h1
        exact h1.symm
      · rw [htr]
        refine ite_eq_right ?_
        rw [hdeg]
        intro h2
        exact h (neg_add_eq_zero.mp h2).symm
    have hsum : f = ∑ a ∈ hf1.toFinset.image deg, (⟨L (Multiplicative.ofAdd (-a)), hL _⟩ : R0) • P a := by
      funext y
      rw [Finset.sum_apply]
      change f y = ∑ a ∈ hf1.toFinset.image deg, ρ (L (Multiplicative.ofAdd (-a))) (P a) y
      simp only [hcomp]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (Finset.mem_image_of_mem _ (hf1.mem_toFinset.mpr hne))
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hspan _ (hP a))
  obtain ⟨s', hs'⟩ := Opf.gen R0 VA s hsV hstab hg
  refine ⟨s', fun v hv => ?_, fun f hf => ?_⟩
  · have : v ∈ VA := hs' ▸ Submodule.subset_span hv
    exact this
  · have h1 : f ∈ Submodule.span A (s' : Set (Y → ℂ)) := by rw [hs']; exact hf
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
    exact ⟨c, hc.symm⟩

theorem Opf.kill' {A R Y Z : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
    [Group Z] (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (L : Z →* R)
    (R0 : Subalgebra A R) [Module.Finite A R0] (hL : ∀ z, L z ∈ R0) (E : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ E]
    (g : Y → ℂ) (hg : g ∈ E) (hE : ∀ (p : A), ∀ e ∈ E, ρ (algebraMap A R p) e ∈ E) :
    ∃ (b : ℕ) (χ : Fin b → (Z →* ℂˣ)), ∀ a : Fin b → Z,
      (List.ofFn fun i => ρ (L (a i)) - (χ i (a i) : ℂ) • (1 : Module.End ℂ (Y → ℂ))).prod g = 0 := by
  letI i1 : Module R (Y → ℂ) := Module.compHom _ ρ.toRingHom
  letI i2 : Module A (Y → ℂ) := Module.compHom _ (algebraMap A R)
  have hR : ∀ (r : R) (f : Y → ℂ), r • f = ρ r f := fun _ _ => rfl
  have hA' : ∀ (r : A) (f : Y → ℂ), r • f = ρ (algebraMap A R r) f := fun _ _ => rfl
  haveI i3 : IsScalarTower A R (Y → ℂ) := ⟨fun a r f => by
    rw [hR, hA', hR, Algebra.smul_def, map_mul]; rfl⟩
  haveI i4 : IsScalarTower ℂ R (Y → ℂ) := ⟨fun a r f => by
    rw [hR, hR, map_smul]; rfl⟩
  obtain ⟨b, χ, h⟩ := Opf.kill R0 L hL E g hg hE
  refine ⟨b, χ, fun a => ?_⟩
  have h1 := h a
  rw [hR, map_list_prod, List.map_ofFn] at h1
  rw [← h1]
  congr 3
  funext i
  change _ = ρ (L (a i) - algebraMap ℂ R (χ i (a i)))
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one]


theorem Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy : (by
  classical
  exact
    ∀ (G I X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G) (cl : G → X)
      (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ))
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)],
      (∀ i f, fixed f → fixed (op i f)) →
      ∀ (S : Type) (place dual : S → I) (Q : Type) [Finite Q] (r : Q → ℕ)
        (Y R T W : Q → Type) [∀ q, CommRing (R q)] [∀ q, CommRing (T q)]
        [∀ q, Group (W q)] [∀ q, Finite (W q)] [∀ q, MulSemiringAction (W q) (T q)]
        [∀ q, Algebra ℂ (R q)] [∀ q, Algebra (MvPolynomial S ℂ) (R q)]
        [∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q)]
        [∀ q, Algebra (MvPolynomial S ℂ) (T q)]
        [∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q)]
        [∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (C : ∀ q, (G → ℂ) →ₗ[ℂ] (Y q → ℂ))
        (V : ∀ q, Submodule ℂ (Y q → ℂ)) (θ : ∀ q, ↥(V q) →ₗ[ℂ] (X →₀ ℂ))
        (deg : ∀ q, Y q → Z q) (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      (∀ q, Function.Injective (inc q)) →
      (∀ q a y, deg q (shift q a y) = a + deg q y) →
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) →
      (∀ q, ∀ f ∈ V q, (Function.support f).Finite ∧
        (∀ a, tr q a f ∈ V q) ∧ (∀ p, act q p f ∈ V q) ∧
        (fun y => if deg q y = 0 then f y else 0) ∈ V q) →
      (∀ q, ∃ A : Finset (Y q), ∀ f ∈ V q, ∀ y, deg q y = 0 → f y ≠ 0 → y ∈ A) →
      (∀ q p (f h : ↥(V q)), h.val = act q p f.val →
        θ q h = (MvPolynomial.rename dual p) • θ q f) →
      (Submodule.span ℂ (⋃ q, Set.range (θ q)) = ⊤) →
      (∀ q j f, fixed f → C q (op (place j) f) = act q (MvPolynomial.X j) (C q f)) →
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q f) = 0) → f ∈ B) →
      (∃ A : Finset (X →₀ ℂ), ∀ z : X →₀ ℂ, ∃ p : (X →₀ ℂ) → MvPolynomial S ℂ,
        z = ∑ a ∈ A, (MvPolynomial.rename dual (p a)) • a) ∧
      Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ) ∧
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B)) := by
  intro G I X _ _ _ _ Γ J cl σ B n g w fixed op _ _ hop S place dual Q _ r Y R T W _ _ _ _ _ _ _ _ _ _ _ Z inc ρ L C V θ deg shift
    tr act hinc hdeg htr hV hA hθ hspan hC hB
  classical
  have := Fintype.ofFinite Q
  choose R0 hR0 hL hle using fun q => Opf.lat (W := W q) (inc q) (hinc q) (L q)
  choose A0 hA0 using hA
  choose s hsV hs using fun q => haveI := hR0 q
    Opf.V (ρ q) (L q) (R0 q) (hL q) (hle q) (V q) (deg q) (shift q) (hdeg q) (htr q) (hV q) (A0 q) (hA0 q)
  letI j1 : Module (MvPolynomial S ℂ) (X →₀ ℂ) :=
    Module.compHom _ (MvPolynomial.rename dual : MvPolynomial S ℂ →ₐ[ℂ] MvPolynomial I ℂ).toRingHom
  have hj : ∀ (p : MvPolynomial S ℂ) (z : X →₀ ℂ), p • z = (MvPolynomial.rename dual p) • z := fun _ _ => rfl
  haveI j2 : IsScalarTower ℂ (MvPolynomial S ℂ) (X →₀ ℂ) := ⟨fun c p z => by
    rw [hj, hj, map_smul, smul_assoc]⟩
  let Θ : Finset (X →₀ ℂ) := Finset.univ.biUnion fun q => (s q).attach.image fun v => θ q ⟨v.1, hsV q v.1 v.2⟩
  have hmem : ∀ z : X →₀ ℂ, z ∈ Submodule.span (MvPolynomial S ℂ) (Θ : Set (X →₀ ℂ)) := by
    intro z
    have hz : z ∈ Submodule.span ℂ (⋃ q, Set.range (θ q)) := by rw [hspan]; exact Submodule.mem_top
    refine (Submodule.span_le (p := (Submodule.span (MvPolynomial S ℂ) (Θ : Set (X →₀ ℂ))).restrictScalars ℂ)).mpr ?_ hz
    intro y hy
    obtain ⟨q, f, rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨c, hc⟩ := hs q f.1 f.2
    have h1 : f = ∑ v ∈ (s q).attach, (⟨act q (c v.1) v.1, (hV q v.1 (hsV q v.1 v.2)).2.2.1 (c v.1)⟩ : ↥(V q)) := by
      apply Subtype.ext
      rw [hc, Submodule.coe_sum]
      exact (Finset.sum_attach (s q) fun v => ρ q (algebraMap (MvPolynomial S ℂ) (R q) (c v)) v).symm
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [hθ q (c v.1) ⟨v.1, hsV q v.1 v.2⟩ _ rfl]
    change c v.1 • θ q ⟨v.1, hsV q v.1 v.2⟩ ∈ Submodule.span (MvPolynomial S ℂ) (Θ : Set (X →₀ ℂ))
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, rfl⟩⟩
  have hgen : ∀ z : X →₀ ℂ, ∃ p : (X →₀ ℂ) → MvPolynomial S ℂ, z = ∑ a ∈ Θ, (MvPolynomial.rename dual (p a)) • a := by
    intro z
    obtain ⟨p, -, hp⟩ := Submodule.mem_span_finset.mp (hmem z)
    exact ⟨p, hp.symm⟩
  refine ⟨⟨Θ, hgen⟩, ⟨Θ, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, hp⟩ := hgen z
    rw [hp]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)
  · rintro f hf ⟨D, hD, hfD, hDop⟩
    refine hB f hf fun q => ?_
    let Fx : Submodule ℂ (G → ℂ) :=
      (⨅ (γ : ↥Γ) (a : G), LinearMap.ker ((LinearMap.proj (γ.val * a) : (G → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj a)) ⊓
        ⨅ j : ↥J, LinearMap.ker (σ j.val - 1)
    have hFx : ∀ h, h ∈ Fx ↔ fixed h := by
      intro h
      rw [Submodule.mem_inf]
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun γ hγ a => sub_eq_zero.mp (h1 ⟨γ, hγ⟩ a), fun j hj => sub_eq_zero.mp (h2 ⟨j, hj⟩)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun γ a => sub_eq_zero.mpr (h1 γ.1 γ.2 a), fun j => sub_eq_zero.mpr (h2 j.1 j.2)⟩
    let D' := D ⊓ Fx
    have hD' : FiniteDimensional ℂ D' := Submodule.finiteDimensional_inf_left D Fx
    let E := D'.map (C q)
    have hE : ∀ (p : MvPolynomial S ℂ), ∀ e ∈ E, ρ q (algebraMap (MvPolynomial S ℂ) (R q) p) e ∈ E := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        intro e he
        have h1 : algebraMap (MvPolynomial S ℂ) (R q) (MvPolynomial.C c) = algebraMap ℂ (R q) c :=
          (IsScalarTower.algebraMap_apply ℂ (MvPolynomial S ℂ) (R q) c).symm
        rw [h1, AlgHom.commutes]
        exact E.smul_mem c he
      | add p p' h h' =>
        intro e he
        rw [map_add, map_add]
        exact E.add_mem (h e he) (h' e he)
      | mul_X p j h =>
        intro e he
        rw [map_mul, map_mul]
        refine h _ ?_
        obtain ⟨u, hu, rfl⟩ := he
        have hu2 := (hFx u).mp hu.2
        exact ⟨op (place j) u, ⟨hDop _ _ hu.1, (hFx _).mpr (hop _ _ hu2)⟩, hC q j u hu2⟩
    haveI := hR0 q
    obtain ⟨b, χ, h⟩ := Opf.kill' (ρ q) (L q) (R0 q) (hL q) E (C q f) ⟨f, ⟨hfD, (hFx f).mpr hf⟩, rfl⟩ hE
    exact ⟨b, χ, fun a => h fun i => Multiplicative.ofAdd (a i)⟩
