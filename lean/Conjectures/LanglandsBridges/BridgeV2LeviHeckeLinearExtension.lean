import Mathlib

theorem lx_val {M P : Type} [Group M] (D : Subgroup M) (β : P → M)
    (hβ : ∀ p q, (β p)⁻¹ * β q ∈ D → p = q) (c : P → ℂ) (h : M → ℂ) (T : Finset M)
    (hr : ∀ x, ∀ k ∈ D, h (x*k) = h x) (hT : ∀ x ∈ T, ∀ y ∈ T, x⁻¹*y ∈ D → x = y)
    (hcov : ∀ x, h x ≠ 0 → ∃ y ∈ T, y⁻¹*x ∈ D) :
    {p | h (β p) ≠ 0}.Finite ∧
      ∑ᶠ p, h (β p) * c p = ∑ m ∈ T, h m * ∑ᶠ p, Set.indicator {p | m⁻¹ * β p ∈ D} c p := by
  have hs : ∀ m, {p | m⁻¹ * β p ∈ D}.Finite := fun m => Set.Subsingleton.finite (by
    intro p hp q hq
    apply hβ
    have h1 : (β p)⁻¹ * β q = (m⁻¹ * β p)⁻¹ * (m⁻¹ * β q) := by group
    rw [h1]
    exact D.mul_mem (D.inv_mem hp) hq)
  have hv : ∀ m p, m⁻¹ * β p ∈ D → h (β p) = h m := by
    intro m p hp
    have h1 := hr m _ hp
    rwa [mul_inv_cancel_left] at h1
  constructor
  · refine (T.finite_toSet.biUnion fun m _ => hs m).subset ?_
    intro p hp
    obtain ⟨y, hy, h1⟩ := hcov _ hp
    exact Set.mem_biUnion hy h1
  · have h1 : ∀ m ∈ T, h m * ∑ᶠ p, Set.indicator {p | m⁻¹ * β p ∈ D} c p =
        ∑ᶠ p, h m * Set.indicator {p | m⁻¹ * β p ∈ D} c p := fun m _ =>
      mul_finsum _ _
    rw [Finset.sum_congr rfl h1, ← finsum_sum_comm]
    · refine finsum_congr fun p => ?_
      by_cases hp : h (β p) = 0
      · rw [hp, zero_mul]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        by_cases hm : m⁻¹ * β p ∈ D
        · rw [← hv m p hm, hp, zero_mul]
        · rw [Set.indicator_of_notMem (s := {p | m⁻¹ * β p ∈ D}) hm, mul_zero]
      · obtain ⟨y, hy, h2⟩ := hcov _ hp
        rw [Finset.sum_eq_single_of_mem y hy]
        · rw [Set.indicator_of_mem (show p ∈ {p | y⁻¹ * β p ∈ D} from h2), hv y p h2]
        · intro m hm hne
          have h3 : ¬ m⁻¹ * β p ∈ D := by
            intro h3
            apply hne
            apply hT m hm y hy
            have h4 : m⁻¹ * y = (m⁻¹ * β p) * (y⁻¹ * β p)⁻¹ := by group
            rw [h4]
            exact D.mul_mem h3 (D.inv_mem h2)
          rw [Set.indicator_of_notMem (s := {p | m⁻¹ * β p ∈ D}) h3, mul_zero]
    · intro m _
      refine (hs m).subset fun p hp => ?_
      by_contra h3
      apply hp
      show h m * Set.indicator {p | m⁻¹ * β p ∈ D} c p = 0
      rw [Set.indicator_of_notMem (s := {p | m⁻¹ * β p ∈ D}) h3, mul_zero]

theorem lx_cur {Λ Q : Type} (f : Λ × Q → ℂ) (hf : {p | f p ≠ 0}.Finite) (d z : Λ → ℂ) :
    ∑ᶠ l, (d l * ∑ᶠ a, f (l, a)) * z l = ∑ᶠ p : Λ × Q, f p * (d p.1 * z p.1) := by
  rw [finsum_curry]
  · refine finsum_congr fun l => ?_
    have h2 := finsum_mul (fun a => f (l, a)) (d l * z l)
    show _ = ∑ᶠ a, f (l, a) * (d l * z l)
    rw [← h2]
    ring
  · exact hf.subset fun p hp => left_ne_zero_of_mul hp

theorem Conjectures.LanglandsBridges.BridgeV2LeviHeckeLinearExtension : (by
  classical
  exact
    ∀ (M Λ V : Type) [Group M] [AddCommGroup V] [Module ℂ V]
      (D U : Subgroup M) (b : Λ → M) (d z : Λ → ℂ) (F : M → V) (v : V),
      let Q := ↥U ⧸ (D.comap U.subtype)
      let sat := fun (h : M → ℂ) (l : Λ) =>
        d l * ∑ᶠ a : Q, h (b l * (Quotient.out a).val)
      let value := fun h => ∑ᶠ l, sat h l * z l
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) →
      (∀ g n (r : Fin n → M),
        (∀ x, x ∈ DoubleCoset.doubleCoset g D D ↔ ∃ j, (r j)⁻¹*x ∈ D) →
        (∀ i j, (r i)⁻¹*r j ∈ D → i = j) →
        ∑ j, F (r j) =
          value (Set.indicator (DoubleCoset.doubleCoset g D D) (fun _ => 1)) • v) →
      ∀ (h : M → ℂ) (T : Finset M),
        (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) →
        (∀ x ∈ T, ∀ y ∈ T, x⁻¹*y ∈ D → x = y) →
        (∀ x, h x ≠ 0 → ∃ y ∈ T, y⁻¹*x ∈ D) →
        {p : Λ × Q | h (b p.1 * (Quotient.out p.2).val) ≠ 0}.Finite ∧
        (∑ m ∈ T, h m • F m) = value h • v) := by
  classical
  intro M Λ V _ _ _ D U b d z F v Q sat value hinj hF h T hbi hT hcov
  let β : Λ × Q → M := fun p => b p.1 * (Quotient.out p.2).val
  have hβ : ∀ p q, (β p)⁻¹ * β q ∈ D → p = q := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h1
    have h2 : i = j := hinj i j _ (Quotient.out a).2 _ (Quotient.out c).2 h1
    subst h2
    have h3 : (β (i, a))⁻¹ * β (i, c) = (Quotient.out a).val⁻¹ * (Quotient.out c).val := by
      show (b i * (Quotient.out a).val)⁻¹ * (b i * (Quotient.out c).val) = _
      group
    rw [h3] at h1
    have h4 : (Quotient.out a)⁻¹ * Quotient.out c ∈ D.comap U.subtype := h1
    have h5 := QuotientGroup.eq.2 h4
    have h6 : a = c := by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' c]
      exact h5
    rw [h6]
  let w : M → ℂ := fun m =>
    ∑ᶠ p, Set.indicator {p | m⁻¹ * β p ∈ D} (fun p : Λ × Q => d p.1 * z p.1) p
  have hval : ∀ (h' : M → ℂ) (T' : Finset M), (∀ x, ∀ k ∈ D, h' (x*k) = h' x) →
      (∀ x ∈ T', ∀ y ∈ T', x⁻¹*y ∈ D → x = y) → (∀ x, h' x ≠ 0 → ∃ y ∈ T', y⁻¹*x ∈ D) →
      value h' = ∑ m ∈ T', h' m * w m := by
    intro h' T' h1 h2 h3
    obtain ⟨h4, h5⟩ := lx_val D β hβ (fun p => d p.1 * z p.1) h' T' h1 h2 h3
    exact (lx_cur (fun p => h' (β p)) h4 d z).trans h5
  refine ⟨(lx_val D β hβ (fun _ => 0) h T (fun x k hk => (hbi x k hk).2) hT hcov).1, ?_⟩
  rw [hval h T (fun x k hk => (hbi x k hk).2) hT hcov, Finset.sum_smul, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  let cls : M → Set M := fun g => DoubleCoset.doubleCoset g D D
  have hself : ∀ g, g ∈ cls g := fun g =>
    DoubleCoset.mem_doubleCoset.2 ⟨1, D.one_mem, 1, D.one_mem, by group⟩
  have hhc : ∀ g x, x ∈ cls g → h x = h g := by
    intro g x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    rw [(hbi _ c hc).2, (hbi _ a ha).1]
  have hclr : ∀ g x, ∀ k ∈ D, x ∈ cls g → x * k ∈ cls g := by
    intro g x k hk hx
    obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    exact DoubleCoset.mem_doubleCoset.2 ⟨a, ha, c * k, D.mul_mem hc hk, by group⟩
  have hclr' : ∀ g x y, y⁻¹ * x ∈ D → (x ∈ cls g ↔ y ∈ cls g) := by
    intro g x y hxy
    constructor
    · intro hx
      have h1 := hclr g x _ (D.inv_mem hxy) hx
      have h2 : x * (y⁻¹ * x)⁻¹ = y := by group
      rwa [h2] at h1
    · intro hy
      have h1 := hclr g y _ hxy hy
      rwa [mul_inv_cancel_left] at h1
  rw [← Finset.sum_fiberwise_of_maps_to (t := T.image cls) (g := cls)
    (fun x hx => Finset.mem_image_of_mem cls hx)]
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq
  have hmem : ∀ m, m ∈ T.filter (fun x => cls x = cls g) ↔ m ∈ T ∧ m ∈ cls g := by
    intro m
    rw [Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h1 => h1 ▸ hself m, fun h1 => ?_⟩
    exact DoubleCoset.doubleCoset_eq_of_mem h1
  by_cases hg0 : h g = 0
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [hhc g m ((hmem m).1 hm).2, hg0, zero_mul, zero_smul, zero_smul, sub_zero]
  generalize hS : T.filter (fun x => cls x = cls g) = S at hmem ⊢
  have hScov : ∀ x, x ∈ cls g → ∃ y ∈ S, y⁻¹ * x ∈ D := by
    intro x hx
    obtain ⟨y, hy, h1⟩ := hcov x (by rw [hhc g x hx]; exact hg0)
    exact ⟨y, (hmem y).2 ⟨hy, (hclr' g x y h1).1 hx⟩, h1⟩
  have hSs : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ D → x = y := fun x hx y hy =>
    hT x ((hmem x).1 hx).1 y ((hmem y).1 hy).1
  have h1 := hval (Set.indicator (cls g) (fun _ => 1)) S (by
      intro x k hk
      have h2 : x * k ∈ cls g ↔ x ∈ cls g := hclr' g _ _ (by rwa [inv_mul_cancel_left])
      by_cases hx : x ∈ cls g
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (h2.1 h))]) hSs (by
      intro x hx
      exact hScov x (Set.mem_of_indicator_ne_zero hx))
  have h2 := hF g S.card (fun i => (S.equivFin.symm i).val) (by
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy, h3⟩ := hScov x hx
        refine ⟨S.equivFin ⟨y, hy⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact h3
      · rintro ⟨j, hj⟩
        exact (hclr' g x _ hj).2 ((hmem _).1 (S.equivFin.symm j).2).2) (by
      intro i j hij
      exact S.equivFin.symm.injective
        (Subtype.ext (hSs _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 hij)))
  have h3 : ∑ j, F (S.equivFin.symm j).val = ∑ m ∈ S, F m := by
    rw [S.equivFin.symm.sum_comp (fun m : S => F m.val)]
    exact Finset.sum_coe_sort S F
  have h4 : ∑ m ∈ S, F m = (∑ m ∈ S, w m) • v := by
    rw [← h3]
    refine h2.trans ?_
    congr 1
    refine h1.trans (Finset.sum_congr rfl fun m hm => ?_)
    rw [Set.indicator_of_mem ((hmem m).1 hm).2, one_mul]
  have h5 : ∀ m ∈ S, h m • F m - (h m * w m) • v = h g • (F m - w m • v) := by
    intro m hm
    rw [hhc g m ((hmem m).1 hm).2, smul_sub, mul_smul]
  rw [Finset.sum_congr rfl h5, ← Finset.smul_sum, Finset.sum_sub_distrib, h4, Finset.sum_smul,
    sub_self, smul_zero]
