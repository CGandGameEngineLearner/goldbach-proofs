import Mathlib

/-!
# Invariant averages and twisted periods on a compact quotient

Liu 2612.0205v1, proof of Theorem 6.11, p. 145. Represent Γx in the
left quotient by x⁻¹Γ in the usual quotient by a subgroup. This transports
right translations to the usual left action. No normality of Γ is needed.

For a group exhausted by compact open subgroups, every compact quotient
is covered by one compact subgroup. Each locally constant function has
only finitely many translates under this subgroup. Summing the translates
forces uniqueness of the normalized invariant average, and hence invariance
under continuous surjective endomorphisms preserving Γ.

The last section uses this uniqueness for the actual twisted integral.
-/

noncomputable section
open MeasureTheory
namespace Liuxiv.UnipotentPeriodAverage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G)

def Smooth (f : G → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x

omit [IsTopologicalGroup G] in
theorem Smooth.add {f g : G → ℂ} (hf : Smooth Γ f) (hg : Smooth Γ g) :
    Smooth Γ (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun a ha x => by simp only [hf.2 a ha, hg.2 a ha]⟩

omit [IsTopologicalGroup G] in
theorem smooth_const (c : ℂ) : Smooth Γ (fun _ => c) :=
  ⟨IsLocallyConstant.const c, fun _ _ _ => rfl⟩

theorem Smooth.shift {f : G → ℂ} (hf : Smooth Γ f) (a : G) :
    Smooth Γ (fun x => f (x * a)) :=
  ⟨hf.1.comp_continuous (continuous_id.mul continuous_const),
   fun γ hγ x => by simp only [mul_assoc, hf.2 γ hγ]⟩

def quotientFunction (f : G → ℂ) (q : G ⧸ Γ) := f q.out⁻¹

omit [IsTopologicalGroup G] in
theorem quotientFunction_mk {f : G → ℂ} (hf : Smooth Γ f) (x : G) :
    quotientFunction Γ f (QuotientGroup.mk x) = f x⁻¹ := by
  unfold quotientFunction
  obtain ⟨γ, he⟩ := QuotientGroup.mk_out_eq_mul Γ x
  rw [he, mul_inv_rev, hf.2 _ (Γ.inv_mem γ.property)]

theorem quotientFunction_lc {f : G → ℂ} (hf : Smooth Γ f) :
    IsLocallyConstant (quotientFunction Γ f) := by
  have h : quotientFunction Γ f ∘ QuotientGroup.mk = f ∘ Inv.inv :=
    funext (quotientFunction_mk Γ hf)
  intro U
  rw [← (QuotientGroup.isQuotientMap_mk Γ).isOpen_preimage, ← Set.preimage_comp, h]
  exact hf.1.comp_continuous continuous_inv U

/-- Laws tested only on locally constant left Γ-invariant functions. -/
structure Normalized (M : (G → ℂ) → ℂ) : Prop where
  const (c : ℂ) : M (fun _ => c) = c
  add (f g : G → ℂ) : Smooth Γ f → Smooth Γ g →
    M (fun x => f x + g x) = M f + M g
  shift (f : G → ℂ) : Smooth Γ f → ∀ a, M (fun x => f (x * a)) = M f

section Measure

variable [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))

def average (f : G → ℂ) : ℂ := ∫ q, quotientFunction Γ f q ∂μ

variable [CompactSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]

omit [SMulInvariantMeasure G (G ⧸ Γ) μ] in
theorem quotient_integrable {f : G → ℂ} (hf : Smooth Γ f) :
    Integrable (quotientFunction Γ f) μ :=
  (quotientFunction_lc Γ hf).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem average_normalized : Normalized Γ (average Γ μ) := by
  constructor
  · intro c
    change (∫ _ : G ⧸ Γ, c ∂μ) = c
    simp
  · intro f g hf hg
    exact integral_add (quotient_integrable Γ μ hf) (quotient_integrable Γ μ hg)
  · intro f hf a
    unfold average
    refine Eq.trans ?_ (integral_smul_eq_self (μ := μ) (g := a⁻¹) (quotientFunction Γ f))
    apply integral_congr_ae
    filter_upwards with q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change quotientFunction Γ _ (QuotientGroup.mk x) =
      quotientFunction Γ f (QuotientGroup.mk (a⁻¹ * x))
    rw [quotientFunction_mk Γ (Smooth.shift Γ hf a), quotientFunction_mk Γ hf,
        mul_inv_rev, inv_inv]
end Measure

variable [CompactSpace (G ⧸ Γ)]

theorem translates_lc {f : G → ℂ} (hf : Smooth Γ f) :
    IsLocallyConstant (fun a : G => fun x => f (x * a)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  let F := quotientFunction Γ f
  have hc : IsLocallyConstant F := quotientFunction_lc Γ hf
  have h1 : IsLocallyConstant (fun p : G × (G ⧸ Γ) => F (p.1⁻¹ • p.2)) :=
    hc.comp_continuous (continuous_fst.inv.smul continuous_snd)
  have h2 : IsLocallyConstant (fun p : G × (G ⧸ Γ) => F (a⁻¹ • p.2)) :=
    hc.comp_continuous (continuous_snd.const_smul a⁻¹)
  have ho : IsOpen {p : G × (G ⧸ Γ) | F (p.1⁻¹ • p.2) = F (a⁻¹ • p.2)} :=
    (h1.comp₂ h2 Prod.mk) {z : ℂ × ℂ | z.1 = z.2}
  have hs : ({a} : Set G) ×ˢ Set.univ ⊆
      {p : G × (G ⧸ Γ) | F (p.1⁻¹ • p.2) = F (a⁻¹ • p.2)} := by
    rintro ⟨b, q⟩ ⟨hb, _⟩
    change b = a at hb
    subst b
    rfl
  obtain ⟨U, W, hu, _, ha, hw, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  refine ⟨U, hu, ha rfl, fun b hb => ?_⟩
  funext x
  have he := huv (a := (b, QuotientGroup.mk x⁻¹)) ⟨hb, hw (Set.mem_univ _)⟩
  change quotientFunction Γ f (QuotientGroup.mk (b⁻¹ * x⁻¹)) =
    quotientFunction Γ f (QuotientGroup.mk (a⁻¹ * x⁻¹)) at he
  simpa only [quotientFunction_mk Γ hf, mul_inv_rev, inv_inv] using he


/-- Each compact set lies in a compact open subgroup. -/
def CompactExhaustion (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ C : Set G, IsCompact C → ∃ K : Subgroup G,
    IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ C ⊆ K

theorem compact_representatives (hG : CompactExhaustion G) :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧
      ∀ x : G, ∃ γ ∈ Γ, ∃ k : K, x = γ * k.val := by
  let I := {K : Subgroup G // IsOpen (K : Set G) ∧ IsCompact (K : Set G)}
  have : Nonempty I := by
    obtain ⟨K, ho, hc, _⟩ := hG ∅ isCompact_empty
    exact ⟨⟨K, ho, hc⟩⟩
  let q : G → G ⧸ Γ := QuotientGroup.mk
  let U : I → Set (G ⧸ Γ) := fun i => q '' (i.val : Set G)
  have ho (i : I) : IsOpen (U i) := QuotientGroup.isOpenMap_coe _ i.property.1
  have hcov : Set.univ ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨K, h1, h2, hs⟩ := hG {x} isCompact_singleton
    exact Set.mem_iUnion.mpr ⟨⟨K,h1,h2⟩, x, hs rfl, rfl⟩
  have hd : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨K, h1, h2, hs⟩ := hG _ (i.property.2.union j.property.2)
    exact ⟨⟨K, h1, h2⟩, Set.image_mono (fun _ hx => hs (Or.inl hx)),
      Set.image_mono (fun _ hx => hs (Or.inr hx))⟩
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover U ho hcov hd
  refine ⟨i.val, i.property.2, fun x => ?_⟩
  obtain ⟨k, hk, he⟩ := hi (Set.mem_univ (q x⁻¹))
  have he' : x * k ∈ Γ := by
    have ht := QuotientGroup.eq.mp he.symm
    rwa [inv_inv] at ht
  exact ⟨x * k, he', ⟨k⁻¹,i.val.inv_mem hk⟩, (mul_inv_cancel_right x k).symm⟩

section Uniqueness

variable (K : Subgroup G) (f : G → ℂ)

def translates := Set.range (fun k : K => fun x => f (x * k.val))

theorem translates_finite (hf : Smooth Γ f) (hk : IsCompact (K : Set G)) :
    (translates K f).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact ((translates_lc Γ hf).comp_continuous continuous_subtype_val).range_finite

def move (a : K) (p : translates K f) : translates K f :=
  ⟨fun x => p.val (x * a.val), by
    obtain ⟨b, hb⟩ := p.property
    refine ⟨a * b, ?_⟩
    funext x
    rw [← hb]
    exact congrArg f (mul_assoc x a.val b.val).symm⟩

def moveEquiv (a : K) : translates K f ≃ translates K f where
  toFun := move K f a
  invFun := move K f a⁻¹
  left_inv p := by
    apply Subtype.ext
    funext x
    change p.val (x * ↑(a⁻¹) * a.val) = p.val x
    rw [Subgroup.coe_inv, inv_mul_cancel_right]
  right_inv p := by
    apply Subtype.ext
    funext x
    change p.val (x * a.val * ↑(a⁻¹)) = p.val x
    rw [Subgroup.coe_inv, mul_inv_cancel_right]

omit [CompactSpace (G ⧸ Γ)] in
theorem orbit_sum [Fintype (translates K f)] (hf : Smooth Γ f)
    (hk : ∀ x : G, ∃ γ ∈ Γ, ∃ k : K, x = γ * k.val) (x : G) :
    (∑ p : translates K f, p.val x) = ∑ p : translates K f, p.val 1 := by
  obtain ⟨γ, hγ, k, rfl⟩ := hk x
  refine Eq.trans ?_ (Equiv.sum_comp (moveEquiv K f k) (fun p => p.val 1))
  refine Finset.sum_congr rfl fun p _ => ?_
  change p.val (γ * k.val) = p.val (1 * k.val)
  obtain ⟨b, hb⟩ := p.property
  rw [← hb, one_mul]
  exact (Smooth.shift Γ hf b.val).2 γ hγ k.val


variable {M N : (G → ℂ) → ℂ}

omit [CompactSpace (G ⧸ Γ)] [IsTopologicalGroup G] in
theorem Normalized.sum (hm : Normalized Γ M) {ι : Type*}
    (s : Finset ι) (p : ι → G → ℂ) (hp : ∀ i, Smooth Γ (p i)) :
    Smooth Γ (fun x => ∑ i ∈ s, p i x) ∧
      M (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, M (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨smooth_const Γ 0, hm.const 0⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨Smooth.add Γ (hp a) ih.1, ?_⟩
    exact (hm.add _ _ (hp a) ih.1).trans (congrArg (M (p a) + ·) ih.2)

omit [CompactSpace (G ⧸ Γ)] in
theorem Normalized.orbit [Fintype (translates K f)] (hm : Normalized Γ M) (hf : Smooth Γ f)
    (hk : ∀ x : G, ∃ γ ∈ Γ, ∃ k : K, x = γ * k.val) :
    (Fintype.card (translates K f) : ℂ) * M f = ∑ p : translates K f, p.val 1 := by
  have hp (p : translates K f) : Smooth Γ p.val ∧ M p.val = M f := by
    obtain ⟨k, he⟩ := p.property
    rw [← he]
    exact ⟨Smooth.shift Γ hf k.val, hm.shift f hf k.val⟩
  have h := (Normalized.sum Γ hm Finset.univ (fun p : translates K f => p.val)
    (fun p => (hp p).1)).2
  rw [funext (orbit_sum Γ K f hf hk), hm.const, Finset.sum_eq_card_nsmul
    (fun p _ => (hp p).2), Finset.card_univ, nsmul_eq_mul] at h
  exact h.symm

theorem Normalized.unique (hG : CompactExhaustion G) (hf : Smooth Γ f)
    (hm : Normalized Γ M) (hn : Normalized Γ N) : M f = N f := by
  classical
  obtain ⟨L, hl, hrep⟩ := compact_representatives Γ hG
  let := (translates_finite Γ L f hf hl).fintype
  have : Nonempty (translates L f) := ⟨⟨_, 1, rfl⟩⟩
  have hpos : (Fintype.card (translates L f) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hpos ((Normalized.orbit Γ L f hm hf hrep).trans
    (Normalized.orbit Γ L f hn hf hrep).symm)

variable (α : G →* G)

omit [CompactSpace (G ⧸ Γ)] [IsTopologicalGroup G] in
theorem Smooth.comp (hf : Smooth Γ f) (hc : Continuous α)
    (ha : ∀ γ ∈ Γ, α γ ∈ Γ) : Smooth Γ (f ∘ α) :=
  ⟨hf.1.comp_continuous hc, fun γ hγ x => by
    simp only [Function.comp_apply, map_mul, hf.2 _ (ha γ hγ)]⟩

omit [CompactSpace (G ⧸ Γ)] [IsTopologicalGroup G] in
theorem Normalized.comp (hm : Normalized Γ M) (hc : Continuous α)
    (ha : ∀ γ ∈ Γ, α γ ∈ Γ) (hs : Function.Surjective α) :
    Normalized Γ (fun g => M (g ∘ α)) := by
  constructor
  · exact hm.const
  · intro g p hg hp
    exact hm.add _ _ (Smooth.comp Γ g α hg hc ha) (Smooth.comp Γ p α hp hc ha)
  · intro g hg a
    obtain ⟨b, rfl⟩ := hs a
    simpa only [Function.comp_def, map_mul] using hm.shift _ (Smooth.comp Γ g α hg hc ha) b

theorem Normalized.reindex (hG : CompactExhaustion G) (hm : Normalized Γ M)
    (hf : Smooth Γ f) (hc : Continuous α) (ha : ∀ γ ∈ Γ, α γ ∈ Γ)
    (hs : Function.Surjective α) : M (f ∘ α) = M f :=
  Normalized.unique Γ f hG hf (Normalized.comp Γ α hm hc ha hs) hm

end Uniqueness


section Period

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : G →* H) (χ : G →* ℂ) (f : H → ℂ)

omit [CompactSpace (G ⧸ Γ)] [IsTopologicalGroup G] in
theorem character_lc (hc : Continuous χ) {n : ℕ} (hn : 0 < n) (he : ∀ x : G, x ^ n = 1) :
    IsLocallyConstant χ := by
  classical
  have hf : (Set.range χ).Finite := by
    apply (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨x, rfl⟩
    exact (Polynomial.mem_nthRootsFinset hn _).mpr (by rw [← map_pow, he, map_one])
  intro U
  have hclosed : IsClosed (Set.range χ \ U) := (hf.sdiff).isClosed
  have e : χ ⁻¹' U = (χ ⁻¹' (Set.range χ \ U))ᶜ := by
    ext x
    simp
  rw [e]
  exact (hclosed.preimage hc).isOpen_compl

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] in
theorem lc_of_right_invariant (K : Subgroup H) (ho : IsOpen (K : Set H))
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨{y | x⁻¹ * y ∈ K}, ho.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  intro y hy
  simpa only [mul_inv_cancel_left] using hf x (x⁻¹ * y) hy

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] [TopologicalSpace G] in
theorem character_extension {L : Type*} [Group L] (e : G →* L) (a : L) (η : L →* ℂ)
    (α : G →* G) (he : ∀ x, e x * a = a * e (α x)) (hη : ∀ x, η (e x) = χ x)
    (x : G) : χ (α x) = χ x := by
  have hn := ((Group.isUnit a).map η).ne_zero
  have h := congrArg η (he x)
  rw [map_mul, map_mul, hη, hη, mul_comm (χ x)] at h
  exact (mul_left_cancel₀ hn h).symm

def integrand (z : H) (x : G) : ℂ := (χ x)⁻¹ * f (ι x * z)

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] in
theorem integrand_smooth (hi : Continuous ι) (hc : IsLocallyConstant χ)
    (hf : IsLocallyConstant f) (hχ : ∀ γ ∈ Γ, χ γ = 1)
    (hr : ∀ γ ∈ Γ, ∀ z, f (ι γ * z) = f z) (z : H) :
    Smooth Γ (integrand ι χ f z) := by
  refine ⟨hc.inv.mul (hf.comp_continuous (hi.mul continuous_const)), ?_⟩
  intro γ hγ x
  unfold integrand
  rw [map_mul, map_mul, hχ γ hγ, one_mul, mul_assoc, hr γ hγ]

variable [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))

def period (z : H) : ℂ := average Γ μ (integrand ι χ f z)

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] [IsTopologicalGroup H]
  [TopologicalSpace G] [TopologicalSpace H] in
theorem period_right (K : Subgroup H)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : H) (k : H) (hk : k ∈ K) :
    period Γ ι χ f μ (g * k) = period Γ ι χ f μ g := by
  unfold period
  congr 1
  funext x
  unfold integrand
  rw [← mul_assoc, hf _ k hk]

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Γ)] [TopologicalSpace G] in
theorem period_lc (K : Subgroup H) (ho : IsOpen (K : Set H))
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) :
    IsLocallyConstant (period Γ ι χ f μ) :=
  lc_of_right_invariant _ K ho (period_right Γ ι χ f μ K hf)

variable [BorelSpace (G ⧸ Γ)] [IsProbabilityMeasure μ]
  [SMulInvariantMeasure G (G ⧸ Γ) μ]

theorem period_equivariant (hi : Continuous ι) (hc : IsLocallyConstant χ)
    (hf : IsLocallyConstant f) (hχ : ∀ γ ∈ Γ, χ γ = 1)
    (hr : ∀ γ ∈ Γ, ∀ z, f (ι γ * z) = f z) (a : G) (z : H) :
    period Γ ι χ f μ (ι a * z) = χ a * period Γ ι χ f μ z := by
  have hs := (average_normalized Γ μ).shift _ (integrand_smooth Γ ι χ f hi hc hf hχ hr z) a
  unfold period
  rw [← hs]
  have he (x) : integrand ι χ f (ι a * z) x = χ a * integrand ι χ f z (x * a) := by
    have hn := ((Group.isUnit a).map χ).ne_zero
    unfold integrand
    rw [map_mul, map_mul, mul_assoc (ι x), mul_inv_rev, mul_assoc (χ a)⁻¹,
        mul_inv_cancel_left₀ hn]
  unfold average quotientFunction
  simp_rw [he, integral_const_mul]

/-- For a rational representative t, the intertwining identity expresses
conjugation by its inverse on the integration group. -/
theorem period_invariant (hG : CompactExhaustion G) (hi : Continuous ι)
    (hc : IsLocallyConstant χ) (hf : IsLocallyConstant f) (hχ : ∀ γ ∈ Γ, χ γ = 1)
    (hr : ∀ γ ∈ Γ, ∀ z, f (ι γ * z) = f z)
    (t : H) (α : G →* G) (ha : Continuous α) (hs : Function.Surjective α)
    (hΓ : ∀ γ ∈ Γ, α γ ∈ Γ) (ht : ∀ x, ι x * t = t * ι (α x))
    (hη : ∀ x, χ (α x) = χ x) (hf' : ∀ z, f (t * z) = f z) (z : H) :
    period Γ ι χ f μ (t * z) = period Γ ι χ f μ z := by
  have he : integrand ι χ f (t * z) = integrand ι χ f z ∘ α := by
    funext x
    simp only [integrand, Function.comp_apply, ← mul_assoc (ι x) t, ht, mul_assoc t, hf', hη]
  unfold period
  rw [he]
  exact Normalized.reindex Γ _ α hG (average_normalized Γ μ)
    (integrand_smooth Γ ι χ f hi hc hf hχ hr z) ha hΓ hs

end Period
end Liuxiv.UnipotentPeriodAverage
end
