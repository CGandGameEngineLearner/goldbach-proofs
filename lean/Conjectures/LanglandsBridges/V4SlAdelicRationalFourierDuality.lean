import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles
import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Bounds

namespace A4

theorem charLC {k A : Type} [Field k] [Finite k] [CommRing A] [TopologicalSpace A]
    (d : k →+* A) (ψ : A → ℂˣ) (hc : Continuous ψ)
    (hadd : ∀ x y, ψ (x+y) = ψ x * ψ y) : IsLocallyConstant ψ := by
  classical
  let _ := Fintype.ofFinite k
  have h0 : ψ 0 = 1 := by
    apply mul_left_cancel (a := ψ 0)
    rw [← hadd,zero_add,mul_one]
  have hpow (x : A) (n : ℕ) : ψ (n • x) = ψ x ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  let f := fun a => (ψ a : ℂ)
  have he : (Fintype.card k : A) = 0 := by
    rw [← map_natCast d, Nat.cast_card_eq_zero, map_zero]
  have hf : (Set.range f).Finite := by
    apply (Polynomial.nthRootsFinset (Fintype.card k) (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨a,rfl⟩
    apply (Polynomial.mem_nthRootsFinset (Fintype.card_pos (α := k)) 1).mpr
    have h : ψ a ^ Fintype.card k = 1 := by
      rw [← hpow, nsmul_eq_mul, he, zero_mul, h0]
    exact congrArg (fun x : ℂˣ => x.val) h
  intro U
  have hpre : (ψ ⁻¹' U)ᶜ = f ⁻¹' (f '' (ψ ⁻¹' U)ᶜ) := by
    ext x
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨y,hy,h⟩
      have hh : ψ y = ψ x := Units.ext h
      change ψ y ∉ U at hy
      change ψ x ∉ U
      rwa [← hh]
  apply isClosed_compl_iff.mp
  rw [hpre]
  exact (hf.subset (Set.image_subset_range f _)).isClosed.preimage
    (Units.continuous_val.comp hc)

open ResearchSupport.Defs.Ramanujan

theorem faithful {F : Type} [Field F] [DecidableEq (Place F)] (ψ : Adeles F → ℂˣ)
    (hlocal : ∀ w : Place F, ∃ t, ψ (singleLocal w t) ≠ 1) :
    ∀ z : Adeles F, (∀ y, ψ (y*z) = 1) → z = 0 := by
  intro z hz
  apply RestrictedProduct.ext
  intro w
  change z w = 0
  by_contra hn
  obtain ⟨a,ha⟩ := hlocal w
  apply ha
  have he : singleLocal w (a / z w) * z = singleLocal w a := by
    apply RestrictedProduct.ext
    intro i
    change singleLocal w (a / z w) i * z i = singleLocal w a i
    by_cases h : i = w
    · subst i
      rw [singleLocal_at, singleLocal_at, div_mul_cancel₀ _ hn]
    · rw [singleLocal_other _ _ h,singleLocal_other _ _ h,zero_mul]
  rw [← he,hz]

theorem infiniteF (k F : Type) [Field k] [Field F] [Algebra (RatFunc k) F] :
    Infinite F := by
  have : Infinite (RatFunc k) := Infinite.of_injective (algebraMap (Polynomial k) (RatFunc k))
    (IsFractionRing.injective _ _)
  exact Infinite.of_injective (algebraMap (RatFunc k) F) (algebraMap (RatFunc k) F).injective

end A4

namespace A4

theorem ann {F A : Type} [Field F] [Infinite F] [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (d : F →+* A) (ψ : A → ℂˣ)
    (hp : IsLocallyConstant ψ) (hadd : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hd : ∀ a, ψ (d a) = 1)
    (hfaith : ∀ z : A, (∀ y, ψ (y*z) = 1) → z = 0)
    (hcov : ∃ C : Set A, IsCompact C ∧ ∀ x, ∃ a : F, x - d a ∈ C) :
    ∀ x : A, (∀ a : F, ψ (d a * x) = 1) ↔ x ∈ Set.range d := by
  classical
  obtain ⟨C, hc, cover⟩ := hcov
  have hzero : ψ 0 = 1 := by simpa only [map_zero] using hd 0
  have subker {u v : A} (hu : ψ u = 1) (hv : ψ v = 1) : ψ (u-v) = 1 := by
    have h := hadd (u-v) v
    rw [sub_add_cancel, hu, hv, mul_one] at h
    exact h.symm
  let N := {p : A × A | ψ (p.1 * p.2) = 1}
  have hN : IsOpen N := (hp.isOpen_fiber 1).preimage (continuous_fst.mul continuous_snd)
  have hsub : C ×ˢ ({0} : Set A) ⊆ N := by
    rintro ⟨y, z⟩ ⟨_, hz⟩
    change z = 0 at hz
    change ψ (y*z) = 1
    rw [hz, mul_zero, hzero]
  obtain ⟨U, V, _, hv, huC, hv0, hUV⟩ :=
    generalized_tube_lemma hc isCompact_singleton hN hsub
  have vanish {y w : A} (hy : y ∈ C) (hw : w ∈ V) : ψ (y * w) = 1 :=
    hUV (show (y, w) ∈ U ×ˢ V from ⟨huC hy, hw⟩)
  let B (a : A) := (fun x : A => x-a) ⁻¹' V
  have hb (a : A) : IsOpen (B a) := hv.preimage (continuous_id.sub continuous_const)
  have hcovB : C ⊆ ⋃ a : A, B a := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    change y-y ∈ V
    rw [sub_self]
    exact hv0 (Set.mem_singleton _)
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover B hb hcovB
  intro x
  constructor
  · intro hx
    choose b hb' using fun a : F => cover (d a * x)
    let z (a : F) := d a * x - d (b a)
    have key (a : F) (u : F) : ψ (d u * z a) = 1 := by
      unfold z
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
      exact subker (hx _) (hd _)
    have loc (a : F) : ∃ i : ↥S, z a - i.val ∈ V := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS (hb' a))
      obtain ⟨his, hi'⟩ := Set.mem_iUnion.mp hi
      exact ⟨⟨i, his⟩, hi'⟩
    choose i hi using loc
    obtain ⟨a, c, hac, hic⟩ := Finite.exists_ne_map_eq_of_infinite i
    have heq : z a - z c = 0 := by
      apply hfaith
      intro y
      obtain ⟨u, hy⟩ := cover y
      have ha := hi a
      rw [hic] at ha
      have hsmall : ψ ((y - d u) * (z a - z c)) = 1 := by
        rw [← sub_sub_sub_cancel_right (z a) (z c) (i c).val, mul_sub]
        exact subker (vanish hy ha) (vanish hy (hi c))
      have hbase : ψ (d u * (z a - z c)) = 1 := by
        rw [mul_sub]
        exact subker (key _ _) (key _ _)
      calc
        _ = ψ ((y-d u) * (z a-z c) + d u * (z a-z c)) := by
          rw [← add_mul, sub_add_cancel]
        _ = 1 := by rw [hadd, hsmall, hbase, one_mul]
    have he : d (a-c) * x = d (b a-b c) := by
      rw [map_sub, map_sub, sub_mul, ← sub_eq_zero, sub_sub_sub_comm]
      exact heq
    refine ⟨(a-c)⁻¹ * (b a-b c), ?_⟩
    rw [map_mul, ← he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hac),
      map_one, one_mul]
  · rintro ⟨y, rfl⟩ a
    rw [← map_mul, hd]

end A4

namespace A4

private theorem cutPatch {A : Type} [TopologicalSpace A] (S : Submodule ℂ (A → ℂ))
    (h1 : (1 : A → ℂ) ∈ S) (hm : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S)
    (hl : ∀ g ∈ S, IsLocallyConstant g) (C K : Set A) (hc : IsCompact C)
    (h : ∀ x ∈ C, ∃ g ∈ S, g x = 0 ∧ ∀ y ∈ K, g y = 1) :
    ∃ g ∈ S, (∀ x ∈ C, g x = 0) ∧ ∀ y ∈ K, g y = 1 := by
  classical
  choose g hg hg0 hg1 using fun x : C => h x.val x.property
  let U (x : C) := {a | g x a = 0}
  have hu : ∀ x, IsOpen (U x) := fun x => (hl _ (hg x)).isOpen_fiber 0
  have hco : C ⊆ ⋃ x, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hg0 ⟨x, hx⟩⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover U hu hco
  have hprod (B : Finset C) : (∏ x ∈ B, g x) ∈ S := by
    induction B using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using h1
    | @insert x B hx ih =>
      rw [Finset.prod_insert hx]
      exact hm _ (hg x) _ ih
  refine ⟨_, hprod T, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT ha)
    obtain ⟨hxt, hxa⟩ := Set.mem_iUnion.mp hx
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero hxt hxa
  · intro a ha
    rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun x _ => hg1 x a ha

private theorem interpolate {A : Type} [TopologicalSpace A] (S : Submodule ℂ (A → ℂ))
    (h1 : (1 : A → ℂ) ∈ S) (hm : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S)
    (hl : ∀ g ∈ S, IsLocallyConstant g) (C : Set A) (hc : IsCompact C)
    (f : A → ℂ) (hf : IsLocallyConstant f)
    (hsep : ∀ x y, f x ≠ f y → ∃ g ∈ S, g x ≠ g y) :
    ∃ g ∈ S, ∀ x ∈ C, g x = f x := by
  classical
  have hind (a : ℂ) :
      ∃ g ∈ S, ∀ x ∈ C, g x = if f x = a then 1 else 0 := by
    let B := C ∩ {x | f x = a}
    let D := C ∩ {x | f x = a}ᶜ
    have hB : IsCompact B := hc.inter_right (hf.isClosed_fiber a)
    have hD : IsCompact D := hc.inter_right (hf.isOpen_fiber a).isClosed_compl
    have hpair (x : A) (hx : x ∈ B) (y : A) (hy : y ∈ D) :
        ∃ g ∈ S, g y = 0 ∧ ∀ z ∈ ({x} : Set A), g z = 1 := by
      have hx' : f x = a := hx.2
      have hy' : f y ≠ a := hy.2
      obtain ⟨g, hg, hne⟩ := hsep x y (by rw [hx']; exact hy'.symm)
      refine ⟨(g x - g y)⁻¹ • (g - g y • (1 : A → ℂ)),
        S.smul_mem _ (S.sub_mem hg (S.smul_mem _ h1)), ?_, ?_⟩
      · simp
      · intro z hz
        obtain rfl : z = x := hz
        simp [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    have hlocal (x : A) (hx : x ∈ B) : ∃ g ∈ S, g x = 0 ∧ ∀ y ∈ D, g y = 1 := by
      obtain ⟨g, hg, h0, h1'⟩ := cutPatch S h1 hm hl D {x} hD (hpair x hx)
      refine ⟨1 - g, S.sub_mem h1 hg, ?_, ?_⟩
      · simp [h1' x (Set.mem_singleton x)]
      · intro y hy
        simp [h0 y hy]
    obtain ⟨g, hg, h0, h1'⟩ := cutPatch S h1 hm hl B D hB hlocal
    refine ⟨1 - g, S.sub_mem h1 hg, ?_⟩
    intro x hx
    by_cases he : f x = a
    · simp [he, h0 x ⟨hx, he⟩]
    · simp [he, h1' x ⟨hx, he⟩]
  choose g hg hv using hind
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hfin : (Set.range fun x : C => f x.val).Finite :=
    (hf.comp_continuous continuous_subtype_val).range_finite
  let T := hfin.toFinset
  refine ⟨∑ a ∈ T, a • g a, S.sum_mem fun a _ => S.smul_mem _ (hg a), ?_⟩
  intro x hx
  have hmem : f x ∈ T := hfin.mem_toFinset.mpr ⟨⟨x, hx⟩, rfl⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (f x) hmem]
  · simp [hv _ x hx]
  · intro a _ ha
    simp [hv _ x hx, Ne.symm ha]

theorem fourier {F A : Type} [Field F] [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (d : F →+* A) (ψ : A → ℂˣ) (hp : IsLocallyConstant ψ)
    (hadd : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)
    (hann : ∀ x : A, (∀ a : F, ψ (d a * x) = 1) ↔ x ∈ Set.range d)
    (hcov : ∃ C : Set A, IsCompact C ∧ ∀ x, ∃ a : F, x - d a ∈ C) :
    ∀ f : A → ℂ, IsLocallyConstant f → (∀ a x, f (x + d a) = f x) →
      ∃! c : F →₀ ℂ, ∀ x, f x = ∑ a ∈ c.support, c a * (ψ (d a * x) : ℂ) := by
  classical
  intro f hf hfper
  obtain ⟨C, hc, hC⟩ := hcov
  have hp0 : ψ 0 = 1 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← h, mul_one])
  have hd (a b : F) : ψ (d a * d b) = 1 := (hann (d b)).mpr ⟨b, rfl⟩ a
  let χ : F → A → ℂ := fun a x => (ψ (d a * x) : ℂ)
  have hχ0 : χ 0 = 1 := by funext x; simp [χ, hp0]
  have hχadd (a b : F) : χ a * χ b = χ (a+b) := by
    funext x
    simp only [χ, Pi.mul_apply, map_add, add_mul, hadd, Units.val_mul]
  have hsub (x y : A) (h : ψ x = ψ y) : ψ (x-y) = 1 := by
    exact mul_right_cancel (show ψ (x-y) * ψ y = 1 * ψ y by
      rw [← hadd, sub_add_cancel, one_mul, h])
  let S := Submodule.span ℂ (Set.range χ)
  have hχ (a : F) : χ a ∈ S := Submodule.subset_span ⟨a, rfl⟩
  have h1 : (1 : A → ℂ) ∈ S := hχ0 ▸ hχ 0
  have hm : ∀ g ∈ S, ∀ k ∈ S, g * k ∈ S := by
    intro g hg k hk
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, rfl⟩ := hg
      induction hk using Submodule.span_induction with
      | mem k hk =>
        obtain ⟨b, rfl⟩ := hk
        rw [hχadd]
        exact hχ _
      | zero => rw [mul_zero]; exact S.zero_mem
      | add k l _ _ hk hl => rw [mul_add]; exact S.add_mem hk hl
      | smul c k _ hk => rw [mul_smul_comm]; exact S.smul_mem c hk
    | zero => rw [zero_mul]; exact S.zero_mem
    | add g h _ _ hg hh => rw [add_mul]; exact S.add_mem hg hh
    | smul c g _ hg => rw [smul_mul_assoc]; exact S.smul_mem c hg
  have hl : ∀ g ∈ S, IsLocallyConstant g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, rfl⟩ := hg
      exact (hp.comp_continuous (show Continuous (fun x : A => d a * x) from
        continuous_const.mul continuous_id)).comp
        (fun z : ℂˣ => z.val)
    | zero => exact IsLocallyConstant.const 0
    | add g h _ _ hg hh => exact hg.comp₂ hh (· + ·)
    | smul c g _ hg => exact hg.comp (fun a => c * a)
  have hsep (x y : A) (hxy : f x ≠ f y) : ∃ g ∈ S, g x ≠ g y := by
    by_contra h
    have hmem : x-y ∈ Set.range d := by
      apply (hann _).mp
      intro a
      rw [mul_sub]
      apply hsub
      apply Units.ext
      by_contra he
      exact h ⟨χ a, hχ a, he⟩
    obtain ⟨a, ha⟩ := hmem
    exact hxy ((congrArg f (show x = y + d a by rw [ha, add_comm, sub_add_cancel])).trans (hfper a y))
  obtain ⟨g, hg, hfg⟩ := interpolate S h1 hm hl C hc f hf hsep
  have hper (l : A → ℂ) (hl : l ∈ S) (a : F) (x : A) : l (x + d a) = l x := by
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨b, rfl⟩ := hl
      simp only [χ, mul_add, hadd, hd, mul_one]
    | zero => rfl
    | add k l _ _ hk hl => simp only [Pi.add_apply, hk, hl]
    | smul c k _ hk => simp only [Pi.smul_apply, hk]
  have heq : g = f := by
    funext x
    obtain ⟨a, ha⟩ := hC x
    have h := hfg _ ha
    have h' := (hper g hg a (x-d a)).trans (h.trans (hfper a (x-d a)).symm)
    simpa only [sub_add_cancel] using h'
  have hfS : f ∈ S := heq ▸ hg
  have hli : LinearIndependent ℂ χ := by
    let M : F → Multiplicative A →* ℂ := fun a => {
      toFun := fun y => χ a y.toAdd
      map_one' := by
        change (ψ (d a * 0) : ℂ) = 1
        rw [mul_zero, hp0, Units.val_one]
      map_mul' := by
        intro x y
        change (ψ (d a * (x.toAdd + y.toAdd)) : ℂ) =
          (ψ (d a * x.toAdd) : ℂ) * (ψ (d a * y.toAdd) : ℂ)
        rw [mul_add, hadd, Units.val_mul]
    }
    have hi : Function.Injective M := by
      intro a b h
      by_contra hne'
      obtain ⟨w, hw⟩ := hne
      let y := d ((a-b)⁻¹) * w
      have hs : ψ (d a * y) = ψ (d b * y) :=
        Units.ext (congrArg (fun m : Multiplicative A →* ℂ => m (Multiplicative.ofAdd y)) h)
      have h0 := hsub _ _ hs
      rw [← sub_mul, ← map_sub] at h0
      dsimp only [y] at h0
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne'),
        map_one, one_mul] at h0
      exact hw h0
    exact (linearIndependent_monoidHom (Multiplicative A) ℂ).comp M hi
  have hlin (c : F →₀ ℂ) (x : A) : Finsupp.linearCombination ℂ χ c x =
      ∑ a ∈ c.support, c a * (ψ (d a * x) : ℂ) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, χ]
  rw [show S = LinearMap.range (Finsupp.linearCombination ℂ χ) from
    (Finsupp.range_linearCombination ℂ).symm] at hfS
  obtain ⟨c, hc'⟩ := hfS
  refine ⟨c, fun x => (congrFun hc' x).symm.trans (hlin c x), ?_⟩
  intro c' hc''
  apply hli.finsuppLinearCombination_injective
  rw [hc']
  funext x
  exact (hlin c' x).trans (hc'' x).symm

end A4

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ (d : F →+* A) (ψ : A → ℂˣ),
      (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
      Continuous ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
      (∀ a, ψ (d a) = 1) → (∃ x, ψ x ≠ 1) →
      IsLocallyConstant ψ ∧
      (∀ x : A, (∀ a : F, ψ (d a * x) = 1) ↔ x ∈ Set.range d) ∧
      ∀ f : A → ℂ, IsLocallyConstant f → (∀ a x, f (x + d a) = f x) →
        ∃! c : F →₀ ℂ, ∀ x, f x = ∑ a ∈ c.support, c a * (ψ (d a * x) : ℂ)) := by
  classical
  intro k F _ _ _ _ _ P K O A d ψ hdiag hc hadd hd hne
  have : Infinite F := A4.infiniteF k F
  have eqd : d = ResearchSupport.Defs.Ramanujan.globalDiagonal (F := F) k := by
    apply RingHom.ext
    intro a
    apply RestrictedProduct.ext
    exact fun w => hdiag a w
  subst d
  have : IsTopologicalRing A := inferInstanceAs (IsTopologicalRing (ResearchSupport.Defs.Ramanujan.Adeles F))
  have hp := A4.charLC (((ResearchSupport.Defs.Ramanujan.globalDiagonal (F := F) k).comp
    (algebraMap (RatFunc k) F)).comp (algebraMap k (RatFunc k))) ψ hc hadd
  have hloc : ∀ w : ResearchSupport.Defs.Ramanujan.Place F, ∃ t,
      ψ (ResearchSupport.Defs.Ramanujan.singleLocal w t) ≠ 1 :=
    fun w => ResearchSupport.Defs.Ramanujan.globalCharacterEverywhere w k ψ hc hadd hd hne
  have hcov := GRPeriods.additive_compact_cover (F := F) k
  have ha := A4.ann (ResearchSupport.Defs.Ramanujan.globalDiagonal (F := F) k) ψ hp hadd hd
    (A4.faithful ψ hloc) hcov
  exact ⟨hp, ha, A4.fourier _ ψ hp hadd hne ha hcov⟩
