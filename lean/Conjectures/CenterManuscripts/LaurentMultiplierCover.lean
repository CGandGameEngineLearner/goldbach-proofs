import Mathlib
import Conjectures.CenterManuscripts.LaurentInfiniteOrbit

/-!
Finite multiplicative charts for integral values of Laurent polynomials.
The thinness, pole and residue estimates are from LaurentInfiniteOrbit.
A chart at y contains all products of its certified multipliers. We prove
that these monoids are finitely generated, even with asymmetric places.
-/

noncomputable section

namespace LaurentOrbits
open NumberField IsDedekindDomain Filter Finset
open scoped Classical

theorem Thin.basis {X : Type} {Y : Set X} {R : X → X → Prop} (h : Thin Y R) :
    ∃ B : Finset X, (∀ z ∈ B, z ∈ Y) ∧ ∀ y ∈ Y, ∃ z ∈ B, R z y := by
  suffices ∃ B : Finset Y, ∀ y : Y, ∃ z ∈ B, R z y by
    obtain ⟨B,hB⟩ := this
    refine ⟨B.image Subtype.val, ?_, ?_⟩
    · intro z hz
      obtain ⟨z,_,rfl⟩ := mem_image.mp hz
      exact z.property
    · intro y hy
      obtain ⟨z,hz,hr⟩ := hB ⟨y,hy⟩
      exact ⟨z, mem_image.mpr ⟨_,hz,rfl⟩, hr⟩
  by_contra! bad
  choose next hn using bad
  let S : ℕ → Finset Y := Nat.rec ∅ (fun _ s => insert (next s) s)
  have inc : Monotone S := monotone_nat_of_le_succ fun _ => subset_insert ..
  obtain ⟨u,hu⟩ := h (fun i => next (S i)) (fun i => (next (S i)).property)
  have hu' := u.strictMono (show 0 < 1 by decide)
  exact hn (S (u 1)) (next (S (u 0)))
    (inc (Nat.succ_le_of_lt hu') (mem_insert_self ..)) (hu 0 1 (by decide))

/-- The subgroup of two-sided multipliers. -/
def reversible {G : Type} [CommGroup G] (H : Submonoid G) : Subgroup G where
  carrier := {x | x ∈ H ∧ x⁻¹ ∈ H}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1,
    by rw [mul_inv_rev]; exact H.mul_mem hy.2 hx.2⟩
  inv_mem' := fun hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

/-- A well-quasi-ordered divisibility relation reduces finite generation to units. -/
theorem fg_by_division {G : Type} [CommGroup G] (H : Submonoid G)
    (h : Thin (H : Set G) (fun x y => y / x ∈ H)) (hu : Subgroup.FG (reversible H)) : Submonoid.FG H := by
  let R : H → H → Prop := fun x y => y.val / x.val ∈ H
  let : IsPreorder H R := {
    refl x := show x.val / x.val ∈ H by rw [div_self']; exact H.one_mem
    trans x y z hxy hyz := by
      change z.val / x.val ∈ H
      simpa only [div_mul_div_cancel] using
        H.mul_mem (show z.val / y.val ∈ H from hyz) (show y.val / x.val ∈ H from hxy) }
  have w : WellQuasiOrdered R := by
    intro f
    obtain ⟨u,hu⟩ := h (fun i => f i) (fun i => (f i).property)
    exact ⟨u 0,u 1,u.strictMono (by decide),hu 0 1 (by decide)⟩
  have nonunits : Thin {x : G | x ∈ H ∧ x⁻¹ ∉ H} (fun x y => y / x ∈ H) :=
    fun x hx => h x (fun i => (hx i).1)
  obtain ⟨B,hB,gen⟩ := nonunits.basis
  have hf : Submonoid.FG (reversible H).toSubmonoid := (Subgroup.fg_iff_submonoid_fg _).mp hu
  obtain ⟨U,hU,hUf⟩ := (Submonoid.fg_iff _).mp hf
  refine (Submonoid.fg_iff _).mpr ⟨(B : Set G) ∪ U,
    le_antisymm (Submonoid.closure_le.mpr ?_) ?_, B.finite_toSet.union hUf⟩
  · intro x hx
    rcases hx with h|h
    · exact (hB x h).1
    · have h' : x ∈ Submonoid.closure (U : Set G) := Submonoid.subset_closure h
      rw [hU] at h'
      exact h'.1
  let J := Submonoid.closure ((B : Set G) ∪ U)
  have all (x : H) : x.val ∈ J := by
    induction x using w.wellFounded.induction with
    | h x ih =>
      by_cases hi : x.val⁻¹ ∈ H
      · have sub : Submonoid.closure (U : Set G) ≤ J :=
          Submonoid.closure_mono (show U ⊆ (B : Set G) ∪ U from Set.subset_union_right)
        apply sub
        rw [hU]
        exact ⟨x.property,hi⟩
      obtain ⟨b,hb,hdiv⟩ := gen x.val ⟨x.property,hi⟩
      let y : H := ⟨x.val / b, hdiv⟩
      have hlt : R y x ∧ ¬ R x y := by
        change x.val / (x.val / b) ∈ H ∧ x.val / b / x.val ∉ H
        rw [div_div_cancel, div_right_comm, div_self', one_div]
        exact hB b hb
      have hbJ : b ∈ J := Submonoid.subset_closure (show b ∈ (B : Set G) ∪ U from Or.inl hb)
      simpa only [y,div_mul_cancel] using J.mul_mem (ih y hlt) hbJ
  exact fun x hx => all ⟨x,hx⟩

variable {K : Type} [Field K] [NumberField K]

/-- Integral elements with integral inverses form the ordinary unit group.
This lemma isolates the appeal to Dirichlet's unit theorem. -/
private lemma fg_at_all_places {V : Type} [AddCommGroup V] (f : V →+ Additive Kˣ)
    (hinj : Function.Injective f)
    (small : ∀ x : V, ∀ v : Place K, v.valuation K ((f x).toMul : K) ≤ 1) :
    Module.Finite ℤ V := by
  choose g hg using fun x => HeightOneSpectrum.mem_integers_of_valuation_le_one K
    ((f x).toMul : K) (small x)
  have h0 : g 0 = 1 := by
    apply (IsFractionRing.injective (RingOfIntegers K) K)
    rw [hg, map_zero, map_one]
    rfl
  have hadd (x y : V) : g (x+y) = g x * g y := by
    apply (IsFractionRing.injective (RingOfIntegers K) K)
    rw [map_mul, hg, hg, hg, map_add]
    rfl
  let u (x : V) : (RingOfIntegers K)ˣ :=
    ⟨g x, g (-x), by rw [← hadd, add_neg_cancel, h0], by rw [← hadd, neg_add_cancel, h0]⟩
  let G : V →+ Additive (RingOfIntegers K)ˣ :=
    { toFun := fun x => Additive.ofMul (u x)
      map_zero' := congrArg Additive.ofMul (Units.ext h0)
      map_add' x y := congrArg Additive.ofMul (Units.ext (hadd x y)) }
  apply Module.Finite.of_injective G.toIntLinearMap
  intro x y h
  have e : g x = g y :=
    congrArg (fun z : Additive (RingOfIntegers K)ˣ => z.toMul.val) h
  apply hinj
  exact Additive.toMul.injective (Units.ext (by rw [← hg, ← hg, e]))

/-- The finite exceptional set need not be stable under field automorphisms. -/
theorem fg_at_good_places (G : Subgroup Kˣ)
    (small : ∀ᶠ v : Place K in cofinite, ∀ x ∈ G, v.valuation K (x : K) ≤ 1) :
    Subgroup.FG G := by
  let D := {v : Place K | ¬ ∀ x ∈ G, v.valuation K (x : K) ≤ 1}
  have hD : D.Finite := eventually_cofinite.mp small
  let : Fintype D := hD.fintype
  let f : Additive G →+ Additive Kˣ := MonoidHom.toAdditive G.subtype
  have hinj : Function.Injective f := by
    intro x y h
    exact Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h))
  let order : Additive G →+ (D → ℤ) :=
    { toFun := fun x v => WithZero.log (v.val.valuation K ((f x).toMul : K))
      map_zero' := by ext v; simp
      map_add' := by
        intro x y
        ext v
        rw [map_add, Pi.add_apply]
        change WithZero.log (v.val.valuation K (((f x).toMul : K) * ((f y).toMul : K))) = _
        rw [map_mul]
        apply WithZero.log_mul <;> simp }
  let L := order.toIntLinearMap.rangeRestrict
  suffices Module.Finite ℤ (Additive G) by
    exact (Group.fg_iff_subgroup_fg G).mp
      (AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp this))
  have hker : Module.Finite ℤ L.ker := by
    apply fg_at_all_places (f.comp L.ker.subtype.toAddMonoidHom)
      (hinj.comp (Subtype.val_injective))
    intro x v
    change v.valuation K ((f x.val).toMul : K) ≤ 1
    by_cases hv : v ∈ D
    · have e : L x.val = 0 := LinearMap.mem_ker.mp x.property
      have he : WithZero.log (v.valuation K ((f x.val).toMul : K)) = 0 :=
        congrFun (congrArg Subtype.val e) ⟨v,hv⟩
      exact le_of_eq (by rw [← WithZero.exp_log (x := v.valuation K ((f x.val).toMul : K))
        (by simp), he, WithZero.exp_zero])
    exact (not_not.mp hv) _ x.val.toMul.property
  exact Module.Finite.of_exact (LinearMap.exact_subtype_ker_map L) (by
    intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨x,Subtype.ext hx⟩)

/-- A multiplicative chart transports a seed by multipliers that remain
admissible when viewed from the seed. -/
def reaches (H : K → Submonoid Kˣ) (y z : K) :=
  ∃ u : Kˣ, u ∈ H y ∧ y * u = z

omit [NumberField K] in
lemma thin_chart {H : K → Submonoid Kˣ} {Y : Set K}
    (thin : Thin Y (reaches H)) (stable : ∀ y ∈ Y, ∀ u ∈ H y, y * u ∈ Y)
    (down : ∀ y, ∀ u ∈ H y, H (y * u) ≤ H y)
    {y : K} (hy : y ∈ Y) (hne : y ≠ 0) :
    Thin (H y : Set Kˣ) (fun a b => b / a ∈ H y) := by
  intro x hx
  obtain ⟨v,hv⟩ := thin (fun i => y * (x i : K)) (fun i => stable y hy (x i) (hx i))
  refine ⟨v, fun i j hij => ?_⟩
  obtain ⟨b,hb,e⟩ := hv i j hij
  have eb : b = x (v j) / x (v i) := by
    apply eq_div_iff_mul_eq'.mpr
    apply Units.ext
    rw [Units.val_mul, mul_comm]
    rw [mul_assoc] at e
    exact mul_left_cancel₀ hne e
  rw [← eb]
  exact down y _ (hx _) hb

theorem finite_charts {H : K → Submonoid Kˣ} {Y : Set K}
    (nz : ∀ y ∈ Y, y ≠ 0)
    (integral : ∀ᶠ v : Place K in cofinite, ∀ y ∈ Y, v.valuation K y ≤ 1)
    (thin : Thin Y (reaches H)) (stable : ∀ y ∈ Y, ∀ u ∈ H y, y * u ∈ Y)
    (down : ∀ y, ∀ u ∈ H y, H (y * u) ≤ H y) :
    ∃ C : Finset K, ∃ B : K → Finset Kˣ, (∀ y ∈ C, y ∈ Y ∧
      Submonoid.closure (B y : Set Kˣ) = H y) ∧
      ∀ x, x ∈ Y ↔ ∃ y ∈ C, ∃ u ∈ Submonoid.closure (B y : Set Kˣ), y * u = x := by
  have fg (y : K) (hy : y ∈ Y) : Submonoid.FG (H y) := by
    apply fg_by_division _ (thin_chart thin stable down hy (nz y hy))
    apply fg_at_good_places
    filter_upwards [integral, almost_le y⁻¹] with v hv hi
    intro u hu
    have le := mul_le_mul' hi (hv _ (stable y hy u hu.1))
    rwa [← map_mul, inv_mul_cancel_left₀ (nz y hy), one_mul] at le
  have bases (y : K) :
      ∃ B : Finset Kˣ, y ∈ Y → Submonoid.closure (B : Set Kˣ) = H y := by
    by_cases hy : y ∈ Y
    · obtain ⟨U,he,hf⟩ := (Submonoid.fg_iff _).mp (fg y hy)
      exact ⟨hf.toFinset,fun _ => by simpa using he⟩
    exact ⟨∅,fun h => (hy h).elim⟩
  choose B hb using bases
  obtain ⟨C,hc,cover⟩ := thin.basis
  refine ⟨C,B,fun y hy => ⟨hc _ hy,hb y (hc _ hy)⟩,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨y,hy,u,hu,rfl⟩ := cover x hx
    exact ⟨y,hy,u,by rwa [hb y (hc _ hy)],rfl⟩
  · rintro ⟨y,hy,u,hu,rfl⟩
    rw [hb y (hc _ hy)] at hu
    exact stable y (hc y hy) u hu

variable {s : Finset K} {σ : K ≃ₐ[ℚ] K} {M : Prop} {T : Finset (K × ℤ)}

omit [NumberField K] in
lemma fits.mul {y u v : K} {t : K × ℤ} (hu : fits s y u t) (hv : fits s y v t) :
    fits s y (u * v) t := by
  rw [fits, mul_zpow]
  refine ⟨(O s).mul_mem hu.1 hv.1, ?_⟩
  have h := (O s).add_mem hu.2 ((O s).mul_mem hu.1 hv.2)
  convert h using 1
  ring

omit [NumberField K] in
lemma fits.descend {y u v : K} {t : K × ℤ} (hu : fits s y u t)
    (hv : fits s (y*u) v t) : fits s y v t := by
  refine ⟨hv.1, ?_⟩
  have h := (O s).sub_mem hv.2 ((O s).mul_mem hu.2 ((O s).sub_mem hv.1 (O s).one_mem))
  rw [mul_zpow] at h
  convert h using 1
  ring

def chart (s : Finset K) (T : Finset (K × ℤ)) (σ : K ≃ₐ[ℚ] K) (M : Prop)
    (y : K) : Submonoid Kˣ where
  carrier := {u | (M → (u : K) * σ u = 1) ∧ ∀ t ∈ T, fits s y (u : K) t}
  one_mem' := by simp [fits]
  mul_mem' := by
    intro u v hu hv
    refine ⟨fun hm => ?_,fun t ht => (hu.2 t ht).mul (hv.2 t ht)⟩
    rw [Units.val_mul, map_mul, mul_mul_mul_comm, hu.1 hm, hv.1 hm, one_mul]

lemma chart_descend (y : K) (u : Kˣ) (hu : u ∈ chart s T σ M y) :
    chart s T σ M (y * u) ≤ chart s T σ M y :=
  fun _ hv => ⟨hv.1, fun t ht => (hu.2 t ht).descend (hv.2 t ht)⟩

theorem chart_thin {Y : Set K} (nz : ∀ y ∈ Y, y ≠ 0)
    (norm : M → ∀ z ∈ Y, z * σ z = 1)
    (h : ∀ t ∈ T, Bounded s Y (fun z => z^t.2))
    (h' : ∀ t ∈ T, ∃ r, Bounded r Y (fun z => (z^t.2)⁻¹)) :
    Thin Y (reaches (chart s T σ M)) := by
  have thin := Thin.family (Y := Y) (R := fun t y z => fits s y (z/y) t) T
    (fun t ht => thin_term t nz (h t ht) (h' t ht))
  intro x hx
  obtain ⟨u,hu⟩ := thin x hx
  refine ⟨u, fun i j hij => ?_⟩
  let a := x (u i)
  let b := x (u j)
  have ha : a ≠ 0 := nz _ (hx _)
  have hb : b ≠ 0 := nz _ (hx _)
  refine ⟨Units.mk0 (b/a) (div_ne_zero hb ha), ⟨fun hm => ?_,hu i j hij⟩, ?_⟩
  · change b/a * σ (b/a) = 1
    rw [map_div₀, div_mul_div_comm, norm hm b (hx _), norm hm a (hx _), div_one]
  · exact mul_div_cancel₀ _ ha

def locus (P : Finset (ℤ →₀ K)) (R : Subalgebra ℤ K) (σ : K ≃ₐ[ℚ] K) (M : Prop) :=
  {x : K | x ≠ 0 ∧ (M → x * σ x = 1) ∧ ∀ p ∈ P, evaluate p x ∈ R}

def scaledTerms (P : Finset (ℤ →₀ K)) (d : K) :=
  P.biUnion fun p => p.support.image (fun j => (d⁻¹ * p j, j))

/-- A single conductor works for every length of a multiplier word. -/
lemma chart_preserves {P : Finset (ℤ →₀ K)} {R : Subalgebra ℤ K} {d : K}
    (hd : d ≠ 0) (hR : ∀ z ∈ O s, d * z ∈ R) {y : K} (hy : y ∈ locus P R σ M)
    {u : Kˣ} (hu : u ∈ chart s (scaledTerms P d) σ M y) :
    y * u ∈ locus P R σ M := by
  refine ⟨mul_ne_zero hy.1 u.ne_zero, fun hm => ?_, fun p hp => ?_⟩
  · rw [map_mul, mul_mul_mul_comm,hy.2.1 hm,hu.1 hm,one_mul]
  have hdiff : evaluate p (y * u) - evaluate p y ∈ R := by
    rw [evaluate, evaluate, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine R.sum_mem fun j hj => ?_
    have h := hu.2 (d⁻¹ * p j,j) (mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨j,hj,rfl⟩⟩)
    have eq : p j * (y * u) ^ j - p j * y ^ j =
        d * (d⁻¹ * p j * y ^ j * ((u : K)^j - 1)) := by
      rw [mul_zpow]
      field_simp
    rw [eq]
    exact hR _ h.2
  simpa using R.add_mem hdiff (hy.2.2 p hp)

lemma pole_bounds {P : Finset (ℤ →₀ K)} {R : Subalgebra ℤ K}
    (hr : R ≤ O s) (σ : K ≃ₐ[ℚ] K) (M : Prop) :
    let Y := locus P R σ M
    ((∃ p ∈ P, ∃ j ∈ p.support, 0 < j) → Bounded s Y (fun z => z)) ∧
    ((∃ p ∈ P, ∃ j ∈ p.support, j < 0) → Bounded s Y (fun z => z⁻¹)) := by
  intro Y
  have hnz (y) (hy : y ∈ Y) : y ≠ 0 := hy.1
  have valid (p) (hp : p ∈ P) (y) (hy : y ∈ Y) : evaluate p y ∈ O s :=
    hr (hy.2.2 p hp)
  constructor
  · rintro ⟨p,hp,j,hj,hpos⟩
    exact pole_bound p.support p id (fun _ h => Finsupp.mem_support_iff.mp h)
      (Set.injOn_id _) ⟨j,hj,hpos⟩ hnz (valid p hp)
  · rintro ⟨p,hp,j,hj,hneg⟩
    refine pole_bound p.support p (fun j => -j)
      (fun _ h => Finsupp.mem_support_iff.mp h) (fun _ _ _ _ eq => neg_injective eq)
      ⟨j,hj,neg_pos.mpr hneg⟩ (fun z hz => inv_ne_zero (hnz _ hz)) ?_
    intro z hz
    simpa only [inv_zpow, zpow_neg, inv_inv, evaluate, Finsupp.sum] using valid p hp z hz

theorem finite_cover (P : Finset (ℤ →₀ K)) (R : Subalgebra ℤ K) (s : Finset K)
    (hr : R ≤ O s) (d : K) (hd : d ≠ 0) (hR : ∀ z ∈ O s, d * z ∈ R)
    (σ : K ≃ₐ[ℚ] K) (M : Prop)
    (nonconst : ∃ p ∈ P, ∃ j ∈ p.support, j ≠ 0)
    (active : M ∨ ((∃ p ∈ P, ∃ j ∈ p.support, 0 < j) ∧
      (∃ p ∈ P, ∃ j ∈ p.support, j < 0))) :
    ∃ C : Finset K, ∃ B : K → Finset Kˣ,
      (∀ y ∈ C, y ∈ locus P R σ M ∧ Submonoid.closure (B y : Set Kˣ) =
        chart s (scaledTerms P d) σ M y) ∧
      ∀ x, x ∈ locus P R σ M ↔
        ∃ y ∈ C, ∃ u ∈ Submonoid.closure (B y : Set Kˣ), y * u = x := by
  let Y := locus P R σ M
  let T := scaledTerms P d
  have hz (x) (hx : x ∈ Y) : x ≠ 0 := hx.1
  have norm (hm : M) (x) (hx : x ∈ Y) := hx.2.1 hm
  obtain ⟨pos,neg⟩ := pole_bounds (P := P) hr σ M
  have h (t : K × ℤ) (ht : t ∈ T) : Bounded s Y (fun z => z^t.2) := by
    obtain ⟨p,hp',hit⟩ := mem_biUnion.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    exact power_bound (fun hgt => pos ⟨p,hp',j,hj,hgt⟩) (fun hlt => neg ⟨p,hp',j,hj,hlt⟩)
  have hi (t : K × ℤ) (ht : t ∈ T) : ∃ r, Bounded r Y (fun z => (z^t.2)⁻¹) := by
    rcases active with hM|⟨hp,hneg⟩
    · exact ⟨_,inverse_bound (h t ht) (norm hM)⟩
    exact ⟨s, by simpa only [zpow_neg] using
      (power_bound (m := -t.2) (fun _ => pos hp) (fun _ => neg hneg))⟩
  have integral : ∀ᶠ v : Place K in cofinite, ∀ y ∈ Y, v.valuation K y ≤ 1 := by
    rcases active with hM|⟨hp,_⟩
    · obtain ⟨p,hp,j,hj,hne⟩ := nonconst
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have tr := ((neg ⟨p,hp,j,hj,hlt⟩).transport σ).almost
        filter_upwards [tr] with v hv
        intro z hz'
        have hσ : σ z = z⁻¹ := (inv_eq_of_mul_eq_one_right (norm hM z hz')).symm
        simpa only [map_inv₀, hσ, inv_inv] using hv z hz'
      · exact (pos ⟨p,hp,j,hj,hgt⟩).almost
    · exact (pos hp).almost
  exact finite_charts hz integral (chart_thin hz norm h hi)
    (fun _ hy _ hu => chart_preserves hd hR hy hu) chart_descend

end LaurentOrbits
end

theorem Conjectures.CenterManuscripts.LaurentMultiplierCover : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (S : Finset K),
    let D := Algebra.adjoin ℤ ((↑S : Set K) ∪ {x : K | IsIntegral ℤ x})
    ∀ (R : Subalgebra ℤ K), R ≤ D →
    ∀ d : K, d ≠ 0 → (∀ z ∈ D, d * z ∈ R) →
    ∀ (P : Finset (ℤ →₀ K)) (σ : K ≃ₐ[ℚ] K) (M : Prop),
    (∃ p ∈ P, ∃ j ∈ p.support, j ≠ 0) →
    (M ∨ ((∃ p ∈ P, ∃ j ∈ p.support, 0 < j) ∧ (∃ p ∈ P, ∃ j ∈ p.support, j < 0))) →
    let Y := {x : K | x ≠ 0 ∧ (M → x * σ x = 1) ∧
      ∀ p ∈ P, (p.sum fun j b => b * x^j) ∈ R}
    ∃ C : Finset K, ∃ B : K → Finset Kˣ,
      (∀ y ∈ C, y ∈ Y ∧ ∀ u : Kˣ, (u ∈ Submonoid.closure (B y : Set Kˣ) ↔
        (M → (u : K) * σ u = 1) ∧
        ∀ p ∈ P, ∀ j ∈ p.support, (u : K)^j ∈ D ∧
          d⁻¹ * p j * y^j * ((u : K)^j - 1) ∈ D)) ∧
      ∀ x : K, (x ∈ Y ↔ ∃ y ∈ C, ∃ u ∈ Submonoid.closure (B y : Set Kˣ), y * u = x)) := by
  classical
  intro K _ _ S D R hr d hd hR P σ M nonconst active Y
  obtain ⟨C,B,hc,cover⟩ := LaurentOrbits.finite_cover P R S hr d hd hR σ M nonconst active
  refine ⟨C,B,fun y hy => ⟨(hc y hy).1,fun u => ?_⟩,cover⟩
  rw [(hc y hy).2]
  change ((M → (u : K) * σ u = 1) ∧
    ∀ t ∈ LaurentOrbits.scaledTerms P d, LaurentOrbits.fits S y u t) ↔ _
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h p hp j hj
    exact h _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩)
  · intro h t ht
    obtain ⟨p,hp,h'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
    exact h p hp j hj
