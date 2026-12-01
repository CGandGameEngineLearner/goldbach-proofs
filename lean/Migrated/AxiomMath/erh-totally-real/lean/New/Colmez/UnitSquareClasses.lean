import New.Colmez.PseudoThetaSeries
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Elements of `K^×` with prescribed valuations, modulo squares of units

For a number field `K` and a subgroup `μ` of finite index of the units of `𝓞 K`:

* `finiteIndex_map_powMonoidHom`: in a finitely generated commutative group the `k`-th powers
  of a subgroup of finite index form a subgroup of finite index (`k > 0`);
* `exists_unit_of_valued_eq_one`: an element of `K^×` of valuation `1` at every finite place is
  a unit of `𝓞 K`;
* **`finite_classes_of_valued_mem`**: if `T w` is a finite set of values for every finite place
  `w`, contained in `{1}` for almost all `w`, then the elements `u ∈ K^×` with
  `|u|_w ∈ T w` for all `w` form finitely many classes modulo `μ²` (`unitSquares K μ`).

Consumer: the sum over `u ∈ μ² \ K^×` of a pseudo-theta series is locally a finite sum
(`PseudoThetaAnalytic.lean`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain

/-- In a finitely generated commutative group, the `k`-th powers of the elements of a subgroup of
finite index form a subgroup of finite index. -/
theorem finiteIndex_map_powMonoidHom {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G)
    [H.FiniteIndex] {k : ℕ} (hk : 0 < k) : (H.map (powMonoidHom k)).FiniteIndex := by
  set N : Subgroup G := (powMonoidHom (H.index * k) : G →* G).range with hN
  have hle : N ≤ H.map (powMonoidHom k) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g ^ H.index, H.pow_index_mem g, by
      change (g ^ H.index) ^ k = g ^ (H.index * k)
      rw [pow_mul]⟩
  have htors : IsMulTorsion (G ⧸ N) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine isOfFinOrder_iff_pow_eq_one.2
      ⟨H.index * k, Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hk, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  have : Finite (G ⧸ N) := CommGroup.finite_of_fg_isMulTorsion _ htors
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le hle

variable (K : Type) [Field K] [NumberField K]

/-- An element of `K^×` of valuation `1` at every finite place is a unit of `𝓞 K`. -/
theorem exists_unit_of_valued_eq_one (u : Kˣ)
    (h : ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) (u : K)) = 1) :
    ∃ e : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e = u := by
  have hint : ∀ x : K, (∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) x) = 1) →
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := fun x hx ↦
    HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun w ↦ by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact (hx w).le
  obtain ⟨a, ha⟩ := hint u h
  obtain ⟨b, hb⟩ := hint ((u⁻¹ : Kˣ) : K) fun w ↦ by
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, h w, inv_one]
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, Units.ext ?_⟩
  exact ha

/-- The units of `𝓞 K` have finite image in `K^× ⧸ μ²` for `μ` of finite index. -/
theorem finite_range_units_mk (μ : Subgroup (𝓞 K)ˣ) [μ.FiniteIndex] :
    (Set.range fun e : (𝓞 K)ˣ ↦
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) :
        Kˣ ⧸ unitSquares K μ)).Finite := by
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have : (μ.map (powMonoidHom 2)).FiniteIndex := finiteIndex_map_powMonoidHom μ two_pos
  set f : (𝓞 K)ˣ → Kˣ ⧸ unitSquares K μ := fun e ↦
    (QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : Kˣ ⧸ unitSquares K μ)
    with hf
  have hcong : ∀ a b : (𝓞 K)ˣ, a⁻¹ * b ∈ μ.map (powMonoidHom 2) → f a = f b := by
    rintro a b ⟨m, hm, hmab⟩
    rw [hf]
    change (QuotientGroup.mk _ : Kˣ ⧸ unitSquares K μ) = QuotientGroup.mk _
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, ← hmab]
    exact ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) m, ⟨m, hm, rfl⟩, by
      change (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) m) ^ 2 =
        Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (m ^ 2)
      rw [map_pow]⟩
  refine (Set.finite_range fun c : (𝓞 K)ˣ ⧸ μ.map (powMonoidHom 2) ↦ f c.out).subset ?_
  rintro _ ⟨e, rfl⟩
  refine ⟨(QuotientGroup.mk e : (𝓞 K)ˣ ⧸ μ.map (powMonoidHom 2)), ?_⟩
  refine hcong _ _ ?_
  rw [← QuotientGroup.eq]
  exact QuotientGroup.out_eq' _

/-- **Finitely many classes modulo `μ²` with prescribed valuations**: if `T w` is a finite set
of values at every finite place `w`, contained in `{1}` for almost all `w`, the `u ∈ K^×` with
`|u|_w ∈ T w` for all `w` form finitely many classes modulo the squares of `μ`. -/
theorem finite_classes_of_valued_mem (μ : Subgroup (𝓞 K)ˣ) [μ.FiniteIndex]
    (T : ∀ _ : FinPlace K, Set (WithZero (Multiplicative ℤ))) (hT : ∀ w, (T w).Finite)
    (hT1 : {w | ¬ T w ⊆ {1}}.Finite) :
    {q : Kˣ ⧸ unitSquares K μ | ∃ u : Kˣ, (QuotientGroup.mk u : Kˣ ⧸ unitSquares K μ) = q ∧
      ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) (u : K)) ∈ T w}.Finite := by
  classical
  set W : Finset (FinPlace K) := hT1.toFinset with hW
  set A : Set Kˣ := {u | ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) (u : K)) ∈ T w}
    with hA
  have : ∀ w : W, Finite (T w.1) := fun w ↦ (hT w.1).to_subtype
  set vv : A → (∀ w : W, T w.1) := fun u w ↦ ⟨_, u.2 w.1⟩ with hvv
  set rep : (∀ w : W, T w.1) → Kˣ := fun c ↦
    if h : ∃ u : A, vv u = c then (h.choose : Kˣ) else 1 with hrep
  have hR := finite_range_units_mk K μ
  refine (Set.finite_iUnion fun c : (∀ w : W, T w.1) ↦
    hR.image fun r ↦ (QuotientGroup.mk (rep c) : Kˣ ⧸ unitSquares K μ) * r).subset ?_
  rintro q ⟨u, rfl, hu⟩
  have hex : ∃ u' : A, vv u' = vv ⟨u, hu⟩ := ⟨⟨u, hu⟩, rfl⟩
  have hrepc : rep (vv ⟨u, hu⟩) = (hex.choose : Kˣ) := by
    rw [hrep]
    simp only [hex, ↓reduceDIte]
  have hval : ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) ((hex.choose : Kˣ) : K)) =
      Valued.v (algebraMap K (LocField w) (u : K)) := by
    intro w
    by_cases hw : w ∈ W
    · have h1 := congrFun hex.choose_spec ⟨w, hw⟩
      exact congrArg Subtype.val h1
    · have hsub : T w ⊆ {1} := by
        by_contra hcon
        exact hw (by rw [hW, Set.Finite.mem_toFinset]; exact hcon)
      rw [Set.mem_singleton_iff.1 (hsub (hex.choose.2 w)), Set.mem_singleton_iff.1 (hsub (hu w))]
  obtain ⟨e, he⟩ := exists_unit_of_valued_eq_one K ((hex.choose : Kˣ)⁻¹ * u) fun w ↦ by
    have hne : Valued.v (algebraMap K (LocField w) (u : K)) ≠ 0 := fun h0 ↦
      u.ne_zero ((map_eq_zero _).1 ((map_eq_zero _).1 h0))
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_mul, map_inv₀, map_inv₀, hval w,
      inv_mul_cancel₀ hne]
  rw [Set.mem_iUnion]
  refine ⟨vv ⟨u, hu⟩, _, ⟨e, rfl⟩, ?_⟩
  change (QuotientGroup.mk (rep (vv ⟨u, hu⟩)) : Kˣ ⧸ unitSquares K μ) * QuotientGroup.mk _ = _
  rw [hrepc, he, ← QuotientGroup.mk_mul, mul_inv_cancel_left]

end ERH.Colmez
