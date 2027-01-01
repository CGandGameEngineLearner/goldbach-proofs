import Conjectures.LanglandsBridges.Assembly.AllPlaces
open IntermediateField Filter
open scoped Pointwise
noncomputable section
namespace DanusWeil.Places
theorem conj_ideals {B G : Type} [CommRing B] [Group G] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime]
    (ho : ∀ x : B, IsOpen (MulAction.stabilizer G x : Set G))
    (h : ∀ x : B, (∀ g : G, g • x = x) → (x ∈ P ↔ x ∈ Q)) :
    ∃ g : G, ∀ x : B, x ∈ P ↔ g • x ∈ Q := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.mpr ho
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have : SMulCommClass G A B := by
    refine ⟨fun g a b => ?_⟩
    change g • ((a:B)*b) = (a:B)*(g • b)
    rw [smul_mul',show g • (a:B) = a from a.property g]
  obtain ⟨g,e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := G)
    (A := A) P Q (Ideal.ext fun x => h x x.property)
  exact ⟨g,fun x => by rw [e,Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]⟩

variable (F : Type) [Field F] {Γ Δ : Type} [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation (AlgebraicClosure F) Γ) (w : Valuation (AlgebraicClosure F) Δ)
local notation "AutF" => Gal(AlgebraicClosure F/F)
def both := bounded F v ⊓ bounded F w
instance bothAction : MulSemiringAction AutF (both F v w) where
  smul g x := ⟨g x,fun h => x.property.1 (h*g),fun h => x.property.2 (h*g)⟩
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g x.val y.val)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g x y := Subtype.ext (map_mul g x.val y.val)

theorem conjugator
    (he : (v.comap (algebraMap F _)).IsEquiv (w.comap (algebraMap F _))) :
    ∃ g : AutF, ∀ x : both F v w, v x.val < 1 ↔ w (g x.val) < 1 := by
  let P := Ideal.comap (Subring.inclusion (show both F v w ≤ bounded F v from inf_le_left)) (residueIdeal F v)
  let Q := Ideal.comap (Subring.inclusion (show both F v w ≤ bounded F w from inf_le_right)) (residueIdeal F w)
  have : CompactSpace AutF := absCompact F
  apply conj_ideals (G := AutF) P Q
  · intro x
    let K := adjoin F ({x.val} : Set (AlgebraicClosure F))
    have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.val)
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply Filter.mem_of_superset (K.fixingSubgroup_isOpen.mem_nhds (K.fixingSubgroup.one_mem))
    intro g hg
    exact Subtype.ext (hg ⟨x.val,mem_adjoin_simple_self F x.val⟩)
  · intro b hb
    let E := AlgebraicClosure F
    let T := perfectClosure F E
    have : IsGalois T E := by rw [isGalois_iff];constructor <;> infer_instance
    have hp : b.val ∈ T := by
      obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥T)
        (K := E) b.val).mpr fun σ => congrArg Subtype.val (hb (σ.restrictScalars F))
      exact (show (u : E) = b.val from hu) ▸ u.property
    obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp hp
    have h := he.lt_one_iff_lt_one (x := y)
    have hn : (ringExpChar F)^n ≠ 0 := pow_ne_zero _ (expChar_ne_zero F _)
    rw [Valuation.comap_apply,Valuation.comap_apply,hy,map_pow,map_pow,
      pow_lt_one_iff_of_nonneg zero_le hn,pow_lt_one_iff_of_nonneg zero_le hn] at h
    exact h

theorem clear_both (x : AlgebraicClosure F) (hx : v x ≤ 1) :
    ∃ y : AlgebraicClosure F, v y = 1 ∧ y ∈ both F v w ∧ x*y ∈ both F v w := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.range (fun g : AutF => g x),
      1 ≤ v (factor (t^(6^n))) ∧ v t ≤ v (factor (t^(6^n))) :=
    (eventually_all_finite (orbit_finite F x)).mpr fun t _ => eventually_dominates v t
  have hw : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.range (fun g : AutF => g x),
      1 ≤ w (factor (t^(6^n))) ∧ w t ≤ w (factor (t^(6^n))) :=
    (eventually_all_finite (orbit_finite F x)).mpr fun t _ => eventually_dominates w t
  obtain ⟨n,h1,h2,h3⟩ := ((eventually_unit v x hx).and (hh.and hw)).exists
  let z := factor (x^(6^n))
  have hz (g : AutF) : 1 ≤ v (g z) ∧ v (g x) ≤ v (g z) := by
    simpa only [z,factor,map_add,map_sub,map_mul,map_one,map_pow] using h2 _ ⟨g,rfl⟩
  have hwz (g : AutF) : 1 ≤ w (g z) ∧ w (g x) ≤ w (g z) := by
    simpa only [z,factor,map_add,map_sub,map_mul,map_one,map_pow] using h3 _ ⟨g,rfl⟩
  refine ⟨z⁻¹,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [Valuation.map_inv,show v z = 1 from h1,inv_one]
  · intro g
    rw [map_inv₀,Valuation.map_inv,inv_le_one₀ (zero_lt_one.trans_le (hz g).1)]
    exact (hz g).1
  · intro g
    rw [map_inv₀,Valuation.map_inv,inv_le_one₀ (zero_lt_one.trans_le (hwz g).1)]
    exact (hwz g).1
  · intro g
    rw [map_mul,map_inv₀,← div_eq_mul_inv,Valuation.map_div,div_le_one₀ (zero_lt_one.trans_le (hz g).1)]
    exact (hz g).2
  · intro g
    rw [map_mul,map_inv₀,← div_eq_mul_inv,Valuation.map_div,div_le_one₀ (zero_lt_one.trans_le (hwz g).1)]
    exact (hwz g).2

theorem extends_conjugate
    (he : (v.comap (algebraMap F _)).IsEquiv (w.comap (algebraMap F _))) :
    ∃ g : AutF, v.IsEquiv (w.comap g.toRingEquiv.toRingHom) := by
  obtain ⟨g,hg⟩ := conjugator F v w he
  refine ⟨g,Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  have h (x : AlgebraicClosure F) (hx : v x ≤ 1) :
      w (g x) ≤ 1 ∧ (v x < 1 ↔ w (g x) < 1) := by
    obtain ⟨y,hy,hu,hw⟩ := clear_both F v w x hx
    have heq : w (g y) = 1 := (hu.2 g).eq_or_lt.resolve_right
      (fun e => hy.not_lt ((hg ⟨y,hu⟩).mpr e))
    have hl : w (g (x*y)) ≤ 1 := hw.2 g
    have hh : v (x*y) < 1 ↔ w (g (x*y)) < 1 := hg ⟨x*y,hw⟩
    rw [map_mul,map_mul,heq,mul_one] at hl
    rw [map_mul,hy,mul_one,map_mul,map_mul,heq,mul_one] at hh
    exact ⟨hl,hh⟩
  intro x
  change v x ≤ 1 ↔ w (g x) ≤ 1
  refine ⟨fun hx => (h x hx).1,fun hw => ?_⟩
  by_contra! hx
  have h1 : v x⁻¹ < 1 := by rw [Valuation.map_inv,inv_lt_one₀ (zero_lt_one.trans hx)];exact hx
  have h2 := (h x⁻¹ h1.le).2.mp h1
  have hn := (map_ne_zero_iff g g.injective).mpr (v.pos_iff.mp (zero_lt_one.trans hx))
  rw [map_inv₀,Valuation.map_inv,inv_lt_one₀ (w.pos_iff.mpr hn)] at h2
  exact h2.not_ge hw
#print axioms extends_conjugate
end DanusWeil.Places
