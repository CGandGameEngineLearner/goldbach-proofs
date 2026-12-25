module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem inlIdentityEqZero {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : FpSpace p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem valueEqZero_183 (φ : FpDual p) {n : ℕ} (h : n ∉ Set.range ι) : finsuppLcomapDomain ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [finsuppLcomapDomain, LinearMap.comp_apply, this, map_zero]

theorem zModEqZero_20 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : FpDual p) (v : FpSpace p) :
    finsuppLcomapDomain ι φ (zMod_14 ι' v) = 0 :=
  LinearMap.congr_fun (f := finsuppLcomapDomain ι φ ∘ₗ zMod_14 ι') (g := 0) (inlIdentityEqZero fun n => by
    rw [LinearMap.comp_apply, zModIdentity_10]
    exact valueEqZero_183 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem zModNeZero_5 {v : FpSpace p} (h : v ≠ 0) : zMod_14 ι v ≠ 0 := fun e => h (injectiveInProof_8 ι (e.trans (map_zero _).symm))

theorem zModIdentity_152 {g : eventuallyFixingGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : FpSpace p) : g.1 (zMod_14 ι v) = zMod_14 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ zMod_14 ι) (g := zMod_14 ι) (inlIdentityEqZero fun n => by simpa using h n) v

def ZModRangeCondition (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : eventuallyFixingGL p →* eventuallyFixingGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zMod_14 (t l) v) = zMod_14 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev OrderDualCondition (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem tendstoBound_2 {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) (s : Finset L) : ∃ δ : eventuallyFixingGL p →* eventuallyFixingGL p, ZModRangeCondition t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (zMod_14 (t a) v) = zMod_14 (t a) v := fun g => zModIdentity_152 fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have toLexIdentity : ∀ g, ∀ l ∈ s, ∀ v, (valuationEqOne_7 p (t a) g).1 (zMod_14 (t l) v) = zMod_14 (t l) v := fun g l hl => zModIdentity_152 fun n =>
      subgroupZModRangeEq _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (valuationEqOne_7 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (inlIdentityEqZero fun n => by
        change (valuationEqOne_7 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((valuationEqOne_7 p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← zModIdentity_10, new, zModIdentity_22, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← zModIdentity_10, (hδ h).1 l hl, toLexIdentity g l hl, toLexIdentity g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, subgroupZModRangeEq _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => valuationEqOne_7 p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (valuationEqOne_7 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, zModIdentity_22]
      · rw [(hδ g).1 l hl, toLexIdentity g l hl]
    · change (valuationEqOne_7 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), subgroupZModRangeEq _ g (hn a (Finset.mem_insert_self a s))]

theorem ZModRangeCondition.toLinearMapOnePoint [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p} (h : ZModRangeCondition t Finset.univ δ)
    (g : eventuallyFixingGL p) (l : L) (φ : FpDual p) : toLinearMapOnePoint (δ g) (finsuppLcomapDomain (t l) φ) = finsuppLcomapDomain (t l) (toLinearMapOnePoint g φ) := inlIdentityEqZero fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change finsuppLcomapDomain (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← zModIdentity_10, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [zModIdentity_18, zModIdentity_18]; rfl
    · rw [zModEqZero_20 (ht ne), zModEqZero_20 (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, valueEqZero_183 _ fun h' => h₁ ⟨l, h'⟩,
      valueEqZero_183 _ fun h' => h₁ ⟨l, h'⟩]

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
