import Lib.Shimura.WeakNeron.ProperTorsion.ExtensionTorsion
import Lib.Shimura.WeakNeron.ProperTorsion.ImmersionDimension

/-! # The finite-set criterion for properness in positive characteristic -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct Pointwise
namespace New.WeakNeron.ProperTorsion

/-- Every smooth connected p-divisible group over an algebraically closed
field of characteristic p is an extension of a proper group by a split torus. -/
def DivisibleGroupStructure : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (N : Over (Spec (.of k))) [GrpObj N], SmConn N →
      (∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ N, ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ N, x ^ p = y) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
        (B : Over (Spec (.of k))) (_ : GrpObj B) (i : splitTorus (Spec (.of k)) X ⟶ N) (q : N ⟶ B),
        IsQuot i q ∧ IsProper B.hom

/-- Upper bound for every finite set of prime-to-characteristic torsion points
on an abelian variety of the indicated relative dimension. -/
def AbelianTorsionDegree : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B],
      SmConn B → IsProper B.hom → ∀ a : ℕ, SmoothOfRelativeDimension a B.hom →
      ∀ m : ℕ, (m : k) ≠ 0 → ∀ s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ B),
        (∀ x ∈ s, x ^ m = 1) → s.card ≤ m ^ (2 * a)

/-- Geometric reduction of the properness criterion. The two remaining inputs are
the proper quotient of a divisible group by a torus, and the degree of prime-to-p
multiplication on that quotient. -/
theorem isProper_of_many_torsion_of_quotient
    (quotient : DivisibleGroupStructure) (degree : AbelianTorsionDegree) : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (G : Over (Spec (.of k))) [GrpObj G], SmConn G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ m : ℕ, (m : k) ≠ 0 → ∀ s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G), (∀ x ∈ s, x ^ m = 1) → m ^ (2 * g) < m * s.card → IsProper G.hom := by
  intro k _ _ p _ _ G _ hG g hg m hm s hs hcard
  classical
  obtain ⟨N, _, ν, hN, hνmon, hνci, hpdiv, hlift, -, hdim⟩ :=
    exists_divisiblePart k p G hG
  obtain ⟨g', hg', hiso⟩ := hdim g hg
  obtain ⟨X, _, _, _, B, _, i, q, hq, hB⟩ :=
    quotient k p N hN hpdiv
  have hBC := hq.2.2.2.2.2.2
  have := hBC.2.1
  have := hBC.2.2.2.2
  have : ConnectedSpace B.left := GeometricallyConnected.connectedSpace_of_subsingleton B.hom
  obtain ⟨a, ha⟩ := exists_dim_of_preconnected B.hom (Classical.arbitrary _)
  have hga := dim_eq_add (IsLocalRing.closedPoint k) hq hg' ha

  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hcop : m.Coprime p := by
    have hnd : ¬ p ∣ m := fun h => hm ((CharP.cast_eq_zero_iff k p m).mpr h)
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr hnd)

  have hmono : Mono ν.left := inferInstance
  have hinj : ∀ y y' : 𝟙_ (Over (Spec (.of k))) ⟶ N, y ≫ ν = y' ≫ ν → y = y' := by
    intro y y' h
    ext1
    exact (cancel_mono ν.left).mp (by simpa using congrArg CommaMorphism.left h)

  have hlift' : ∀ x ∈ s, ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ N, y ≫ ν = x ∧ y ^ m = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := hlift x m hcop hm0 (hs x hx)
    refine ⟨y, hy, hinj _ _ ?_⟩
    rw [MonObj.pow_comp, hy, hs x hx, MonObj.one_comp]
  choose! f hf1 hf2 using hlift'
  have hfinj : Set.InjOn f s := by
    intro x hx x' hx' h; rw [← hf1 x hx, ← hf1 x' hx', h]
  have := hN.1
  have := hq.2.1
  let t := s.image f
  have ht : ∀ y ∈ t, y ^ m = 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hf2 x hx
  have hBcard := degree k B hBC hB a ha m hm (t.image (· ≫ q)) (by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [← MonObj.pow_comp, ht y hy, MonObj.one_comp])
  have hcardN : (s.image f).card ≤ m ^ (Module.finrank ℤ X + 2 * a) := by
    rw [pow_add]
    exact (card_le_mul_card_image N X B i q hq m hm t ht).trans (Nat.mul_le_mul_left _ hBcard)
  rw [Finset.card_image_of_injOn hfinj] at hcardN

  have hpt : Nonempty (𝟙_ (Over (Spec (.of k)))).left := by
    change Nonempty (Spec (.of k))
    infer_instance
  have hne : Nonempty N.left := ⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ N).left hpt.some⟩
  have hgle : g' ≤ g := relDim_le_of_isClosedImmersion k N G ν hνci hne g g' hg hg'

  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · exfalso
      have : m = 1 := by omega
      subst this; simp at hcard hcardN; omega
  have hlt : m ^ (2 * g) < m ^ (Module.finrank ℤ X + 2 * a + 1) := by
    calc m ^ (2 * g) < m * s.card := hcard
      _ ≤ m * m ^ (Module.finrank ℤ X + 2 * a) := Nat.mul_le_mul_left m hcardN
      _ = m ^ (Module.finrank ℤ X + 2 * a + 1) := by ring
  have hexp := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
  have ht : Module.finrank ℤ X = 0 := by omega
  have hgg : g ≤ g' := by omega
  have hP : IsProper N.hom := isProper_of_isQuot_of_finrank_eq_zero k N X B i q hq hB ht
  have : IsIso ν.left := by
    have := hiso hgg
    exact Functor.map_isIso (Over.forget (Spec (.of k))) ν
  have hw : G.hom = inv ν.left ≫ N.hom := by
    rw [← Over.w ν]; simp
  rw [hw]
  infer_instance

end New.WeakNeron.ProperTorsion
