import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterCriterion
import Lib.Shimura.WeakNeron.TorsionDegree.Multiplicative

/-! # Reduction of the proper-group torsion estimate to abelian schemes

In characteristic `p`, the stabilized image of multiplication by `p` contains
all invertible-order torsion. On that subgroup every positive multiple is
surjective, so it satisfies the abelian-scheme interface used by the cube theorem.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

/-- The finite-set torsion estimate using the given additive abelian-scheme structure. -/
def AbelianSchemeTorsionDegree : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [IsAbelianScheme B]
    [GeometricallyConnected B.hom] (g : ℕ), SmoothOfRelativeDimension g B.hom →
    ∀ (m : ℕ), (m : k) ≠ 0 → ∀ (s : Finset (𝟙_ _ ⟶ B)),
      (∀ x ∈ s, m • x = 0) → s.card ≤ m ^ (2*g)

private theorem bound_of_prime_divisible (degree : AbelianSchemeTorsionDegree)
    {k : Type} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    [IsProper B.hom] [GeometricallyConnected B.hom] {g m : ℕ} (hg : SmoothOfRelativeDimension g B.hom)
    (hdiv : ∀ q : ℕ, q.Prime → (q : k) = 0 → ∀ y : 𝟙_ _ ⟶ B, ∃ x, x ^ q = y)
    (hm : (m : k) ≠ 0) (s : Finset (𝟙_ _ ⟶ B)) (hs : ∀ x ∈ s, x ^ m = 1) :
    s.card ≤ m ^ (2*g) := by
  have := hg.smooth
  have all (n : ℕ) : n ≠ 0 → ∀ y : 𝟙_ _ ⟶ B, ∃ x, x ^ n = y := by
    induction n using Nat.recOnMul with
    | zero => exact fun hn => (hn rfl).elim
    | one => exact fun _ y => ⟨y, pow_one y⟩
    | prime q hq =>
      intro _
      by_cases h : (q : k) = 0
      · exact hdiv q hq h
      · obtain ⟨_,_,hsu⟩ := TorsionDegree.finite_etale_surjective_pow hg h
        intro y
        obtain ⟨x,hx⟩ := exists_lift_point (𝟙 B ^ q) y
        exact ⟨x, by simpa only [MonObj.comp_pow, Category.comp_id] using hx⟩
    | mul a b ia ib =>
      intro hn y
      obtain ⟨z,rfl⟩ := ib (right_ne_zero_of_mul hn) y
      obtain ⟨x,rfl⟩ := ia (left_ne_zero_of_mul hn) z
      exact ⟨x, pow_mul x a b⟩
  let add := TorsionDegree.additiveGroup B
  have hsur (n : ℕ) (hn : n ≠ 0) : Surjective (n • 𝟙 B).left := by
    apply surjective_of_rationalPoints
    intro y
    obtain ⟨x,hx⟩ := all n hn y
    exact ⟨x, by rw [comp_nsmul, Category.comp_id]; exact (TorsionDegree.point_nsmul_eq_pow x n).trans hx⟩
  let ab : IsAbelianScheme B := { nsmul_surjective := hsur }
  exact degree k B g hg m hm s fun x hx => (TorsionDegree.point_nsmul_eq_pow x m).trans (hs x hx)

/-- A bound on actual additive abelian schemes yields the required bound on
every smooth connected proper commutative group. -/
theorem abelianTorsionDegree_of_abelianScheme (degree : AbelianSchemeTorsionDegree) :
    AbelianTorsionDegree := by
  classical
  intro k _ _ G _ hG hpr g hg m hm s hs
  obtain ⟨hcomm,hsm,hsep,hqc,hgc⟩ := id hG
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hzero
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    obtain ⟨N,_,ν,hN,hν,hci,hdiv,hlift,-,hdim⟩ := exists_divisiblePart k (ringChar k) G hG
    obtain ⟨g',hg',-⟩ := hdim g hg
    have := hN.1
    have := hN.2.2.2.2
    have : IsProper N.hom := by rw [← Over.w ν]; infer_instance
    have hm0 : m ≠ 0 := fun e => hm (by rw [e,Nat.cast_zero])
    have hc : m.Coprime (ringChar k) := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
      (fun h => hm ((CharP.cast_eq_zero_iff k (ringChar k) m).mpr h)))
    have hinj {x y : 𝟙_ (Over (Spec (.of k))) ⟶ N} (h : x ≫ ν = y ≫ ν) : x = y := by
      exact Over.OverMorphism.ext ((cancel_mono ν.left).mp (congrArg CommaMorphism.left h))
    have H (x) (hx : x ∈ s) : ∃ y : 𝟙_ _ ⟶ N, y ≫ ν = x ∧ y ^ m = 1 := by
      obtain ⟨y,hy⟩ := hlift x m hc hm0 (hs x hx)
      refine ⟨y,hy,hinj ?_⟩
      rw [MonObj.pow_comp, hy, hs x hx, MonObj.one_comp]
    choose! t ht ht' using H
    have hcard := bound_of_prime_divisible degree N hg' (fun q hq hz => by
      have he : ringChar k = q := CharP.ringChar_of_prime_eq_zero hq hz
      simpa only [← he] using hdiv) hm (s.image t)
      (fun y hy => by obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact ht' x hx)
    rw [Finset.card_image_of_injOn (fun x hx y hy he => (ht x hx).symm.trans ((congrArg (· ≫ ν) he).trans (ht y hy)))] at hcard
    have hne : Nonempty N.left := ⟨(1 : 𝟙_ _ ⟶ N).left (IsLocalRing.closedPoint k)⟩
    have hle := relDim_le_of_isClosedImmersion k N G ν hci hne g g' hg hg'
    exact hcard.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm0) (by omega))
  · apply bound_of_prime_divisible degree G hg _ hm s hs
    intro q hq hz
    exact (hq.ne_zero ((CharP.ringChar_of_prime_eq_zero hq hz).symm.trans hzero)).elim

end New.WeakNeron.ProperTorsion
