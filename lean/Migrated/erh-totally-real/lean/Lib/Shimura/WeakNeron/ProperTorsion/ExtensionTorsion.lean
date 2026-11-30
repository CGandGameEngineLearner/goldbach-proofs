import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient

/-! # A finite set of torsion points in an extension by a split torus -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct Pointwise
namespace New.WeakNeron.ProperTorsion

open scoped Classical in
theorem card_le_mul_card_image {k : Type} [Field k] [IsAlgClosed k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (B : Over (Spec (.of k))) [GrpObj B] (i : splitTorus (Spec (.of k)) X ⟶ G)
    (q : G ⟶ B) (hQ : IsQuot i q) (m : ℕ) (hm : (m : k) ≠ 0)
    (s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G)) (hs : ∀ x ∈ s, x ^ m = 1) :
    s.card ≤ m ^ Module.finrank ℤ X * (s.image (· ≫ q)).card := by
  classical
  obtain ⟨hi, hq, -, -, -, hk, -⟩ := hQ
  let P := 𝟙_ (Over (Spec (.of k)))
  let I := IsMonHom.monoidHom i P
  let Q := IsMonHom.monoidHom q P
  have hIinj : Function.Injective I := fun a b h => hk.hom_ext h (toUnit_unique _ _)
  have hm0 : m ≠ 0 := by rintro rfl; exact hm Nat.cast_zero
  obtain ⟨e⟩ := nonempty_torus_points_mulEquiv k X
  obtain ⟨-, hTcard⟩ := divisible_and_card e m hm
  have hTfin : Finite {t : P ⟶ splitTorus (Spec (.of k)) X // t ^ m = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hTcard]; exact pow_ne_zero _ hm0)
  let : Fintype {t : P ⟶ splitTorus (Spec (.of k)) X // t ^ m = 1} := Fintype.ofFinite _
  have hfib : ∀ b ∈ s.image Q, (s.filter (fun x => Q x = b)).card ≤ m ^ Module.finrank ℤ X := by
    intro b hb
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hb
    have hsub : s.filter (fun x => Q x = Q x₀) ⊆
        Finset.univ.image (fun t : {t : P ⟶ splitTorus (Spec (.of k)) X // t ^ m = 1} => x₀ * I t.1) := by
      intro x hx
      obtain ⟨hxs, hxq⟩ := Finset.mem_filter.1 hx
      have hy : (x₀⁻¹ * x) ≫ q = 1 := by change Q (x₀⁻¹ * x) = 1; rw [map_mul, map_inv, hxq, inv_mul_cancel]
      let t := hk.lift (x₀⁻¹ * x) (toUnit _) (by rw [hy, Hom.one_def])
      have ht : I t = x₀⁻¹ * x := hk.lift_fst _ _ _
      have htm : t ^ m = 1 := by
        apply hIinj; rw [map_pow, ht, map_one, mul_pow, inv_pow, hs x hxs, hs x₀ hx₀, inv_one, _root_.one_mul]
      refine Finset.mem_image.2 ⟨⟨t, htm⟩, Finset.mem_univ _, ?_⟩
      change x₀ * I t = x; rw [ht, mul_inv_cancel_left]
    calc (s.filter (fun x => Q x = Q x₀)).card ≤ _ := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = m ^ Module.finrank ℤ X := by rw [Finset.card_univ, Fintype.card_eq_nat_card, hTcard]
  exact Finset.card_le_mul_card_image s _ hfib

theorem card_le : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Spec (.of k))) [GrpObj G], IsCommMonObj G → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : Over (Spec (.of k))) [GrpObj B] (i : splitTorus (Spec (.of k)) X ⟶ G) (q : G ⟶ B), IsQuot i q → ∀ a : ℕ, ∀ m : ℕ, (m : k) ≠ 0 → Nat.card {b : 𝟙_ (Over (Spec (.of k))) ⟶ B // b ^ m = 1} = m ^ (2 * a) → ∀ s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G), (∀ x ∈ s, x ^ m = 1) → s.card ≤ m ^ (Module.finrank ℤ X + 2 * a) := by
  classical
  intro k _ _ G _ hGc X _ _ _ B _ i q hQ a m hm hBcard s hs
  have := hQ.2.1
  let P := 𝟙_ (Over (Spec (.of k)))
  let Q := IsMonHom.monoidHom q P
  have hm0 : m ≠ 0 := by rintro rfl; exact hm Nat.cast_zero
  have hBfin : Finite {b : P ⟶ B // b ^ m = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hBcard]; exact pow_ne_zero _ hm0)
  have himg : (s.image Q).card ≤ m ^ (2 * a) := by
    rw [← hBcard, ← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun y => ⟨y.1, ?_⟩) (fun y z h => Subtype.ext (congrArg Subtype.val h :))
    obtain ⟨x, hx, hy⟩ := Finset.mem_image.1 y.2; rw [← hy, ← map_pow, hs x hx, map_one]
  calc s.card ≤ m ^ Module.finrank ℤ X * (s.image Q).card := card_le_mul_card_image G X B i q hQ m hm s hs
    _ ≤ m ^ Module.finrank ℤ X * m ^ (2 * a) := Nat.mul_le_mul_left _ himg
    _ = m ^ (Module.finrank ℤ X + 2 * a) := (pow_add _ _ _).symm


theorem isProper_of_isQuot_of_finrank_eq_zero : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Spec (.of k))) [GrpObj G] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : Over (Spec (.of k))) [GrpObj B] (i : splitTorus (Spec (.of k)) X ⟶ G) (q : G ⟶ B), IsQuot i q → IsProper B.hom → Module.finrank ℤ X = 0 → IsProper G.hom := by
  intro k _ _ G _ X _ _ _ B _ i q hQ hB hX
  obtain ⟨hi, hq, hf, hsu, ha, hp, -⟩ := hQ
  have hsub : Subsingleton X := Module.finrank_zero_iff.1 hX
  have : Mono q := ⟨fun {Y} x y hxy => by
    have h1 : (x * y⁻¹) ≫ q = toUnit _ ≫ η[B] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]; rfl
    have h2 : hp.lift _ _ h1 = 1 := by
      apply (splitTorusPointsEquiv (Spec (.of k)) X Y).injective
      refine MonoidHom.ext fun a => ?_
      have ha1 : a = 1 := by
        show a = Multiplicative.ofAdd 0; rw [← ofAdd_toAdd a, Subsingleton.elim (Multiplicative.toAdd a) 0]
      rw [ha1, map_one, map_one]
    have h3 := hp.lift_fst _ _ h1; rw [h2, MonObj.one_comp] at h3
    exact mul_inv_eq_one.1 h3.symm⟩
  have : Mono q.left := inferInstanceAs (Mono ((Over.forget _).map q))
  have : Flat q.left := hf
  have : Surjective q.left := hsu
  have : IsAffineHom q.left := ha
  have : IsIso q.left := Flat.isIso_of_surjective_of_mono q.left
  rw [← Over.w q]
  infer_instance

end New.WeakNeron.ProperTorsion
