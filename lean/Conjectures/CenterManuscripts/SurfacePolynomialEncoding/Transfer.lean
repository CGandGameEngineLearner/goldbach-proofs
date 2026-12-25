import Mathlib
import Conjectures.CenterManuscripts.SurfacePolynomialEncoding.Need

/-!
Ring transfer for Thm 2.1 (manuscript step: arbitrary characteristic zero rings).
From the field form `Thm21Field` we derive the task statement for every commutative ring
of characteristic zero, zero divisors allowed, and the coefficient descent for domains.
-/

namespace SurfacePolynomialEncoding

open Polynomial

/-- Pushing the equation along a ring map. -/
theorem map_eval (P : MvPolynomial (Fin 4) (Polynomial ℤ)) {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : ℕ) (x y z : Polynomial R) :
    Polynomial.map φ (MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R))
        ![(e : Polynomial R), x, y, z] P) =
      MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom S))
        ![(e : Polynomial S), Polynomial.map φ x, Polynomial.map φ y, Polynomial.map φ z] P := by
  have h := MvPolynomial.hom_eval₂ P (Polynomial.mapRingHom (Int.castRingHom R))
    (Polynomial.mapRingHom φ) ![(e : Polynomial R), x, y, z]
  rw [Polynomial.coe_mapRingHom] at h
  rw [h]
  have hc : (Polynomial.mapRingHom φ).comp (Polynomial.mapRingHom (Int.castRingHom R)) =
      Polynomial.mapRingHom (Int.castRingHom S) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [hc]
  congr 1
  funext i
  fin_cases i <;> simp

theorem enc_map (P : MvPolynomial (Fin 4) (Polynomial ℤ)) {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : ℕ) (x y z : Polynomial R) (h : Enc P R e x y z) :
    Enc P S e (Polynomial.map φ x) (Polynomial.map φ y) (Polynomial.map φ z) := by
  unfold Enc at h ⊢
  rw [← map_eval, h, Polynomial.map_zero]

/-- Every commutative ring of characteristic zero maps to a field of characteristic zero. -/
theorem exists_field (R : Type) [CommRing R] [CharZero R] :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), Nonempty (R →+* K) := by
  let S : Submonoid R := (nonZeroDivisors ℕ).map (Nat.castRingHom R)
  have hS : ∀ r ∈ S, ∃ n : ℕ, n ≠ 0 ∧ (n : R) = r := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hr
    exact ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp hn, rfl⟩
  have hdis : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro r hr hrS
    have hr0 : r = 0 := by simpa using hr
    obtain ⟨n, hn, hnr⟩ := hS r hrS
    rw [hr0] at hnr
    exact hn (by exact_mod_cast hnr)
  obtain ⟨p, hp, -, hpS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdis
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : CharZero (R ⧸ p) := by
    apply charZero_of_inj_zero
    intro n hn
    by_contra hne
    have hmem : ((n : ℕ) : R) ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using hn
    have hS' : ((n : ℕ) : R) ∈ S :=
      Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
    exact Set.disjoint_left.mp hpS hmem hS'
  exact ⟨FractionRing (R ⧸ p), inferInstance, inferInstance,
    ⟨(algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p)⟩⟩

theorem mem_three {α β : Type} (g : α → β) {x y z u : α} (hu : u ∈ ({x, y, z} : Set α)) :
    g u ∈ ({g x, g y, g z} : Set β) := by
  rcases hu with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- From the field form to the body of the task, for one `W`. -/
theorem body_of_field (W : ℕ → Prop) (P : MvPolynomial (Fin 4) (Polynomial ℤ)) (hdeg : P.totalDegree = 3)
    (hZ : ∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc P ℤ e x y z)
    (hK : ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K), Enc P K e x y z →
      ∀ u ∈ ({x, y, z} : Set (Polynomial K)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom K) h = u) :
    Body W P := by
  refine ⟨hdeg, ?_⟩
  intro R _ _ f e
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hW
    obtain ⟨x, y, z, h⟩ := (hZ e).mp hW
    exact ⟨_, _, _, enc_map P (Int.castRingHom R) e x y z h⟩
  · rintro ⟨x, y, z, h⟩
    obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_field R
    have hE : Enc P K e (Polynomial.map φ x) (Polynomial.map φ y) (Polynomial.map φ z) :=
      enc_map P φ e x y z h
    obtain ⟨hx, hxe⟩ := hK K e _ _ _ hE _ (Or.inl rfl)
    obtain ⟨hy, hye⟩ := hK K e _ _ _ hE _ (Or.inr (Or.inl rfl))
    obtain ⟨hz, hze⟩ := hK K e _ _ _ hE _ (Or.inr (Or.inr rfl))
    apply (hZ e).mpr
    refine ⟨hx, hy, hz, ?_⟩
    have hinj : Function.Injective (Polynomial.map (Int.castRingHom K)) :=
      Polynomial.map_injective _ (RingHom.injective_int _)
    apply hinj
    have h1 := map_eval P (Int.castRingHom K) e hx hy hz
    rw [hxe, hye, hze] at h1
    rw [Polynomial.map_zero]
    unfold Enc at hE
    rw [← hE]
    exact h1
  · intro hdom x y z h u hu
    let K := FractionRing R
    have hinj : Function.Injective (Polynomial.map (algebraMap R K)) :=
      Polynomial.map_injective _ (IsFractionRing.injective R K)
    have hE : Enc P K e (Polynomial.map (algebraMap R K) x) (Polynomial.map (algebraMap R K) y)
        (Polynomial.map (algebraMap R K) z) := enc_map P (algebraMap R K) e x y z h
    obtain ⟨g, hg⟩ := hK K e _ _ _ hE _ (mem_three (Polynomial.map (algebraMap R K)) hu)
    refine ⟨g, hinj ?_⟩
    rw [Polynomial.map_map, ← hg]
    congr 1
    exact RingHom.ext_int _ _

theorem task_of_field (h : Thm21Field) : TaskProp := by
  intro W hW
  obtain ⟨P, hdeg, hZ, hK⟩ := h W hW.1
  exact ⟨P, body_of_field W P hdeg hZ hK⟩

theorem task_of_full (h : Thm21Full) : TaskProp := by
  intro W hW
  exact h W hW.1

end SurfacePolynomialEncoding
