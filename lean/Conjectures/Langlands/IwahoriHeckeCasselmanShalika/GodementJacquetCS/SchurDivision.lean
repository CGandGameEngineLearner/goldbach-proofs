
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurBase
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerUnique


/-!
# Integral division of Weyl alternants

The induction proving uniqueness doubles as a proof of divisibility. The
central recurrence goes backwards because all Satake parameters are units.
No inversion of a difference of two parameters occurs here.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {R : Type*} [CommRing R]

open scoped Classical in
/-- Restriction to the closed dominant chamber with extension by zero. -/
def chamber (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  if Antitone μ then alternant x μ else 0

theorem chamber_on (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    chamber x μ = alternant x μ := by simp [chamber, hμ]

theorem chamber_off (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : ¬Antitone μ) :
    chamber x μ = 0 := by simp [chamber, hμ]

theorem chamber_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      chamber x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * chamber x μ := by
  rw [chamber_on _ hμ, ← alternant_pieri hx]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : Antitone (fun i => μ i + if i ∈ S then 1 else 0)
  · exact chamber_on _ h
  · rw [chamber_off x h, alternant_wall x hμ S h]

theorem chamber_dvd {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n)) :
    ∀ μ, chamber x 0 ∣ chamber x μ := by
  refine coweight_induction (fun μ => chamber x 0 ∣ chamber x μ) (dvd_refl _) ?_ ?_ ?_
  · intro μ h
    rw [chamber_off x h]
    exact dvd_zero _
  · intro μ hμ h
    have hp : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    rw [← htop.dvd_mul_left, ← chamber_pieri hx μ hμ, hp]
    simpa using h
  · intro μ hμ ih S _ hs
    have hS : S ∈ (univ : Finset (Fin n)).powersetCard S.card :=
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
    have hsum := chamber_pieri hx μ hμ S.card
    rw [← add_sum_erase _ _ hS] at hsum
    have ht := dvd_mul_of_dvd_right ih (e z S.card)
    rw [← hsum] at ht
    exact (dvd_add_left (dvd_sum (fun T hT =>
      hs T (mem_powersetCard.mp (mem_erase.mp hT).2).2 (mem_erase.mp hT).1))).mp ht

open scoped Classical in
/-- Quotient in the ring itself. Its well-definedness on the entire
dominant chamber follows from `chamber_dvd`. -/
def divided (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  if h : chamber x 0 ∣ chamber x μ then h.choose else 0

theorem divided_spec {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n)) (μ : Fin n → ℤ) :
    chamber x 0 * divided x μ = chamber x μ := by
  have h := chamber_dvd hx htop μ
  rw [divided, dite_eq_left h]
  exact h.choose_spec.symm

variable [IsDomain R]

theorem divided_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n))
    (hne : chamber x 0 ≠ 0) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      divided x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * divided x μ := by
  apply mul_left_cancel₀ hne
  rw [mul_sum, mul_left_comm (chamber x 0), divided_spec hx htop]
  simp_rw [divided_spec hx htop]
  exact chamber_pieri hx μ hμ r

end LanglandsAutomorphic.GodementJacquetCS.CS
