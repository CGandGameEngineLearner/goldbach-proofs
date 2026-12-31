-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ChebyshevPolynomial
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw

open Complex Filter MeasureTheory Matrix
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Polynomial.Chebyshev (S)
open Automorphic (IsChar)
open scoped MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ X
namespace Cheb
variable {p : Nat.Primes} {F G : LG p → ℂ} {β : Multiset ℂ}

theorem sp_eq {z : ℂ} {n : ℕ} (h : ‖z‖ = ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2)) (j c) : sp (p : ℕ) j c z = (z / ‖z‖) ^ j * spinChar n c := by
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  rw [sp]; congr 3
  rw [h, Real.logb_rpow (by linarith) p1.ne', show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast]

theorem map_sp_eq_map_pow_of_norm_eq_one (h : ∀ z ∈ β, ‖z‖ = 1) (j c) : β.map (sp (p : ℕ) j c) = β.map (· ^ j) :=
  Multiset.map_congr rfl fun z m => by rw [sp_eq (n := 0) (by simp [h z m]), h z m]; simp [spinChar_zero]

theorem semi_unit (h : ∀ z ∈ β, ‖z‖ = 1) : Semi F β ↔ ∀ g (n : ℕ), WeilGroup.deg g.1 = n → F g = (β.map (· ^ n)).sum := by
  simp only [Semi, map_sp_eq_map_pow_of_norm_eq_one h]
  exact and_iff_right fun z m => ⟨0, by simp [h z m]⟩

theorem good (c : IsChar 2 F) {x y : ℂ} (h : Means F {x, y}) (e : x * y = 1) {m : ℕ} (k : ∀ g, G g = (S ℂ m).eval (F g)) : Semi G (sym m {x, y}) := by
  have a := (Mean.small h.1 x (by simp)).2
  have b := (Mean.small h.1 y (by simp)).2
  have n : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, e, norm_one]
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hy : ‖y‖ = 1 := by simpa [hx] using n
  have u : ∀ z ∈ ({x, y} : Multiset ℂ), ‖z‖ = 1 := by simp [hx, hy]
  have s := (semi_unit u).1 ((s_semi p 2 F _ c).1.2 ⟨h, by rw [map_sp_eq_map_pow_of_norm_eq_one u]; norm_num⟩)
  rw [Symm.pair_range]
  refine (semi_unit fun z m => ?_).2 fun g n d => ?_
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    simp [hx, hy]
  · rw [k, s g n d, Multiset.map_map, show Multiset.sum _ = x ^ n + y ^ n by simp, pair (by rw [← mul_pow, e, one_pow])]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_pow, ← pow_mul, mul_comm n]

variable {B : DeltaBase} {d : ℕ} {φ : B.Z → ℂ}
theorem loc (h : IsChar d φ) (p) : IsChar d (φ ∘ B.j p) := h.comp (B.j p).toMonoidHom (B.j p).continuous

theorem data (hd : B.St_data) (c : IsChar d φ) (s : B.Still φ) {β : ℕ → Multiset ℂ} {μ} {a : ℕ → ℝ} (h : FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ)
    (k : ∀ p : Nat.Primes, Semi (φ ∘ B.j p) (β p) ∧ a p = d - (β p).card) : ∃ ε, B.Data φ β μ a ε := by
  obtain ⟨β', μ', a', ε, D⟩ := B.exists_data c
  have h1 (p : Nat.Primes) : β' p = β p := means_unique (loc c p) ((s_semi p d _ _ (loc c p)).1.1 (k p).1).1 (D.2.2.2 p).1
  have h2 (p : Nat.Primes) : a' p = a p := by rw [(D.2.2.2 p).2, artin, (s_semi p d _ _ (loc c p)).2 (k p).1, (loc c p).map_one, h1, (k p).2]; simp
  obtain rfl := ((hd _ _ _ _ _ _ c D).2 s).1 μ h
  exact ⟨ε, by simpa only [DeltaBase.Data, h1, h2] using D⟩

theorem triv (hd : B.St_data) (c : IsChar 1 φ) (h : ∀ᶠ p in cofinite, φ (B.θ p) = 1) : (∀ w, φ (B.ι w) = 1) ∧ ∀ p g, φ (B.j p g) = 1 := by
  have o : FiniteCoverTheory.HasShifts ((1 : B.Z → ℂ) ∘ B.ι) {0} := by convert FiniteCoverTheory.HasShifts.one 0 using 2 <;> simp
  obtain ⟨ε, D⟩ := data hd Automorphic.isChar_one (fun _ => rfl) (β := fun _ => {1}) (a := 0) o fun p => ⟨(semi_unit (by simp)).2 (by simp), by simp⟩
  obtain ⟨β, μ, a, ε', D'⟩ := B.exists_data c
  obtain ⟨h1, rfl, -⟩ := (EpsilonFactors₂.s_eqn s_cancel).uniq D'.2.1 D.2.1 (((hd _ _ _ _ _ _ c D').1.and h).mono fun p ⟨x, y⟩ => by
    obtain ⟨z, e⟩ := Multiset.card_eq_one.1 (show (β p).card = 1 by simpa [LanglandsGroupStatements.FunctorialLifts₂.ps, c.map_one, eq_comm] using x 0)
    have := x 1
    simp_all [LanglandsGroupStatements.FunctorialLifts₂.ps])
  refine ⟨congrFun (D'.2.2.1.unique o), fun p g => ?_⟩
  have s := (semi_unit (by simp)).1 ((s_semi p 1 _ {1} (loc c p)).1.2 ⟨(show β p = {1} from congrFun h1 p) ▸ (D'.2.2.2 p).1, by rw [map_sp_eq_map_pow_of_norm_eq_one (by simp)]; simp⟩)
  obtain ⟨n, e | e⟩ := (WeilGroup.deg g.1).eq_nat_or_neg
  · simpa using s g n e
  · simpa [c.map_inv] using congrArg star (s g⁻¹ n (by simp [deg_inv, e]))

end Cheb
open Cheb

theorem s_deltaSym (B : DeltaBase) (hd : B.St_data) (hm : B.St_deltaMatch) : B.St_sym := by
  intro b ρ m φ h ev c st k
  have D := hm b ρ h ev
  have t : IsChar 2 fun z => (ρ z).1.trace :=
    ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous,
      fun z => (ρ z).2, fun _ => rfl⟩
  have out (p : Nat.Primes) : ∃ x y, x * y = 1 ∧
      roots (1 : DirichletCharacter ℂ 1) b p = {x, y} := by
    have o : (1 : DirichletCharacter ℂ 1) (p : ℕ) = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
    obtain ⟨x, y, -, a, r⟩ := Symm.roots_good (1 : DirichletCharacter ℂ 1) b
      (p := (p : ℕ)) (by rw [o]; exact one_ne_zero)
    exact ⟨x, y, a.trans o, r⟩
  obtain ⟨di, dp⟩ := triv hd (Link.ST.CompactGroupLaw.isChar_det ρ) (ev.mono fun p r => by
    obtain ⟨x, y, a, e⟩ := out p
    rw [det_eq_prod_roots_charpoly, r, e]; simpa using a)
  refine data hd c st ?_ fun p => ?_
  · convert positiveShifts (n := 11) (by decide) D.2.2.1 m using 2 with w
    exact k _ (di w)
  · obtain ⟨x, y, a, r⟩ := out p
    simp only [r]
    exact ⟨good (loc t p) (r ▸ (D.2.2.2 p).1) a fun g => k _ (dp p g),
      by rw [Symm.pair_range]; simp⟩

end GeneralLinearForms.ClassicalNewforms
