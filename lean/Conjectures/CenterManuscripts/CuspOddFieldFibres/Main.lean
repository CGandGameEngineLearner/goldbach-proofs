import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Back2

/-! Assembly of the bijections. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type) [Field K] [NumberField K] (m : ℕ)

theorem Xn_ne (e : ℕ) (n : Fin (m + 1) → ℤ) : Xn K m e n ≠ 0 := by
  intro h
  apply not_unit_219 K m
  rw [xn_spec] at h
  refine isUnit_iff_exists_inv.mpr ⟨-15 - 106 * xn K m e n, ?_⟩
  linear_combination (-106) * h

theorem forward_inj (e : ℕ) (n n' : Fin (m + 1) → ℤ) (hn : n 0 = e + 1) (hn' : n' 0 = e + 1)
    (hx : xn K m e n = xn K m e n') (hy : yn K m e n = yn K m e n') : n = n' := by
  have hX : Xn K m e n = Xn K m e n' := by rw [xn_spec, xn_spec, hx]
  have hY : Yn K m e n = Yn K m e n' := by rw [yn_spec, yn_spec, hy]
  have hU : (UU K m 1 n : Loc K m) = UU K m 1 n' := by
    have h1 : Xn K m e n * ((UU K m 1 n : Loc K m) - (UU K m 1 n' : Loc K m)) = 0 := by
      have a := hY; rw [Yn, Yn, ← hX] at a; linear_combination a
    have := (mul_eq_zero.mp h1).resolve_left (Xn_ne K m e n)
    exact sub_eq_zero.mp this
  have j1 := jet_Un K m e n hn
  have j2 := jet_Un K m e n' hn'
  rw [hU] at j1
  obtain ⟨-, h⟩ := jet_eq _ _ _ _ _ (Pp_deg K m 1 n) (Pp_deg K m 1 n') j1 j2
  have hD : (2 * 3 ^ (12 * (e + 1)) : K) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero)
  have h2 := mul_left_cancel₀ (C_ne_zero.mpr hD) h
  have h3 := mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (1 / 2 : K) ≠ 0)) h2
  exact LL_inj K m 1 1 n n' h3

theorem iota_sol (e : ℕ) (x y : Loc K m)
    (h : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) + 2 * 3 ^ (12 * (e + 1)) * (31 + 219 * x) ^ 3) :
    (166 + 219 * iota K m y) ^ 2 = (31 + 219 * iota K m x) ^ 2 * (166 + 219 * iota K m y) +
      2 * 3 ^ (12 * (e + 1)) * (31 + 219 * iota K m x) ^ 3 := by
  have := congrArg (iota K m) h
  simp only [map_add, map_mul, map_pow, map_ofNat] at this
  exact this

theorem sol_xy (e : ℕ) (n : Fin (m + 1) → ℤ) :
    (166 + 219 * yn K m e n) ^ 2 = (31 + 219 * xn K m e n) ^ 2 * (166 + 219 * yn K m e n) +
      2 * 3 ^ (12 * (e + 1)) * (31 + 219 * xn K m e n) ^ 3 := by
  have := sol_n K m e n
  rw [xn_spec, yn_spec] at this
  unfold DL at this
  exact this

theorem iotaA_comm (r : ℤ) : iota K m (algebraMap ℤ (Loc K m) r) = algebraMap ℤ (RatFunc K) r := by
  rw [eq_intCast (algebraMap ℤ (Loc K m)), eq_intCast (algebraMap ℤ (RatFunc K)), map_intCast]

def iotaA : Loc K m →ₐ[ℤ] RatFunc K := { iota K m with commutes' := iotaA_comm K m }

end

theorem final : (by
  classical
  exact ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ)), (∀ g ∈ H, g.totalDegree ≤ 2) → ∀ (K : Type) [Field K] [NumberField K], Odd (Module.finrank ℚ K) → let sol := fun (e : ℕ) (x y : RatFunc K) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ a : K, algebraMap K (RatFunc K) a ∈ A ↔ IsIntegral ℤ a) ∧ ∀ e : ℕ, Nonempty ({n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0} ≃ {p : RatFunc K × RatFunc K // p.1 ∈ A ∧ p.2 ∈ A ∧ sol e p.1 p.2})) := by
  intro m H hH K _ _ hK sol
  let A := (ALoc K m H).map (iotaA K m)
  have memA : ∀ p : RatFunc K, p ∈ A ↔ ∃ z ∈ ALoc K m H, iota K m z = p := by
    intro p; exact Subalgebra.mem_map
  refine ⟨A, (ALoc_fg K m H).map _, ?_, ?_⟩
  · intro a
    rw [memA]
    constructor
    · rintro ⟨z, -, hz⟩
      exact const_integral K m z a hz
    · intro ha
      obtain ⟨c, hc⟩ : ∃ c : 𝓞 K, (c : K) = a := ⟨⟨a, ha⟩, rfl⟩
      refine ⟨algebraMap _ _ (C c), const_mem H c, ?_⟩
      rw [iota_algebraMap, ← hc]
      simp [toRF, toKX]
  · intro e
    have hmem : ∀ n : {n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0},
        iota K m (xn K m e n.1) ∈ A ∧ iota K m (yn K m e n.1) ∈ A ∧
          sol e (iota K m (xn K m e n.1)) (iota K m (yn K m e n.1)) := by
      intro n
      obtain ⟨hx, hy⟩ := forward_mem K m H hH e n.1 n.2.1 n.2.2
      refine ⟨(memA _).mpr ⟨_, hx, rfl⟩, (memA _).mpr ⟨_, hy, rfl⟩, ?_⟩
      exact iota_sol K m e _ _ (sol_xy K m e n.1)
    let Φ : {n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0} →
        {p : RatFunc K × RatFunc K // p.1 ∈ A ∧ p.2 ∈ A ∧ sol e p.1 p.2} :=
      fun n => ⟨(iota K m (xn K m e n.1), iota K m (yn K m e n.1)), hmem n⟩
    refine ⟨Equiv.ofBijective Φ ⟨?_, ?_⟩⟩
    · intro n n' h
      have h1 : iota K m (xn K m e n.1) = iota K m (xn K m e n'.1) := congrArg (fun p => p.1.1) h
      have h2 : iota K m (yn K m e n.1) = iota K m (yn K m e n'.1) := congrArg (fun p => p.1.2) h
      exact Subtype.ext (forward_inj K m e n.1 n'.1 n.2.1 n'.2.1 (iota_injective K m h1)
        (iota_injective K m h2))
    · rintro ⟨⟨p1, p2⟩, hp1, hp2, hs⟩
      obtain ⟨x, hx, rfl⟩ := (memA _).mp hp1
      obtain ⟨y, hy, rfl⟩ := (memA _).mp hp2
      have hs' : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) +
          2 * 3 ^ (12 * (e + 1)) * (31 + 219 * x) ^ 3 := by
        apply iota_injective K m
        simp only [map_add, map_mul, map_pow, map_ofNat]
        exact hs
      obtain ⟨n, hn0, hn, rfl, rfl⟩ := backward K m hK H hH e x y hx hy hs'
      exact ⟨⟨n, hn0, hn⟩, rfl⟩

end COF
