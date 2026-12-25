import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalMat

/-!
Manuscript (readnorm24).  Write an orbit point as `centre + S n` (output of `local24`).
The cubic invariant gives the quadratic congruence
`n0^2 + n1^2 + n2^2 - α n1 n2 - β n0 n2 - γ n0 n1 ≡ 1 (mod S)` (`quad_local`).
If `S = F^m` with `m ≥ 2k+2`, `F` divides the centre, `n0 = F^k X`, `n1 = F^(k+1) Y` and
`n2 ≡ 1 (mod F)`, then `2 n2 ≡ 2 + α n1 + β n0 - F^(2k) X^2 (mod F^(2k+2))` (`readnorm`).
The second root of the quadratic (which is `≡ -1 mod F`) is excluded by `n2 ≡ 1 mod F`.
We work in a domain (to cancel `S^2`) and need `2` coprime to `F`.
-/

namespace SurfaceCore

variable {R : Type*} [CommRing R]

/-- The local quadratic form of the normalized coordinates. -/
def quadN (α β γ : R) (n : Fin 3 → R) : R :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - α * n 1 * n 2 - β * n 0 * n 2 - γ * n 0 * n 1

theorem quad_local [IsDomain R] (α β γ S K a b c : R) (hK : S ^ 2 ∣ K - 1)
    (ha : S ^ 2 ∣ a - (2 * α - β * γ)) (hb : S ^ 2 ∣ b - (2 * β - α * γ))
    (hc : S ^ 2 ∣ c - (2 * γ - α * β)) (σ : List (Fin 3)) (n : Fin 3 → R)
    (hn : act K a b c σ ![α, β, γ + S] = (fun j => ![α, β, γ] j + S * n j))
    (hS0 : S ≠ 0) :
    S ∣ quadN α β γ n - 1 := by
  obtain ⟨κ, hκ⟩ := hK
  obtain ⟨a1, ha1⟩ := ha
  obtain ⟨b1, hb1⟩ := hb
  obtain ⟨c1, hc1⟩ := hc
  have hKe : K = 1 + S ^ 2 * κ := by linear_combination hκ
  have hae : a = 2 * α - β * γ + S ^ 2 * a1 := by linear_combination ha1
  have hbe : b = 2 * β - α * γ + S ^ 2 * b1 := by linear_combination hb1
  have hce : c = 2 * γ - α * β + S ^ 2 * c1 := by linear_combination hc1
  have hcub := cub_act K a b c σ ![α, β, γ + S]
  rw [hn] at hcub
  simp only [cub] at hcub
  have s0 : (![α, β, γ + S] : Fin 3 → R) 0 = α := rfl
  have s1 : (![α, β, γ + S] : Fin 3 → R) 1 = β := rfl
  have s2 : (![α, β, γ + S] : Fin 3 → R) 2 = γ + S := rfl
  have t0 : (![α, β, γ] : Fin 3 → R) 0 = α := rfl
  have t1 : (![α, β, γ] : Fin 3 → R) 1 = β := rfl
  have t2 : (![α, β, γ] : Fin 3 → R) 2 = γ := rfl
  rw [s0, s1, s2, t0, t1, t2] at hcub
  subst hKe hae hbe hce
  set T3 : R := n 0 * β * γ + α * n 1 * γ + α * β * n 2 +
    S * (n 0 * n 1 * γ + n 0 * β * n 2 + α * n 1 * n 2) + S ^ 2 * (n 0 * n 1 * n 2) with hT3
  set W : R := n 0 * n 1 * n 2 + κ * (T3 - α * β) + a1 * n 0 + b1 * n 1 + c1 * (n 2 - 1)
    with hW
  have key : S ^ 2 * (quadN α β γ n - 1 - S * W) = 0 := by
    rw [hW, hT3]
    simp only [quadN]
    linear_combination hcub
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS0
  have h0 : quadN α β γ n - 1 - S * W = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hS2
    · exact h
  exact ⟨W, by linear_combination h0⟩

/-- readnorm24, sharp form: modulo `F^(2k+2)`. -/
theorem readnorm_sharp [IsDomain R] (α β γ S K a b c : R) (hK : S ^ 2 ∣ K - 1)
    (ha : S ^ 2 ∣ a - (2 * α - β * γ)) (hb : S ^ 2 ∣ b - (2 * β - α * γ))
    (hc : S ^ 2 ∣ c - (2 * γ - α * β)) (σ : List (Fin 3)) (n : Fin 3 → R)
    (hn : act K a b c σ ![α, β, γ + S] = (fun j => ![α, β, γ] j + S * n j))
    (F : R) (k m : ℕ) (hS : S = F ^ m) (hm : 2 * k + 2 ≤ m)
    (hα : F ∣ α) (hβ : F ∣ β) (hγ : F ∣ γ) (X Y : R)
    (hu : n 0 = F ^ k * X) (hv : n 1 = F ^ (k + 1) * Y) (hw1 : F ∣ n 2 - 1)
    (hF0 : F ≠ 0) (h2 : IsCoprime (2 : R) F) :
    F ^ (2 * k + 2) ∣ 2 * n 2 - (2 + α * n 1 + β * n 0) + F ^ (2 * k) * X ^ 2 := by
  have hS0 : S ≠ 0 := by rw [hS]; exact pow_ne_zero m hF0
  have hQ := quad_local α β γ S K a b c hK ha hb hc σ n hn hS0
  have hSF : F ^ (2 * k + 2) ∣ S := by rw [hS]; exact pow_dvd_pow F hm
  obtain ⟨q, hq⟩ := dvd_trans hSF hQ
  obtain ⟨a', rfl⟩ := hα
  obtain ⟨b', rfl⟩ := hβ
  obtain ⟨g', rfl⟩ := hγ
  obtain ⟨e, he⟩ := hw1
  have hw : n 2 = 1 + F * e := by linear_combination he
  simp only [quadN] at hq
  rw [hu, hv, hw] at hq
  rw [hu, hv, hw]
  -- z := 2 w - L - 2
  set z : R := 2 * (1 + F * e) - (2 + F * a' * (F ^ (k + 1) * Y) + F * b' * (F ^ k * X))
    with hz
  have h4 : IsCoprime (4 : R) F := by
    have := h2.mul_left h2
    norm_num at this
    exact this
  have cancel4 : ∀ j : ℕ, ∀ x : R, F ^ j ∣ 4 * x → F ^ j ∣ x := by
    intro j x hx
    exact (IsCoprime.pow_right h4).symm.dvd_of_dvd_mul_left hx
  have key : F ^ (2 * k + 2) ∣ 4 * (z + F ^ (2 * k) * X ^ 2) + z ^ 2 := by
    refine ⟨4 * q + (-4 * Y ^ 2 + 4 * g' * X * Y + (F * a' * Y + b' * X) ^ 2), ?_⟩
    rw [hz]
    linear_combination 4 * hq
  -- bootstrap: F^(j+1) ∣ z for j ≤ k
  have boot : ∀ j : ℕ, j ≤ k → F ^ (j + 1) ∣ z := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨2 * e - (a' * (F ^ (k + 1) * Y) + b' * (F ^ k * X)), ?_⟩
      rw [hz]; ring
    | succ j ih =>
      intro hj
      have hzj := ih (by omega)
      have hz2 : F ^ (j + 2) ∣ z ^ 2 := by
        have : (F ^ (j + 1)) ^ 2 ∣ z ^ 2 := pow_dvd_pow_of_dvd hzj 2
        rw [← pow_mul] at this
        exact dvd_trans (pow_dvd_pow F (by omega)) this
      have hk : F ^ (j + 2) ∣ 4 * (z + F ^ (2 * k) * X ^ 2) + z ^ 2 :=
        dvd_trans (pow_dvd_pow F (by omega)) key
      have h3 : F ^ (j + 2) ∣ 4 * (z + F ^ (2 * k) * X ^ 2) := by
        have := dvd_sub hk hz2
        simpa using this
      have h5 := cancel4 _ _ h3
      have h6 : F ^ (j + 2) ∣ F ^ (2 * k) * X ^ 2 :=
        dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _
      have := dvd_sub h5 h6
      simpa using this
  have hzk := boot k le_rfl
  have hz2 : F ^ (2 * k + 2) ∣ z ^ 2 := by
    have : (F ^ (k + 1)) ^ 2 ∣ z ^ 2 := pow_dvd_pow_of_dvd hzk 2
    rw [← pow_mul] at this
    exact dvd_trans (pow_dvd_pow F (by omega)) this
  have h3 : F ^ (2 * k + 2) ∣ 4 * (z + F ^ (2 * k) * X ^ 2) := by
    have := dvd_sub key hz2
    simpa using this
  have h5 := cancel4 _ _ h3
  have heq : 2 * (1 + F * e) - (2 + F * a' * (F ^ (k + 1) * Y) + F * b' * (F ^ k * X)) +
      F ^ (2 * k) * X ^ 2 = z + F ^ (2 * k) * X ^ 2 := by rw [hz]
  rw [heq]
  exact h5

/-- readnorm24 (as registered in STATUS): `w ≡ W₁ - ½ F^(2k) X^2 (mod F^(2k+1))`,
multiplied by `2`. -/
theorem readnorm [IsDomain R] (α β γ S K a b c : R) (hK : S ^ 2 ∣ K - 1)
    (ha : S ^ 2 ∣ a - (2 * α - β * γ)) (hb : S ^ 2 ∣ b - (2 * β - α * γ))
    (hc : S ^ 2 ∣ c - (2 * γ - α * β)) (σ : List (Fin 3)) (n : Fin 3 → R)
    (hn : act K a b c σ ![α, β, γ + S] = (fun j => ![α, β, γ] j + S * n j))
    (F : R) (k m : ℕ) (hS : S = F ^ m) (hm : 2 * k + 2 ≤ m)
    (hα : F ∣ α) (hβ : F ∣ β) (hγ : F ∣ γ) (X Y : R)
    (hu : n 0 = F ^ k * X) (hv : n 1 = F ^ (k + 1) * Y) (hw1 : F ∣ n 2 - 1)
    (hF0 : F ≠ 0) (h2 : IsCoprime (2 : R) F) :
    F ^ (2 * k + 1) ∣ 2 * n 2 - (2 + α * n 1 + β * n 0) + F ^ (2 * k) * X ^ 2 :=
  dvd_trans (pow_dvd_pow F (by omega))
    (readnorm_sharp α β γ S K a b c hK ha hb hc σ n hn F k m hS hm hα hβ hγ X Y hu hv hw1 hF0 h2)

/-- Version for rings where `2` is a unit (e.g. `ℚ[T]`). -/
theorem readnorm_of_unit [IsDomain R] (α β γ S K a b c : R) (hK : S ^ 2 ∣ K - 1)
    (ha : S ^ 2 ∣ a - (2 * α - β * γ)) (hb : S ^ 2 ∣ b - (2 * β - α * γ))
    (hc : S ^ 2 ∣ c - (2 * γ - α * β)) (σ : List (Fin 3)) (n : Fin 3 → R)
    (hn : act K a b c σ ![α, β, γ + S] = (fun j => ![α, β, γ] j + S * n j))
    (F : R) (k m : ℕ) (hS : S = F ^ m) (hm : 2 * k + 2 ≤ m)
    (hα : F ∣ α) (hβ : F ∣ β) (hγ : F ∣ γ) (X Y : R)
    (hu : n 0 = F ^ k * X) (hv : n 1 = F ^ (k + 1) * Y) (hw1 : F ∣ n 2 - 1)
    (hF0 : F ≠ 0) (h2 : IsUnit (2 : R)) :
    F ^ (2 * k + 1) ∣ 2 * n 2 - (2 + α * n 1 + β * n 0) + F ^ (2 * k) * X ^ 2 :=
  readnorm α β γ S K a b c hK ha hb hc σ n hn F k m hS hm hα hβ hγ X Y hu hv hw1 hF0
    ⟨((h2.unit⁻¹ : Rˣ) : R), 0, by rw [zero_mul, add_zero]; exact h2.val_inv_mul⟩

end SurfaceCore
