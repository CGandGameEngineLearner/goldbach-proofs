import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly

-- SPDX-License-Identifier: Apache-2.0
/-!
Invert the low-denominator estimate with a harmonic loss, then compare the full
weighted count with the uniform lower bound on each chart. Fourth-power scaling
transfers the representation and the exceptional-set exponent to all integers.
-/

section
namespace SunThree
open Finset
open scoped Classical
noncomputable section
abbrev A : ℕ → Prop := fun n =>
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
def F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
def L : ℕ := 16 * 3 * 577
abbrev FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
abbrev OddPrimitiveSun24 : ℕ → Prop := fun n =>
  ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)
def rho : ℕ → ℕ → ℕ := fun d N =>
  ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
def chi4 : ℕ → ℤ := fun n =>
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def r2 : ℕ → ℕ := fun u =>
  ((Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(u : ℤ)) (u : ℤ)).filter
    (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (u : ℤ))).card
def B1 : Prop := ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n
def B2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
  (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε)

def box (P a t : ℕ) :=
  (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
    (fun ξ => ξ.1 % L = a ∧ ξ.2 % L = t)
def weight (W : ℝ × ℝ → ℝ) (P : ℕ) (ξ : ℕ × ℕ) := W ((ξ.1:ℝ)/P, (ξ.2:ℝ)/P)
def y (N v : ℕ) (ξ : ℕ × ℕ) := Real.sqrt (((N - F0 ξ.1 ξ.2) / 2 ^ v : ℕ) : ℝ)
def Dlo (P : ℕ) := ⌊(P:ℝ) ^ ((13:ℝ)/10)⌋₊
def mods (Y : ℕ) := (Icc 1 Y).filter (fun d => Nat.Coprime d L)
def EL (f : ℕ → ℝ) (d : ℕ) : ℝ := (1 / (d:ℝ)) *
  ∑ r ∈ d.divisors, ((ArithmeticFunction.moebius (d / r) : ℤ) : ℝ) * (r : ℝ) * f r
end
end SunThree
end

section
namespace SunThree
open scoped Classical
noncomputable section
def P_HyperbolaCore : Prop :=
  ∃ (W : ℝ × ℝ → ℝ) (g0 : ℝ → ℝ),
    ContDiff ℝ ⊤ W ∧ (∀ u, 0 ≤ W u) ∧ (∃ u, 0 < W u) ∧
    (∀ u, W u ≠ 0 →
      (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) ∧
    ContDiff ℝ ⊤ g0 ∧ AntitoneOn g0 (Set.Ioi (0 : ℝ)) ∧
    (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) ∧
    (∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1) ∧
    (∀ x : ℝ, 2 ≤ x → g0 x = 0) ∧
    ∀ η : ℝ, 0 < η → ∃ N1 : ℕ, 32 ≤ N1 ∧
      ∀ (P N a0 t0 v : ℕ),
        N1 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → FourthPowerFree N →
        a0 < L → t0 < L → v ≤ 2 →
        (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
        F0 a0 t0 % 3 ≠ N % 3 → F0 a0 t0 % 577 ≠ N % 577 →
        let Dlo : ℕ := Nat.floor ((P : ℝ) ^ ((13 : ℝ) / 10))
        let box : Finset (ℕ × ℕ) :=
          (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
            (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
        let Ag : ℕ → ℝ := fun d =>
          ∑ ξ ∈ box,
            if F0 ξ.1 ξ.2 % d = N % d then
              W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) *
                g0 ((d : ℝ) / Real.sqrt (((N - F0 ξ.1 ξ.2) / 2 ^ v : ℕ) : ℝ))
            else 0
        let Zg : ℕ → ℝ := fun d =>
          ((rho d N : ℝ) / ((d : ℝ) ^ 2)) *
            ∑ ξ ∈ box,
              W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) *
                g0 ((d : ℝ) / Real.sqrt (((N - F0 ξ.1 ξ.2) / 2 ^ v : ℕ) : ℝ))
        |∑ d ∈ (Finset.Icc (Dlo + 1) (4 * P ^ 2)).filter (fun d => Nat.Coprime d L),
          (chi4 d : ℝ) * (Ag d - Zg d)| ≤
          η * (P : ℝ) ^ 2 / Real.log (Real.log ((N : ℝ) + 16))
def P_W3A2 : Prop :=
  (∀ N : ℕ, 1 ≤ N → ¬ (16 ∣ N) →
    ∃ a0 t0 v : ℕ, a0 < L ∧ t0 < L ∧ v ≤ 2 ∧
      (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) ∧
      F0 a0 t0 % 3 ≠ N % 3 ∧ F0 a0 t0 % 577 ≠ N % 577) ∧
  (∀ (u : ℕ) (g0 : ℝ → ℝ),
    1 ≤ u → u % 4 = 1 → (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
    (r2 u : ℝ) = 8 * ∑ d ∈ u.divisors, (chi4 d : ℝ) * g0 ((d : ℝ) / Real.sqrt (u : ℝ))) ∧
  (∀ (N a t v : ℕ),
    F0 a t < N → 2 ^ v ∣ (N - F0 a t) → 0 < r2 ((N - F0 a t) / 2 ^ v) → A N) ∧
  (∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
    ∀ (P N : ℕ), N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → FourthPowerFree N →
      ∀ (g0 : ℝ → ℝ),
        ContDiff ℝ ⊤ g0 → AntitoneOn g0 (Set.Ioi (0 : ℝ)) →
        (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
        (∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1) →
        (∀ x : ℝ, 2 ≤ x → g0 x = 0) →
        ∀ y : ℝ, (P : ℝ) ^ 2 / 3 ≤ y → y ≤ 2 * (P : ℝ) ^ 2 →
          c0 / Real.log (Real.log ((N : ℝ) + 16)) ≤
            ∑ d ∈ (Finset.Icc 1 (4 * P ^ 2)).filter (fun d => Nat.Coprime d L),
              (chi4 d : ℝ) * ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * g0 ((d : ℝ) / y))
def P_OddPrim1116 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    (((Finset.Icc 1 X).filter (fun n => FourthPowerFree n ∧ ¬ OddPrimitiveSun24 n)).card : ℝ) ≤
      C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε)

end
end SunThree
end

section
namespace SunThree
open Finset
open scoped Classical
noncomputable section

def error (P N a t v : ℕ) (W : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) :=
  (chi4 d : ℝ) * ((∑ ξ ∈ box P a t,
      if F0 ξ.1 ξ.2 % d = N % d then weight W P ξ * g ((d:ℝ)/y N v ξ) else 0) -
    ((rho d N:ℝ)/(d:ℝ)^2) * ∑ ξ ∈ box P a t, weight W P ξ * g ((d:ℝ)/y N v ξ))

def observed (N v : ℕ) (g : ℝ → ℝ) (ξ : ℕ × ℕ) (d : ℕ) : ℝ :=
  if F0 ξ.1 ξ.2 % d = N % d then (chi4 d:ℝ) * g ((d:ℝ)/y N v ξ) else 0

def predicted (N v : ℕ) (g : ℝ → ℝ) (ξ : ℕ × ℕ) (d : ℕ) : ℝ :=
  (chi4 d:ℝ) * ((rho d N:ℝ)/(d:ℝ)^2) * g ((d:ℝ)/y N v ξ)

/-- The denominator cutoff loses no nonzero term on a compatible chart. -/
private theorem row_eq {P N v : ℕ} {ξ : ℕ × ℕ} (g : ℝ → ℝ)
    (hg : ∀ x, 2 ≤ x → g x = 0)
    (hF : F0 ξ.1 ξ.2 < N) (hdiv : 2 ^ v ∣ N - F0 ξ.1 ξ.2)
    (hm : 1 ≤ (N - F0 ξ.1 ξ.2)/2^v)
    (hcop : ((N - F0 ξ.1 ξ.2)/2^v).Coprime L)
    (hy : y N v ξ ≤ 2*(P:ℝ)^2) :
    (∑ d ∈ mods (4 * P^2), observed N v g ξ d) =
      ∑ d ∈ ((N - F0 ξ.1 ξ.2)/2^v).divisors, (chi4 d:ℝ) * g ((d:ℝ)/y N v ξ) := by
  let m := (N - F0 ξ.1 ξ.2)/2^v
  have hm0 : 0 < m := hm
  have hy0 : 0 < y N v ξ := Real.sqrt_pos.mpr (by exact_mod_cast hm0 : (0:ℝ) < m)
  have he : 2^v * m = N - F0 ξ.1 ξ.2 := Nat.mul_div_cancel' hdiv
  unfold observed
  rw [← sum_filter]
  refine sum_subset ?_ ?_
  · intro d hd
    obtain ⟨hd',hcon⟩ := mem_filter.mp hd
    have hdc := (mem_filter.mp hd').2
    have h2 : d.Coprime 2 := hdc.coprime_dvd_right (by norm_num [L])
    have hdv : d ∣ 2^v * m := he.symm ▸ (Nat.modEq_iff_dvd' hF.le).mp hcon
    exact Nat.mem_divisors.mpr ⟨(h2.pow_right v).dvd_of_dvd_mul_left hdv,hm0.ne'⟩
  · intro d hd hnot
    have hdv : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_mem_divisors hd
    have hd' : 4 * P^2 < d := by
      by_contra! hu
      apply hnot
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0,hu⟩,hcop.coprime_dvd_left hdv⟩,?_⟩
      apply (Nat.modEq_iff_dvd' hF.le).mpr
      rw [← he]
      exact dvd_mul_of_dvd_right hdv _
    have hdR : 4*(P:ℝ)^2 < d := by exact_mod_cast hd'
    rw [hg _ ((le_div_iff₀ hy0).mpr (by linarith only [hy,hdR])), mul_zero]

theorem error_sum (P N a t v : ℕ) (W : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (Y : ℕ) :
    (∑ d ∈ mods Y, error P N a t v W g d) =
      ∑ ξ ∈ box P a t, weight W P ξ * ((∑ d ∈ mods Y, observed N v g ξ d) -
        ∑ d ∈ mods Y, predicted N v g ξ d) := by
  simp_rw [← sum_sub_distrib, mul_sum]
  rw [sum_comm (s := box P a t)]
  refine sum_congr rfl fun d _ => ?_
  unfold error
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  unfold observed predicted
  split <;> ring
end
end SunThree
end

section
namespace SunThree
open Finset
open scoped Classical
noncomputable section

def remTerm (W : ℝ × ℝ → ℝ) (P N a t : ℕ) (r : ℕ) :=
  (∑ ξ ∈ box P a t, if F0 ξ.1 ξ.2 % r = N % r then weight W P ξ else 0) -
    ((rho r N:ℝ)/(r:ℝ)^2) * ∑ ξ ∈ box P a t, weight W P ξ

def LowRule : Prop :=
  ∀ W : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ W → (∀ u, 0 ≤ W u) →
    (∀ u, W u ≠ 0 → (1:ℝ)/10 < u.1 ∧ u.1 < (1:ℝ)/5 ∧ (1:ℝ)/10 < u.2 ∧ u.2 < (1:ℝ)/5) →
    ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ (P N Y a t : ℕ) (C : ℕ → ℝ),
        1 ≤ P → 1 ≤ N → N ≤ 2*P^4 → 1 ≤ Y → Y ≤ 2*P^4 → a < L → t < L →
        (∀ m, |C m| ≤ (m.divisors.card:ℝ)^k) →
        |∑ d ∈ mods Y, C d * EL (remTerm W P N a t) d| ≤ M * (Y:ℝ)^((3:ℝ)/2) * (P:ℝ)^ε

private theorem low_eq {P N a t v : ℕ} {W : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, 0 < x → x ≤ 1/2 → g x = 1)
    (hy : ∀ ξ ∈ box P a t, (P:ℝ)^2 / 3 ≤ y N v ξ)
    (hD : (Dlo P:ℝ) ≤ (P:ℝ)^2/6) (d : ℕ) (hd : d ∈ mods (Dlo P)) :
    error P N a t v W g d = (chi4 d:ℝ) * remTerm W P N a t d := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd1
  have hd'' : (d:ℝ) ≤ Dlo P := Nat.cast_le.mpr hd2
  have hz (ξ) (h : ξ ∈ box P a t) : weight W P ξ * g ((d:ℝ)/y N v ξ) = weight W P ξ := by
    have hh := hy ξ h
    have hpos : 0 < y N v ξ := by linarith only [hh,hd',hd'',hD]
    rw [hg _ (div_pos hd' hpos) ((div_le_iff₀ hpos).mpr (by linarith only [hh,hd'',hD])),mul_one]
  unfold error remTerm
  congr 2
  · exact sum_congr rfl fun ξ h => by rw [hz ξ h]
  · rw [sum_congr rfl hz]

theorem split_bound {P : ℕ} (hD : (Dlo P:ℝ) ≤ (P:ℝ)^2/6)
    (f : ℕ → ℝ) (E : ℝ)
    (hl : |∑ d ∈ mods (Dlo P), f d| ≤ E)
    (hh : |∑ d ∈ (Icc (Dlo P+1) (4 * P^2)).filter (fun d => Nat.Coprime d L), f d| ≤ E) :
    -(2*E) ≤ ∑ d ∈ mods (4 * P^2), f d := by
  let s := (Icc (Dlo P+1) (4 * P^2)).filter (fun d => Nat.Coprime d L)
  have hDP : Dlo P ≤ 4 * P^2 := by
    have h : (Dlo P:ℝ) ≤ 4 * (P:ℝ)^2 := by linarith [sq_nonneg (P:ℝ)]
    exact_mod_cast h
  have he : mods (4*P^2) = mods (Dlo P) ∪ s := by
    ext d
    simp only [mods,s,mem_filter,mem_Icc,mem_union]
    omega
  have hdis : Disjoint (mods (Dlo P)) s := by
    simp only [Finset.disjoint_left,mods,s,mem_filter,mem_Icc]
    omega
  rw [he,sum_union hdis]
  change |∑ d ∈ s, f d| ≤ E at hh
  linarith only [(abs_le.mp hl).1,(abs_le.mp hh).1]

end
end SunThree
end

section
namespace SunThree
open Finset
open scoped Classical

private theorem chart_residues {N f u v : ℕ} (hf : f < N) (hv : v ≤ 2)
    (hu : u % 4 = 1) (he : (f + 2 ^ v * u) % 16 = N % 16) :
    2 ^ v ∣ (N-f) ∧ (N-f) / 2 ^ v % 4 = 1 := by
  have h : (N-f) % 16 = (2 ^ v * u) % 16 := by omega
  clear he
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;>
    norm_num at h ⊢ <;> omega

private theorem chart_size {P x z : ℕ} (hx : x ≤ P / 5) (hz : z ≤ P / 5) :
    2 * F0 x z ≤ P ^ 4 := by
  have h1 : 5*x ≤ P := by omega
  have h2 : 5*z ≤ P := by omega
  have h3 : 5*(x + 6*z) ≤ 7*P := by omega
  have h4 := Nat.pow_le_pow_left h1 4
  have h5 := Nat.pow_le_pow_left (Nat.mul_le_mul h2 h3) 2
  unfold F0
  nlinarith only [h4, h5, Nat.zero_le (P^4)]

theorem chart {P N a t v : ℕ} (hp : 32 ≤ P) (hlo : P^4 ≤ N) (hhi : N ≤ 2*P^4)
    (hv : v ≤ 2) (hu : ∃ u : ℕ, u % 4 = 1 ∧ (F0 a t + 2 ^ v * u) % 16 = N % 16)
    (h3 : F0 a t % 3 ≠ N % 3) (h577 : F0 a t % 577 ≠ N % 577)
    (ξ : ℕ × ℕ) (hξ : ξ ∈ box P a t) :
    let m := (N-F0 ξ.1 ξ.2)/2^v
    F0 ξ.1 ξ.2 < N ∧ 2^v ∣ (N-F0 ξ.1 ξ.2) ∧ 1 ≤ m ∧ m % 4 = 1 ∧ m.Coprime L ∧
      (P:ℝ)^2/3 ≤ y N v ξ ∧ y N v ξ ≤ 2*(P:ℝ)^2 := by
  intro m
  obtain ⟨hh, ha, ht⟩ := mem_filter.mp hξ
  obtain ⟨hx, hz⟩ := mem_product.mp hh
  have hsize := chart_size (mem_Icc.mp hx).2 (mem_Icc.mp hz).2
  have hp4 : 0 < P^4 := by have : 0 < P := by omega
                           positivity
  have hf : F0 ξ.1 ξ.2 < N := by omega
  have ha' : ξ.1 ≡ a [MOD L] := by rw [← ha]; exact (Nat.mod_mod _ _).symm
  have ht' : ξ.2 ≡ t [MOD L] := by rw [← ht]; exact (Nat.mod_mod _ _).symm
  have he : F0 ξ.1 ξ.2 ≡ F0 a t [MOD L] :=
    (ha'.pow 4).add ((ht'.mul (ha'.add ((Nat.ModEq.refl 6).mul ht'))).pow 2)
  obtain ⟨u, hu, hu'⟩ := hu
  have he16 : F0 ξ.1 ξ.2 ≡ F0 a t [MOD 16] := he.of_dvd (by decide)
  obtain ⟨hd, hm4⟩ := chart_residues hf hv hu
    ((he16.add_right (2 ^ v * u)).trans (show F0 a t + 2 ^ v * u ≡ N [MOD 16] from hu'))
  change m % 4 = 1 at hm4
  have hm : 2 ^ v * m = N - F0 ξ.1 ξ.2 := Nat.mul_div_cancel' hd
  have avoid (p : ℕ) (hp' : p.Prime) (hpl : p ∣ L) (hne : F0 a t % p ≠ N % p) :
      m.Coprime p := by
    apply Nat.Coprime.symm
    apply hp'.coprime_iff_not_dvd.mpr
    intro hpm
    apply hne
    have hpd : p ∣ N - F0 ξ.1 ξ.2 := hm ▸ dvd_mul_of_dvd_right hpm _
    exact (he.of_dvd hpl).symm.trans ((Nat.modEq_iff_dvd' hf.le).mpr hpd)
  have hm2 : m.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  have hmL : m.Coprime L :=
    ((hm2.pow_right 4).mul_right (avoid 3 (by decide) (by decide) h3)).mul_right
      (avoid 577 (by decide +kernel) (by decide) h577)
  refine ⟨hf, hd, hm4.ge.trans (Nat.mod_le m 4), hm4, hmL, ?_, ?_⟩
  · have hv4 : 2^v ≤ 4 := Nat.pow_le_pow_right (by decide) hv
    have hmul := Nat.mul_le_mul_right m hv4
    have hnat : P ^ 4 ≤ 9 * m := by omega
    have hreal : (P:ℝ)^4 ≤ 9 * (m:ℝ) := by exact_mod_cast hnat
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    change ((P:ℝ)^2 / 3)^2 ≤ (m:ℝ)
    linarith only [hreal]
  · have hnat : m ≤ 2 * P ^ 4 := (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hhi)
    have hreal : (m:ℝ) ≤ 2 * (P:ℝ)^4 := by exact_mod_cast hnat
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    change (m:ℝ) ≤ (2*(P:ℝ)^2)^2
    linarith only [hreal, show 0 ≤ (P:ℝ)^4 by positivity]

end SunThree
end

section
namespace SunThree
open Finset Filter
open scoped Classical
noncomputable section

private def massPoint (d P : ℕ) (x : ℝ) (a i : ℕ) :=
  a + d * (⌈x * P / d⌉₊ + i)

private lemma massPoint_info {d P a i : ℕ} {x δ : ℝ} (hd : 0 < d)
    (hp : (0 : ℝ) < P) (hx : 0 < x) (ha : a < d)
    (hsize : 4 * (d : ℝ) ≤ δ * P)
    (hi : (i : ℝ) ≤ δ / (2 * d) * P) :
    massPoint d P x a i % d = a ∧
      dist ((massPoint d P x a i : ℝ) / P) x < δ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' : (a : ℝ) < d := by exact_mod_cast ha
  have h1 := (div_le_iff₀ hd').mp (Nat.le_ceil (x * P / d))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * P / d)
  have h3 := mul_lt_mul_of_pos_right h2 hd'
  rw [add_mul, div_mul_cancel₀ _ hd'.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2 * (d : ℝ) by positivity)
  rw [mul_right_comm (δ / (2 * d)) (P : ℝ), div_mul_cancel₀ _ (by positivity)] at h4
  unfold massPoint
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha], ?_⟩
  rw [Real.dist_eq, abs_lt]
  push_cast
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) a, mul_nonneg (Nat.cast_nonneg i) hd'.le]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith

private lemma mass_inside {P m : ℕ} (hp : (0:ℝ) < P)
    (lo : (1:ℝ)/10 < (m:ℝ)/P) (hi : (m:ℝ)/P < 1/5) :
    m ∈ Icc (P / 10) (P / 5) := by
  have a : P < m * 10 := by
    exact_mod_cast (show (P:ℝ) < (m:ℝ) * 10 by linarith [(lt_div_iff₀ hp).mp lo])
  have b : m * 5 < P := by
    exact_mod_cast (show (m:ℝ) * 5 < P by linarith [(div_lt_iff₀ hp).mp hi])
  rw [mem_Icc]
  omega

theorem mass (W : ℝ × ℝ → ℝ) (hc : Continuous W) (hn : ∀ u, 0 ≤ W u)
    (hp : ∃ u, 0 < W u)
    (hs : ∀ u, W u ≠ 0 → (1:ℝ)/10 < u.1 ∧ u.1 < (1:ℝ)/5 ∧
      (1:ℝ)/10 < u.2 ∧ u.2 < (1:ℝ)/5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∀ a t : ℕ, a < L → t < L →
      c * (P:ℝ)^2 ≤ ∑ ξ ∈ box P a t, weight W P ξ := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨hx, _, hy, _⟩ := hs u hu.ne'
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u))
    (W u / 2) (by positivity)
  have hl : 0 < L := by unfold L; norm_num
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  let s := δ / (2 * L)
  have hsp : 0 < s := by unfold s; positivity
  refine ⟨s^2 * (W u / 2), by positivity, ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * (L:ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with P hP
  have hsize : 4 * (L:ℝ) ≤ δ * P := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hP))
  have hP' : (0:ℝ) < P := pos_of_mul_pos_right (by linarith : 0 < δ * P) hδ.le
  intro a t ha ht
  let m := ⌊s * P⌋₊ + 1
  let R := range m ×ˢ range m
  let f := fun z : ℕ × ℕ =>
    (massPoint L P u.1 a z.1, massPoint L P u.2 t z.2)
  have inj : Function.Injective f := by
    intro z z' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel h₁)))
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel h₂)))
  have idx (i : ℕ) (hi : i ∈ range m) : (i:ℝ) ≤ s * P := by
    have h : i ≤ ⌊s * P⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have good (z : ℕ × ℕ) (hz : z ∈ R) :
      f z ∈ box P a t ∧ W u / 2 ≤ weight W P (f z) := by
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨h₁,d₁⟩ := massPoint_info hl hP' (by linarith : 0 < u.1) ha hsize (idx _ hi)
    obtain ⟨h₂,d₂⟩ := massPoint_info hl hP' (by linarith : 0 < u.2) ht hsize (idx _ hj)
    let w : ℝ × ℝ := (((f z).1:ℝ) / P, ((f z).2:ℝ) / P)
    have hw : dist w u < δ := by rw [Prod.dist_eq]; exact max_lt d₁ d₂
    have hv := hd hw
    rw [Real.dist_eq, abs_lt] at hv
    have hw' : W u / 2 ≤ W w := by linarith [hv.1]
    obtain ⟨l₁,r₁,l₂,r₂⟩ := hs w (by linarith)
    exact ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mass_inside hP' l₁ r₁, mass_inside hP' l₂ r₂⟩, h₁,h₂⟩, hw'⟩
  have hm : s * P ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  calc
    _ = (s * P)^2 * (W u / 2) := by ring
    _ ≤ (m:ℝ)^2 * (W u / 2) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) (by positivity)
    _ = ∑ _ ∈ R, W u / 2 := by simp [R, sq]
    _ ≤ ∑ z ∈ R, weight W P (f z) := sum_le_sum fun z hz => (good z hz).2
    _ = ∑ ξ ∈ R.image f, weight W P ξ := (sum_image inj.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro ξ hξ
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hξ
        exact (good z hz).1
      · exact fun ξ _ _ => hn _

end
end SunThree
end

section
namespace SunThree
open Filter

private theorem scaleLogSaving (M η : ℝ) (he : 0 < η) :
    ∀ᶠ x : ℝ in atTop, 18 * M * (Real.log x)^2 ≤ η * x^((1:ℝ)/40) := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (↑(2:ℕ)) (by norm_num : 0 < (1:ℝ)/40)).const_mul_left
    (18 * M)).def he, eventually_ge_atTop (0:ℝ)] with x hx hx0
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_nonneg (Real.rpow_nonneg hx0 ((1:ℝ)/40))] using hx

private theorem scaleLogRange {x y : ℝ} (hx : 4 ≤ x) (hl : 1 < Real.log x)
    (hy : x^4 ≤ y) (hy' : y ≤ 2*x^4) :
    0 < Real.log (Real.log (y+16)) ∧ Real.log (Real.log (y+16)) ≤ 6 * Real.log x := by
  have h1 : 1 ≤ x := by linarith
  have h4 : 16 ≤ x^4 := le_trans (by norm_num : (16:ℝ) ≤ 4^4)
    (pow_le_pow_left₀ (by norm_num) hx 4)
  have hlo : x ≤ y+16 := (le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)).trans (by linarith)
  have hu : y+16 ≤ x^6 := by
    have hb : 3 ≤ x^2 := by nlinarith
    rw [show (6:ℕ) = 4+2 by decide, pow_add]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ x^4)]
  have hlog := hl.trans_le (Real.log_le_log (by linarith) hlo)
  refine ⟨Real.log_pos hlog, (Real.log_le_self (by linarith : 0 ≤ Real.log (y+16))).trans ?_⟩
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < y+16) hu

theorem scale (M η : ℝ) (hM : 0 < M) (he : 0 < η) :
    ∀ᶠ P : ℕ in Filter.atTop, ∀ N : ℕ, P^4 ≤ N → N ≤ 2*P^4 →
      1 ≤ Dlo P ∧ (Dlo P:ℝ) ≤ (P:ℝ)^2/6 ∧
      0 < Real.log (Real.log ((N:ℝ)+16)) ∧
      (1 + Real.log (Dlo P)) * (M * (Dlo P:ℝ)^((3:ℝ)/2) * (P:ℝ)^((1:ℝ)/40)) ≤
        η * (P:ℝ)^2 / Real.log (Real.log ((N:ℝ)+16)) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tn.eventually_ge_atTop 4,
    tn.eventually (Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)),
    tn.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (7:ℝ)/10)).eventually_ge_atTop 6),
    tn.eventually (scaleLogSaving M η he)] with P hP hL h7 hs
  intro N hN hN'
  let x := (P:ℝ)
  let D := (Dlo P:ℝ)
  change 4 ≤ x at hP
  change 1 < Real.log x at hL
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  have hd : 1 ≤ Dlo P := by
    unfold Dlo
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith : 1 ≤ x) (by norm_num)
  have hd' : 1 ≤ D := by unfold D; exact_mod_cast hd
  have hd0 : 0 < D := by linarith
  have hfloor : D ≤ x ^ ((13:ℝ)/10) := Nat.floor_le (by positivity)
  obtain ⟨hlog,hlog'⟩ := scaleLogRange (y := (N:ℝ)) hP hL
    (by unfold x; exact_mod_cast hN) (by unfold x; exact_mod_cast hN')
  refine ⟨hd, ?_, hlog, (le_div_iff₀ hlog).mpr ?_⟩
  · apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
    refine (mul_le_mul hfloor h7 (by norm_num) (by positivity)).trans ?_
    rw [← Real.rpow_add hx, show (13:ℝ)/10+7/10 = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  · have hdlog : 1 + Real.log D ≤ 3 * Real.log x := by
      have hh := Real.log_le_log hd0 hfloor
      rw [Real.log_rpow hx] at hh
      linarith
    have hdlog0 := Real.log_nonneg hd'
    have hpow : D ^ ((3:ℝ)/2) ≤ x ^ ((39:ℝ)/20) := by
      refine (Real.rpow_le_rpow hd0.le hfloor (by norm_num : 0 ≤ (3:ℝ)/2)).trans ?_
      rw [← Real.rpow_mul hx.le, show (13:ℝ)/10 * (3/2) = 39/20 by norm_num]
    calc
      _ ≤ (3 * Real.log x) * (M * x ^ ((39:ℝ)/20) * x ^ ((1:ℝ)/40)) * (6 * Real.log x) := by
        exact mul_le_mul (mul_le_mul hdlog
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM.le) (by positivity))
          (by positivity) (by positivity)) hlog' hlog.le (by positivity)
      _ = (18 * M * (Real.log x)^2) * (x ^ ((39:ℝ)/20) * x ^ ((1:ℝ)/40)) := by ring
      _ ≤ (η * x ^ ((1:ℝ)/40)) * (x ^ ((39:ℝ)/20) * x ^ ((1:ℝ)/40)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = η * (P:ℝ)^2 := by
        rw [mul_assoc, ← Real.rpow_add hx, ← Real.rpow_add hx]
        rw [show (1:ℝ)/40 + (39/20 + 1/40) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]

theorem sizeChoice (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ P : ℕ, K ≤ P ∧ P^4 ≤ N ∧ N ≤ 2*P^4 := by
  refine ⟨(max K 8)^4, ?_⟩
  intro N hN
  let P := Nat.sqrt (Nat.sqrt N)
  have hmax : max K 8 ≤ P := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact hN
  have hp : 8 ≤ P := (le_max_right K 8).trans hmax
  refine ⟨P, (le_max_left K 8).trans hmax, ?_, ?_⟩
  · rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _)
  · have hsucc : N ≤ (P+1)^4 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul]
      apply (Nat.lt_succ_sqrt' N).le.trans
      exact Nat.pow_le_pow_left (Nat.lt_succ_sqrt' (Nat.sqrt N)) _
    have hi := Nat.pow_le_pow_left (by omega : 8*(P+1) ≤ 9*P) 4
    rw [mul_pow, mul_pow] at hi
    omega

end SunThree
end

section
namespace SunThree
open Finset
open scoped Classical

private lemma invert_point (f : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    f d = ∑ k ∈ d.divisors, (k : ℝ)⁻¹ * EL f (d / k) := by
  have mob : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (i : ℝ) * EL f i = (n : ℝ) * f n := by
    apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun i => (i : ℝ) * EL f i) (g := fun i => (i : ℝ) * f i)).mpr
    intro n hn
    rw [Nat.sum_divisorsAntidiagonal' (fun a b =>
      (ArithmeticFunction.moebius a : ℝ) * ((b : ℝ) * f b))]
    unfold EL
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    simp_rw [mul_assoc]
  apply mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0)
  rw [← mob d hd, ← Nat.sum_div_divisors d (fun i => (i : ℝ) * EL f i), mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hkd := (Nat.mem_divisors.mp hk).1
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hkd hd).ne'
  have hv : ((d / k : ℕ) : ℝ) = (d : ℝ) * (k : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hk0]
    exact_mod_cast Nat.div_mul_cancel hkd
  rw [← mul_assoc, ← hv]

theorem invert {Y : ℕ} (hY : 1 ≤ Y) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ C : ℕ → ℝ, (∀ d, |C d| ≤ 1) → |∑ d ∈ mods Y, C d * EL f d| ≤ B) :
    |∑ d ∈ mods Y, (chi4 d : ℝ) * f d| ≤ (1 + Real.log Y) * B := by
  let C (k r : ℕ) := if k*r ∈ mods Y then (chi4 (k*r) : ℝ) else 0
  have hc (k r : ℕ) : |C k r| ≤ 1 := by
    unfold C chi4
    split_ifs <;> norm_num
  have regroup : (∑ d ∈ mods Y, (chi4 d : ℝ) * f d) =
      ∑ k ∈ Icc 1 Y, (k : ℝ)⁻¹ * ∑ r ∈ mods Y, C k r * EL f r := by
    calc
      _ = ∑ d ∈ mods Y, ∑ k ∈ d.divisors,
          (k : ℝ)⁻¹ * ((chi4 d : ℝ) * EL f (d / k)) := by
        refine sum_congr rfl ?_
        intro d hd
        have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
        rw [invert_point f d hd0, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = ∑ k ∈ Icc 1 Y, ∑ d ∈ (mods Y).filter (k ∣ ·),
          (k : ℝ)⁻¹ * ((chi4 d : ℝ) * EL f (d / k)) := by
        apply sum_comm'
        intro d k
        constructor
        · rintro ⟨hd,hk⟩
          obtain ⟨hd0,hdY⟩ := mem_Icc.mp (mem_filter.mp hd).1
          have hk' := (Nat.mem_divisors.mp hk).1
          exact ⟨mem_filter.mpr ⟨hd,hk'⟩,mem_Icc.mpr
            ⟨Nat.pos_of_dvd_of_pos hk' hd0,(Nat.le_of_dvd hd0 hk').trans hdY⟩⟩
        · rintro ⟨hd,_⟩
          obtain ⟨hd,hk⟩ := mem_filter.mp hd
          exact ⟨hd,Nat.mem_divisors.mpr ⟨hk,ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1⟩⟩
      _ = _ := by
        refine sum_congr rfl ?_
        intro k hk
        have hk0 : 0 < k := (mem_Icc.mp hk).1
        rw [← mul_sum]
        apply congrArg ((k : ℝ)⁻¹ * ·)
        unfold C
        simp_rw [ite_mul,zero_mul]
        rw [← sum_filter]
        symm
        refine sum_bij' (fun r _ => k*r) (fun d _ => d/k) ?_ ?_ ?_ ?_ ?_
        · intro r hr
          exact mem_filter.mpr ⟨(mem_filter.mp hr).2,dvd_mul_right _ _⟩
        · intro d hd
          obtain ⟨hd,hkd⟩ := mem_filter.mp hd
          obtain ⟨hi,hcpr⟩ := mem_filter.mp hd
          obtain ⟨hd0,hdY⟩ := mem_Icc.mp hi
          have hdiv := Nat.div_dvd_of_dvd hkd
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
            ⟨Nat.pos_of_dvd_of_pos hdiv hd0,(Nat.le_of_dvd hd0 hdiv).trans hdY⟩,
            Nat.Coprime.of_dvd_left hdiv hcpr⟩, by rwa [Nat.mul_div_cancel' hkd]⟩
        · exact fun r _ => Nat.mul_div_cancel_left _ hk0
        · exact fun d hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
        · intro r _
          rw [Nat.mul_div_cancel_left _ hk0]
  rw [regroup]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 1 Y, (k : ℝ)⁻¹ * B := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (h (C k) (hc k)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hb
      have b := harmonic_le_one_add_log (max 1 Y)
      rw [max_eq_right hY,harmonic_eq_sum_Icc] at b
      push_cast at b
      exact b

end SunThree
end

section
namespace SunThree
open Finset
open scoped Classical

private theorem fourth_part (n : ℕ) (hn : 1 ≤ n) :
    ∃ k m : ℕ, 1 ≤ k ∧ FourthPowerFree m ∧ n = k ^ 4 * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hdiv : ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ n
    · obtain ⟨p, hp, d, hd⟩ := hdiv
      have hdpos : 0 < d := by
        by_contra! h
        have : d = 0 := by omega
        simp [this] at hd
        omega
      have hlt : d < n := by
        rw [hd]
        simpa using Nat.mul_lt_mul_of_pos_right
          (one_lt_pow₀ hp.one_lt (by decide : (4:ℕ) ≠ 0)) hdpos
      obtain ⟨k, m, hk, hm, he⟩ := ih d hlt hdpos
      refine ⟨p * k, m, Nat.mul_pos hp.pos hk, hm, ?_⟩
      rw [hd, he, mul_pow, mul_assoc]
    · exact ⟨1, n, le_rfl, ⟨hn, fun p hp hd => hdiv ⟨p, hp, hd⟩⟩, by simp⟩

private theorem fourth_scale (k : ℕ) {m : ℕ} (hm : A m) : A (k ^ 4 * m) := by
  obtain ⟨x, y, z, w, he, hzw, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hm
  refine ⟨k^2*x, k^2*y, k^2*z, k^2*w, ?_, Nat.mul_le_mul_left _ hzw, ⟨k*u, ?_⟩, ⟨k*v, ?_⟩⟩
  · rw [he]
    ring
  · rw [hu]
    ring
  · calc
      _ = k^2 * (x + 24*y) := by ring
      _ = _ := by rw [hv]; ring

theorem liftAll :
    (∃ N1 : ℕ, (∀ N : ℕ, N1 ≤ N → FourthPowerFree N → A N) ∧
        (∀ N : ℕ, N < N1 → FourthPowerFree N → A N)) →
    (∀ n : ℕ, A n) ∧ B1 ∧ B2 := by
  rintro ⟨N1, hlarge, hsmall⟩
  have hall : ∀ n : ℕ, A n := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨k, m, _, hm, he⟩ := fourth_part n hn
      rw [he]
      exact fourth_scale k ((le_or_gt N1 m).elim
        (fun h => hlarge m h hm) (fun h => hsmall m h hm))
    · have hz : n = 0 := by omega
      exact ⟨0, 0, 0, 0, by simp [hz], le_rfl, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  refine ⟨hall, ⟨0, fun n _ _ => hall n⟩, ?_⟩
  intro ε _
  refine ⟨1, zero_lt_one, ?_⟩
  intro X _
  simp [hall]
  positivity

private theorem recip_sq_sum (t : ℕ) :
    (∑ j ∈ range t, (1 : ℝ) / ((j:ℝ) + 1)^2) ≤ 2 - 2 / ((t:ℝ) + 1) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
    field_simp
    nlinarith

private theorem quotient_rpow (X k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : 1/2 ≤ s) :
    ((X / k^4 : ℕ) : ℝ) ^ s * (k:ℝ)^2 ≤ (X:ℝ)^s := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpow : (k:ℝ) ^ 2 ≤ ((k:ℝ)^4)^s := by
    calc
      _ = (k:ℝ) ^ ((2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (k:ℝ) ^ (((4:ℕ):ℝ) * s) :=
        Real.rpow_le_rpow_of_exponent_le hk' (by norm_num; linarith)
      _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hkpow (by positivity :
    0 ≤ ((X / k^4 : ℕ) : ℝ) ^ s)).trans ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact_mod_cast Nat.div_mul_le_self X (k^4)

theorem liftCount : P_OddPrim1116 →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε) := by
  intro h ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  let s := (11 : ℝ) / 16 + ε
  have hs : 1/2 ≤ s := by dsimp [s]; linarith
  let bad := fun Y : ℕ => (Icc 1 Y).filter (fun m => FourthPowerFree m ∧ ¬ OddPrimitiveSun24 m)
  have hbad (Y : ℕ) : ((bad Y).card : ℝ) ≤ C * (Y:ℝ)^s := by
    by_cases hY : 1 ≤ Y
    · exact hbound Y hY
    · have : Y = 0 := by omega
      have hempty : bad Y = ∅ := by simp [bad, this]
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  refine ⟨C * 2, by positivity, ?_⟩
  intro X _
  let block := fun j : ℕ =>
    (bad (X / (j+1)^4)).image (fun m => (j+1)^4 * m)
  have hcover : (Icc 1 X).filter (fun n => ¬ A n) ⊆ (range X).biUnion block := by
    intro n hn
    obtain ⟨hnX, hna⟩ := mem_filter.mp hn
    obtain ⟨hn, hx⟩ := mem_Icc.mp hnX
    obtain ⟨k, m, hk, hm, he⟩ := fourth_part n hn
    have hnp : ¬ OddPrimitiveSun24 m := by
      rintro ⟨x, y, z, w, hm', hzw, hsq, hsq', _⟩
      apply hna
      rw [he]
      exact fourth_scale k ⟨x, y, z, w, hm', hzw, hsq, hsq'⟩
    have hmx : k^4 * m ≤ X := he ▸ hx
    have hkX : k ≤ X := calc
      _ ≤ k ^ 4 := Nat.le_self_pow (by decide) _
      _ ≤ k ^ 4 * m := Nat.le_mul_of_pos_right _ hm.1
      _ ≤ X := hmx
    have heq : k - 1 + 1 = k := by omega
    refine mem_biUnion.mpr ⟨k - 1, mem_range.mpr (by omega), ?_⟩
    dsimp only [block]
    rw [heq]
    refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.1, ?_⟩, hm, hnp⟩, he.symm⟩
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < k ^ 4)).mpr (by rwa [mul_comm])
  have hcard : ((Icc 1 X).filter (fun n => ¬ A n)).card ≤
      ∑ j ∈ range X, (bad (X / (j+1)^4)).card := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun j _ => card_image_le
  calc
    _ ≤ ∑ j ∈ range X, ((bad (X / (j+1)^4)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ j ∈ range X, C * (X:ℝ)^s * (1 / ((j:ℝ)+1)^2) := by
      refine sum_le_sum fun j _ => (hbad _).trans ?_
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_one, mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (quotient_rpow X (j+1) (by omega) s hs) hC.le
    _ ≤ C * (X:ℝ)^s * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((recip_sq_sum X).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = C * 2 * (X:ℝ)^s := by ring

end SunThree
end

section
namespace SunThree
open Finset Filter
open scoped Classical

private theorem force_positive {c c₀ T V : ℝ} {P : ℕ}
    (hc : 0 < c) (hc₀ : 0 < c₀) (hT : 0 < T) (hp : 1 ≤ P)
    (hv : c * (P:ℝ)^2 ≤ V) :
    V * (-(c₀/T)) < -(2 * (c*c₀/4 * (P:ℝ)^2 / T)) := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have h := mul_le_mul_of_nonneg_right hv (div_pos hc₀ hT).le
  have h' : 0 < c*c₀*(P:ℝ)^2/T := by positivity
  rw [mul_neg]
  simp only [div_eq_mul_inv] at h h' ⊢
  linarith only [h,h']

theorem eventual (base : LowRule) (hh : P_W3A2 ∧ P_HyperbolaCore) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → FourthPowerFree N → A N := by
  obtain ⟨⟨hchart,hr2,hrep,c₀,hc₀,N₀,hN₀,hmain⟩,W,g,hW,hn,hp,hs,hg,ha,hsym,hflat,hzero,hupper⟩ := hh
  obtain ⟨c,hc,hw⟩ := mass W hW.continuous hn hp hs
  let η := c*c₀/4
  have he : 0 < η := by unfold η; positivity
  obtain ⟨N₁,hN₁,high⟩ := hupper η he
  obtain ⟨M,hM,low⟩ := base W hW hn hs 0 (1/40) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hw.and (scale M η hM he))
  obtain ⟨J,hJ⟩ := sizeChoice (K+N₀+N₁)
  refine ⟨J,?_⟩
  intro N hN hfree
  obtain ⟨P,hP,hlo,hhi⟩ := hJ N hN
  have hp32 : 32 ≤ P := by omega
  have hp1 : 1 ≤ P := by omega
  obtain ⟨hbox,hscale⟩ := hK P (by omega)
  obtain ⟨hY,hD,hlog,hsmall⟩ := hscale N hlo hhi
  have h16 : ¬ 16 ∣ N := hfree.2 2 Nat.prime_two
  obtain ⟨a,t,v,hat,htt,hv,hu,h3,h577⟩ := hchart N hfree.1 h16
  have hlocal := chart hp32 hlo hhi hv hu h3 h577
  have hlower := hmain P N (by omega) hlo hhi hfree g hg ha hsym hflat hzero
  let T := Real.log (Real.log ((N:ℝ)+16))
  let E := η * (P:ℝ)^2/T
  let f := error P N a t v W g
  have hl : |∑ d ∈ mods (Dlo P), f d| ≤ E := by
    have hD' : Dlo P ≤ 2 * P^4 := by
      have hp' : 1 ≤ (P:ℝ) := by exact_mod_cast hp1
      have h4 := pow_le_pow_right₀ hp' (by decide : (2:ℕ) ≤ 4)
      have hr : (Dlo P:ℝ) ≤ 2*(P:ℝ)^4 := by linarith [sq_nonneg (P:ℝ)]
      exact_mod_cast hr
    have hlow (C : ℕ → ℝ) (hb : ∀ d, |C d| ≤ 1) :=
      low P N (Dlo P) a t C hp1 hfree.1 hhi hY hD' hat htt (fun m => by simpa only [pow_zero] using hb m)
    have hy (ξ) (hξ : ξ ∈ box P a t) := (hlocal ξ hξ).2.2.2.2.2.1
    have eq : (∑ d ∈ mods (Dlo P), f d) =
        ∑ d ∈ mods (Dlo P), (chi4 d:ℝ) * remTerm W P N a t d :=
      sum_congr rfl (fun d hd => low_eq hflat hy hD d hd)
    rw [eq]
    exact (invert hY _ (M * (Dlo P:ℝ)^((3:ℝ)/2) * (P:ℝ)^((1:ℝ)/40))
      (by positivity) hlow).trans hsmall
  have htot := split_bound hD f E hl
    (high P N a t v (by omega) hlo hhi hfree hat htt hv hu h3 h577)
  by_contra hnot
  have hrow (ξ) (hξ : ξ ∈ box P a t) :
      (∑ d ∈ mods (4*P^2), observed N v g ξ d) -
        (∑ d ∈ mods (4*P^2), predicted N v g ξ d) ≤ -(c₀/T) := by
    obtain ⟨hF,hdiv,hm,hm4,hcop,hy,hy'⟩ := hlocal ξ hξ
    let m := (N-F0 ξ.1 ξ.2)/2^v
    have hz : r2 m = 0 := Nat.eq_zero_of_not_pos (fun h => hnot (hrep N ξ.1 ξ.2 v hF hdiv h))
    have hval : (r2 m:ℝ) = 8 * ∑ d ∈ mods (4*P^2), observed N v g ξ d := by
      rw [row_eq g hzero hF hdiv hm hcop hy']
      exact hr2 m g hm hm4 hsym
    have hpre : c₀/T ≤ ∑ d ∈ mods (4*P^2), predicted N v g ξ d := hlower _ hy hy'
    rw [hz,Nat.cast_zero] at hval
    linarith only [hval,hpre]
  have herr : (∑ d ∈ mods (4*P^2), f d) ≤
      (∑ ξ ∈ box P a t, weight W P ξ) * (-(c₀/T)) := by
    unfold f
    rw [error_sum, sum_mul]
    exact sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_left (hrow ξ hξ) (hn _)
  exact (not_lt_of_ge htot) (herr.trans_lt (force_positive hc hc₀ hlog hp1 (hbox a t hat htt)))

end SunThree
end

theorem Conjectures.SunTwentyFour.WaveThreeHyperbolaCoreAssembly : (by
  classical
  let A : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let OddPrimitiveSun24 : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  let r2 : ℕ → ℕ := fun u =>
    ((Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(u : ℤ)) (u : ℤ)).filter
      (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (u : ℤ))).card
  let B1 : Prop := ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n
  let B2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤ C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε)
  let P_HyperbolaCore : Prop :=
    ∃ (W : ℝ × ℝ → ℝ) (g0 : ℝ → ℝ),
      ContDiff ℝ ⊤ W ∧ (∀ u, 0 ≤ W u) ∧ (∃ u, 0 < W u) ∧
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) ∧
      ContDiff ℝ ⊤ g0 ∧ AntitoneOn g0 (Set.Ioi (0 : ℝ)) ∧
      (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1) ∧
      (∀ x : ℝ, 2 ≤ x → g0 x = 0) ∧
      ∀ η : ℝ, 0 < η → ∃ N1 : ℕ, 32 ≤ N1 ∧
        ∀ (P N a0 t0 v : ℕ),
          N1 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → FourthPowerFree N →
          a0 < L → t0 < L → v ≤ 2 →
          (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
          F0 a0 t0 % 3 ≠ N % 3 → F0 a0 t0 % 577 ≠ N % 577 →
          let Dlo : ℕ := Nat.floor ((P : ℝ) ^ ((13 : ℝ) / 10))
          let box : Finset (ℕ × ℕ) :=
            (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
              (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
          let Ag : ℕ → ℝ := fun d =>
            ∑ ξ ∈ box,
              if F0 ξ.1 ξ.2 % d = N % d then
                W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) *
                  g0 ((d : ℝ) / Real.sqrt (((N - F0 ξ.1 ξ.2) / 2 ^ v : ℕ) : ℝ))
              else 0
          let Zg : ℕ → ℝ := fun d =>
            ((rho d N : ℝ) / ((d : ℝ) ^ 2)) *
              ∑ ξ ∈ box,
                W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) *
                  g0 ((d : ℝ) / Real.sqrt (((N - F0 ξ.1 ξ.2) / 2 ^ v : ℕ) : ℝ))
          |∑ d ∈ (Finset.Icc (Dlo + 1) (4 * P ^ 2)).filter (fun d => Nat.Coprime d L),
            (chi4 d : ℝ) * (Ag d - Zg d)| ≤
            η * (P : ℝ) ^ 2 / Real.log (Real.log ((N : ℝ) + 16))
  let P_W3A2 : Prop :=
    (∀ N : ℕ, 1 ≤ N → ¬ (16 ∣ N) →
      ∃ a0 t0 v : ℕ, a0 < L ∧ t0 < L ∧ v ≤ 2 ∧
        (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) ∧
        F0 a0 t0 % 3 ≠ N % 3 ∧ F0 a0 t0 % 577 ≠ N % 577) ∧
    (∀ (u : ℕ) (g0 : ℝ → ℝ),
      1 ≤ u → u % 4 = 1 → (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
      (r2 u : ℝ) = 8 * ∑ d ∈ u.divisors, (chi4 d : ℝ) * g0 ((d : ℝ) / Real.sqrt (u : ℝ))) ∧
    (∀ (N a t v : ℕ),
      F0 a t < N → 2 ^ v ∣ (N - F0 a t) → 0 < r2 ((N - F0 a t) / 2 ^ v) → A N) ∧
    (∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
      ∀ (P N : ℕ), N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → FourthPowerFree N →
        ∀ (g0 : ℝ → ℝ),
          ContDiff ℝ ⊤ g0 → AntitoneOn g0 (Set.Ioi (0 : ℝ)) →
          (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
          (∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1) →
          (∀ x : ℝ, 2 ≤ x → g0 x = 0) →
          ∀ y : ℝ, (P : ℝ) ^ 2 / 3 ≤ y → y ≤ 2 * (P : ℝ) ^ 2 →
            c0 / Real.log (Real.log ((N : ℝ) + 16)) ≤
              ∑ d ∈ (Finset.Icc 1 (4 * P ^ 2)).filter (fun d => Nat.Coprime d L),
                (chi4 d : ℝ) * ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * g0 ((d : ℝ) / y))
  let P_OddPrim1116 : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => FourthPowerFree n ∧ ¬ OddPrimitiveSun24 n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε)
  exact
    ((P_W3A2 ∧ P_HyperbolaCore) →
      ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → FourthPowerFree N → A N) ∧
    ((∃ N1 : ℕ, (∀ N : ℕ, N1 ≤ N → FourthPowerFree N → A N) ∧
        (∀ N : ℕ, N < N1 → FourthPowerFree N → A N)) →
      (∀ n : ℕ, A n) ∧ B1 ∧ B2) ∧
    (P_OddPrim1116 →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
          C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε))) := by
  exact ⟨SunThree.eventual Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.1, SunThree.liftAll, SunThree.liftCount⟩
