import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band26A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section NumberFee. -/
section
namespace FiveCycle.NumberFee

set_option maxHeartbeats 600000 in
theorem bound {ℓ x W D D₀ Z J n N : ℕ} {P Γ ε δ : ℝ}
    (hℓ : 0 < ℓ) (hx : 1 ≤ x) (hW : 1 < W) (hWZ : W ≤ Z)
    (hδ : 0 < δ) (hε : 0 < ε) (hP : 0 < P) (_hΓ : 1 ≤ Γ) (hD₀ : 0 < D₀)
    (hlog : 1 + Real.log (↑(x+1 : ℕ) : ℝ) ≤ 2*(ℓ : ℝ))
    (hfee : PrimeCharge.fee (x+1) W ≤ P*x/ℓ)
    (hband : 1 + (ℓ : ℝ)*(3528 / Real.log Z) ≤ Γ)
    (hDfee : 2*P/(D₀ : ℝ) ≤ δ/8) (hcut : P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8)
    (hpack : (J : ℝ)*(n*N : ℕ) ≤ δ/8*x/ℓ)
    (hroom : 128*(ℓ : ℝ)^2 ≤ δ*W) :
    CleanSupply.feeAll (x+1) D₀ Z W W + CutoffCarrier.feeAll (x+1) D Z ℓ W ε +
      (J : ℝ)*(n*N : ℕ) ≤ δ*x/ℓ := by
  have hℓ₀ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hx₀ : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hW₀ : (0 : ℝ) < W := Nat.cast_pos.mpr (by omega)
  have hD₀' : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀
  have hX : (↑(x+1 : ℕ) : ℝ) ≤ 2*(x : ℝ) := by
    push_cast
    linarith
  have hclean : 2 * (PrimeCharge.fee (x+1) W / (D₀ : ℝ)) ≤ δ/8*x/ℓ := by
    calc
      _ ≤ 2 * ((P*x/ℓ)/ (D₀ : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hfee hD₀'.le) (by norm_num)
      _ = (2*P/(D₀ : ℝ))*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hDfee (by positivity)
      _ = _ := by ring
  have hsquare : 4*(↑(x+1 : ℕ) : ℝ)/Z ≤ 8*(x : ℝ)/W := by
    calc
      _ ≤ 4*(↑(x+1 : ℕ) : ℝ)/W := div_le_div_of_nonneg_left
        (by positivity) hW₀ (Nat.cast_le.mpr hWZ)
      _ ≤ 4*(2*(x : ℝ))/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) hW₀.le
      _ = _ := by ring
  have hlow :
      2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ 8*(x : ℝ)*ℓ/W := by
    calc
      _ ≤ 2*(↑(x+1 : ℕ) : ℝ)*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hW₀.le) (by positivity)
      _ ≤ 2*(2*(x : ℝ))*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by positivity)
      _ = _ := by ring
  have hrest :
      4*(↑(x+1 : ℕ) : ℝ)/Z +
        2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ δ/8*x/ℓ := by
    have hwide : 128*(ℓ : ℝ)^2/W ≤ δ := (div_le_iff₀ hW₀).mpr hroom
    calc
      _ ≤ 8*(x : ℝ)/W + 8*(x : ℝ)*ℓ/W := add_le_add hsquare hlow
      _ ≤ 8*(x : ℝ)*ℓ/W + 8*(x : ℝ)*ℓ/W := by
        exact add_le_add
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hℓ₁) hW₀.le) le_rfl
      _ = (128*(ℓ : ℝ)^2/W)*((x : ℝ)/ℓ)/8 := by
        field_simp [hℓ₀.ne', hW₀.ne']
        ring
      _ ≤ δ*((x : ℝ)/ℓ)/8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwide (by positivity)) (by norm_num)
      _ = _ := by ring
  have hcutoff : CutoffCarrier.feeAll (x+1) D Z ℓ W ε ≤ δ/8*x/ℓ := by
    have hZ₁ : (1 : ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
    have hband₀ : 0 ≤ 1 + (ℓ : ℝ)*(3528 / Real.log Z) := by
      have := Real.log_pos hZ₁
      positivity
    have hPF : 0 ≤ P*x/ℓ*(2 : ℝ)^D :=
      mul_nonneg (div_nonneg (mul_nonneg hP.le hx₀) hℓ₀.le) (by positivity)
    unfold CutoffCarrier.feeAll
    calc
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * (1 + (ℓ : ℝ)*(3528 / Real.log Z))^D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity)) (by positivity)
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * Γ^D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hband₀ hband D) hε.le) hPF
      _ = (P*(2 : ℝ)^D*ε*Γ^D)*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = _ := by ring
  unfold CleanSupply.feeAll
  have htotal : 0 ≤ δ*x/ℓ := div_nonneg (mul_nonneg hδ.le hx₀) hℓ₀.le
  rw [show δ/8*x/ℓ = (δ*x/ℓ)/8 by ring] at hclean hrest hcutoff hpack
  linarith only [hclean, hrest, hcutoff, hpack, htotal]

set_option maxHeartbeats 600000 in
theorem choose {δ P Γ : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hΓ : 1 ≤ Γ) (D : ℕ) :
    ∃ (D₀ : ℕ) (ε : ℝ), 16 ≤ D₀ ∧ 0 < ε ∧
      2*P/(D₀ : ℝ) ≤ δ/8 ∧ P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8 := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max 16 (16*P/δ))
  have hD₁ : (16 : ℝ) < D₀ := (le_max_left _ _).trans_lt hD₀
  have hD₂ : 16*P/δ < (D₀ : ℝ) := (le_max_right _ _).trans_lt hD₀
  have hDpos : 0 < (D₀ : ℝ) := by linarith
  let C := P*(2 : ℝ)^D*Γ^D
  have hC : 0 < C := by
    have hΓ₀ : 0 < Γ := by linarith
    dsimp [C]
    exact mul_pos (mul_pos hP (by positivity)) (pow_pos hΓ₀ _)
  let ε := δ/(8*C)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hfee : 2*P/(D₀ : ℝ) ≤ δ/8 := by
    apply (div_le_iff₀ hDpos).mpr
    have h := (div_le_iff₀ hδ).mp hD₂.le
    linarith
  refine ⟨D₀, ε, by exact_mod_cast hD₁.le, hε, hfee, ?_⟩
  calc
    _ = C * ε := by dsimp [C]; ring
    _ = δ/8 := by
      dsimp [ε]
      field_simp [hC.ne']
    _ ≤ _ := le_rfl

end FiveCycle.NumberFee
end

/- Upstream section NumberFrame. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.CutoffMenu

namespace FiveCycle.NumberFrame

variable {s d r m J : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def cost (s d D₀ J R m : ℕ) (ε : ℝ) :=
  CleanSupply.feeAll (X s m+1) D₀ (Z s d m) (W s m) (W s m) +
    CutoffCarrier.feeAll (X s m+1) (width d) (Z s d m) (bits s m) (W s m) ε +
    (J:ℝ) * (8*s*N s R m : ℕ)

set_option maxHeartbeats 850000 in
theorem pack {R : ℕ} {δ : ℝ} (p : Parameters s d)
    (hδ : 0 < δ) (hr : 0 < R) (h : (J:ℝ)*(↑(8*s:ℕ):ℝ) ≤ δ/8*R) :
    ∀ᶠ m : ℕ in atTop, (J:ℝ)*(8*s*N s R m : ℕ) ≤ δ/8*X s m/bits s m := by
  filter_upwards [sizes p hr,eventually_ge_atTop 1] with m hh hm
  have hl := (initial p hm).2.1
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < bits s m by omega)),Nat.cast_mul]
  have hu := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (N s R m:ℝ)*bits s m)
  have he := mul_le_mul_of_nonneg_left hh.2.2 (by positivity : 0 ≤ δ/8)
  linarith only [hu,he]

set_option maxHeartbeats 850000 in
theorem choose {δ : ℝ} (p : Parameters s d) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∃ ε : ℝ, 16 ≤ D₀ ∧ 0 < ε ∧ ∀ J : ℕ, ∃ R : ℕ, 0 < R ∧
      ∀ᶠ m : ℕ in atTop, cost s d D₀ J R m ε ≤ δ*X s m/bits s m := by
  have hs : 0 < s := by have := p.wide; have := p.big; omega
  have hp : 0 < P s := by unfold P; positivity
  have hg : 1 ≤ G d := le_add_of_nonneg_right (by positivity)
  obtain ⟨D₀,ε,hd,hε,hD,he⟩ := NumberFee.choose hδ hp hg (width d)
  refine ⟨D₀,ε,hd,hε,?_⟩
  intro J
  obtain ⟨R,hR⟩ := exists_nat_gt ((J:ℝ)*(↑(8*s:ℕ):ℝ)/(δ/8))
  have hr : 0 < R := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hR)
  rw [div_lt_iff₀ (by positivity),mul_comm _ (δ/8)] at hR
  refine ⟨R,hr,?_⟩
  filter_upwards [pack p hδ hr hR.le,growth p (128/δ) 2,
    eventually_ge_atTop 1] with m hn hl hm
  obtain ⟨hw,hb,_,hx⟩ := initial p hm
  have hz : W s m ≤ Z s d m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (NumberBase.compare p hm).1
  obtain ⟨hlog,hfee,hband⟩ := price p hm
  have hu := Real.log_pos (by exact_mod_cast (show 1 < Z s d m by omega) : (1:ℝ) < Z s d m)
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm _ δ] at hl
  exact NumberFee.bound (by omega : 0 < bits s m) (by omega : 1 ≤ X s m) hw hz
    hδ hε hp hg (by omega : 0 < D₀) hlog hfee
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (3528:ℝ) ≤ 7056) hu.le)
      (Nat.cast_nonneg _))).trans hband) hD he hn hl

end FiveCycle.NumberFrame
end

/- Upstream section NumberOuter. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.CutoffMenu
open FiveCycle.BoxClosure

namespace FiveCycle.NumberOuter

variable {s d r m A J R : ℕ}

set_option maxHeartbeats 850000 in
abbrev Numbers (s d r m : ℕ) :=
  PrimeStage.Scalars (X s m+1) (T s m) (Z s d m) (BoxDyadic.B s m)
    (W s m^2) (cap s r m) (W s m)

set_option maxHeartbeats 850000 in
structure Family (s d r R A v j m : ℕ) (u : Menu J) where
  data : Numbers s d r m
  width_eq : data.D = width d
  N_eq : data.N = N s R m
  j_eq : data.j = bits s m
  Y_eq : data.Y = W s m
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test data u A (W s m) v j i)

set_option maxHeartbeats 850000 in
theorem spread (p : Parameters s d) :
    ∀ᶠ m : ℕ in atTop, (2^(32*s))^(2^(32*s))*(X s m+1)^2 ≤ W s m^(32*s) := by
  filter_upwards [eventually_ge_atTop ((2^(32*s))^(2^(32*s))*4),
    eventually_ge_atTop 1] with m hh hm
  obtain ⟨hw,_,hl,hx⟩ := initial p hm
  have he : m ≤ X s m := (Nat.lt_two_pow_self (n := m)).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hx)
  have hr : W s m^(32*s) = (X s m)^4 := by
    rw [(powers s m).2.1,← pow_mul]
    congr 1; ring
  rw [hr]
  have hu : X s m+1 ≤ 2*X s m := by omega
  calc
    _ ≤ (2^(32*s))^(2^(32*s))*(2*X s m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = ((2^(32*s))^(2^(32*s))*4)*(X s m)^2 := by rw [mul_pow,← mul_assoc]; rfl
    _ ≤ (X s m)^2*(X s m)^2 := Nat.mul_le_mul_right _
      (hh.trans (he.trans (Nat.le_self_pow (by decide) _)))
    _ = _ := by rw [← pow_add]

set_option maxHeartbeats 850000 in
def Task (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R : ℕ, 0 < R → ∃ t : ℕ, ∀ J : ℕ, ∀ u : Menu J,
    (∀ i, t ≤ u.n i) → ∃ j : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ v : ℕ, m ≤ v ∧ Nonempty (Family s d r R A v j m u)

set_option maxHeartbeats 850000 in
theorem sizes (p : Good s d r) (ht : Task s d r) (δ : ℝ) (hδ : 0 < δ) :
    Sizes d (r+4) s δ := by
  obtain ⟨A,hA,hR⟩ := ht
  obtain ⟨D₀,ε,hD,hε,h⟩ := NumberFrame.choose p.toParameters hδ
  refine ⟨A,width d,D₀,ε,hA,hD,hε,?_⟩
  intro J _
  obtain ⟨R,hr,hc⟩ := h J
  obtain ⟨t,hu⟩ := hR R hr
  refine ⟨t,?_⟩
  intro u ht'
  obtain ⟨j,hj⟩ := hu J u ht'
  refine ⟨j,?_⟩
  filter_upwards [hj,hc,spread p.toParameters,eventually_ge_atTop (u.L^2),
    eventually_ge_atTop 1] with m hf hm hw hl hm'
  obtain ⟨v,hv,⟨b⟩⟩ := hf
  obtain ⟨hW,_,he,_⟩ := initial p.toParameters hm'
  obtain ⟨hz,hx,_⟩ := NumberBase.compare p.toParameters hm'
  have hg := gap p hm'
  have hL : u.L^2 ≤ Z s d m := (hl.trans (Nat.lt_two_pow_self (n := m)).le).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz))
  have hs : 0 < s := by have := p.big; have := p.wide; omega
  have hZ : 0 < Z s d m := lt_of_lt_of_le (by positivity) hz
  refine ⟨v,hv,⟨⟨W s m^2,cap s r m,W s m,8*s,step s m,32*s,W s m,b.data,
    b.width_eq,by exact_mod_cast hW,?_,hL,by positivity,hw,hg.2.2.1,hg.2.2.2.2.2,?_,b.tests⟩⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hx.trans (Nat.le_succ _)
  rw [b.width_eq,b.j_eq,b.Y_eq,b.N_eq]
  exact hm

end FiveCycle.NumberOuter
end

/- Upstream section NumberOverlap. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor

namespace FiveCycle.NumberOverlap

variable {s d r m R : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def factor (d R : ℕ) : ℝ := 64*(1+8*R*(2:ℝ)^width d)
set_option maxHeartbeats 850000 in
noncomputable def payment (s d R m : ℕ) : ℝ := factor d R * (2*(bits s m:ℝ))^2

set_option maxHeartbeats 850000 in
theorem product (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      16*(↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m) ≤ N s R m := by
  filter_upwards [sizes p.toParameters hr,growth p.toParameters (32*R) 1,
    eventually_ge_atTop 1] with m hh hw hm
  have he := (gap p hm).2.2.2.1
  have hx : (↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m)*W s m =
      X s m := by exact_mod_cast he
  rw [pow_one] at hw
  have hu := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (N s R m))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr
    (show 0 < W s m by have := (initial p.toParameters hm).1; omega) : (0:ℝ) < W s m)
  linarith only [hx,hh.2.1,hu]

set_option maxHeartbeats 850000 in
private theorem join {w b H t U z h R n c : ℝ}
    (ht : 1 ≤ t) (hw : 0 ≤ w*b*H) (hp : 16*t*(w*b*H) ≤ n)
    (hu : U ≤ 2*z) (hU : 0 ≤ U) (hz : z ≤ 2*R*(h/2)*n)
    (hh : 1 ≤ h) (hl : 1 + Real.log c ≤ h) (hc : w/c ≤ 1) (hn : 0 ≤ n) (D : ℕ) :
    w*b*H + (2:ℝ)^D * U * (1 + Real.log c + w/c) ≤
      (64*(1+8*R*(2:ℝ)^D)*h^2/64)*n := by
  have hb : w*b*H ≤ h^2*n := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n := 2)) hn
    nlinarith only [hp, hw, mul_le_mul_of_nonneg_right ht hw, this]
  have hx : U*(1+Real.log c+w/c) ≤ 8*R*h^2*n := by
    have he : 0 ≤ R*h*n := by linarith only [hu,hU,hz]
    have hi : U ≤ 4*R*h*n := by linarith only [hu,hz,he]
    have h1 := mul_le_mul_of_nonneg_left (show 1+Real.log c+w/c ≤ 2*h by linarith) hU
    linarith only [h1,mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ 2*h)]
  linarith only [hb,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^D)]

set_option maxHeartbeats 850000 in
theorem overlap (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      (W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m +
        (2:ℝ)^width d * (↑(X s m+1:ℕ):ℝ) *
          (1+Real.log (T s m)+(W s m:ℝ)/T s m) ≤
      (payment s d R m/64)*N s R m := by
  filter_upwards [product p hr,sizes p.toParameters hr,eventually_ge_atTop 1] with m hp hh hm
  obtain ⟨hw,hb,_,hx⟩ := initial p.toParameters hm
  have ht : W s m ≤ T s m := by
    rw [(powers s m).2.2]; exact Nat.le_self_pow (by decide) _
  have hs : 1 ≤ s := by have := p.wide; have := p.big; omega
  have hc : T s m ≤ X s m := by
    rw [(powers s m).2.1,(powers s m).2.2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have he : (0:ℝ) < T s m := by exact_mod_cast (show 0 < T s m by omega)
  refine join (z := X s m) (R := R) (h := 2*bits s m) (t := ↑(W s m^r:ℕ))
    (by exact_mod_cast Nat.one_le_pow r (W s m) (by omega))
    (by positivity) hp (by exact_mod_cast (show X s m+1 ≤ 2*X s m by omega))
    (by positivity) ?_ ?_ ?_ ?_ (by positivity) (width d)
  · linarith only [hh.2.1]
  · exact_mod_cast (show 1 ≤ 2*bits s m by omega)
  · apply le_trans _ (price p.toParameters hm).1
    exact add_le_add le_rfl (Real.log_le_log he (by exact_mod_cast (hc.trans (Nat.le_succ _))))
  · exact (div_le_one he).2 (by exact_mod_cast ht)

end FiveCycle.NumberOverlap
end

/- Upstream section NumberRisk. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.NumberRisk

variable {D k t : ℕ}

set_option maxHeartbeats 850000 in
def divisor (D k : ℕ) := 100*D*k
set_option maxHeartbeats 850000 in
def degree (D k t : ℕ) := t/divisor D k
set_option maxHeartbeats 850000 in
def amp (D : ℕ) := 10000*D^2

set_option maxHeartbeats 850000 in
theorem bounds (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t) :
    (↑(degree D k t):ℝ)+1 ≤ (t:ℝ)/8 ∧
    (t:ℝ) ≤ ((degree D k t:ℝ)+1)*(100*D*k:ℝ) := by
  have hp : 100 ≤ divisor D k :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hk)
  have hlo : degree D k t * 100 ≤ t := (Nat.mul_le_mul_left _ hp).trans
    (Nat.div_mul_le_self t _)
  have hhi : t ≤ (degree D k t+1)*divisor D k := by
    have := Nat.mod_lt t (by omega : 0 < divisor D k)
    have := Nat.div_add_mod t (divisor D k)
    unfold degree
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  exact ⟨by exact_mod_cast (show (degree D k t+1)*8 ≤ t by omega),
    by unfold divisor at hhi; exact_mod_cast hhi⟩

set_option maxHeartbeats 850000 in
private theorem algebra {a h T H D b : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hs : 10*(D+1)*a ≤ D*T) (hh : 10*H*h^4 ≤ a) (hb : 100*D*T ≤ b*a) :
    10*((D+1)*T + T^2*(D/a + D*(h^2/a)^2*H)) ≤ T/8*b := by
  have h1 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T*a)
  have h2 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D*T^2)
  have h3 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ T*a)
  field_simp
  linarith only [h1,h2,h3,mul_nonneg (mul_nonneg hd ha.le) (sq_nonneg T)]

set_option maxHeartbeats 850000 in
theorem risk {h H : ℝ} (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t)
    (hs : 10*(D+1)*(amp D*k) ≤ t) (hh : 10*H*h^4 ≤ (↑(amp D*k:ℕ):ℝ)) :
    10*PoolRates.charge (amp D*k:ℕ) h t H D ≤
      ((t:ℝ)/8)*((degree D k t:ℝ)+1) := by
  refine algebra (by unfold amp; positivity) (by positivity) (by positivity) ?_ hh ?_
  · exact_mod_cast hs.trans (Nat.le_mul_of_pos_left _ hd)
  have he := mul_le_mul_of_nonneg_left (bounds hd hk ht).2
    (by positivity : 0 ≤ 100*(D:ℝ))
  unfold amp
  push_cast
  linarith only [he]

set_option maxHeartbeats 850000 in
theorem pair {C : ℝ} {M : ℕ} (hm : 200*(2*C+2*D+1)*(amp D:ℝ)^2 ≤ M) (k : ℕ) :
    100*((2*C+2*D+1)*(↑(amp D*k:ℕ):ℝ)^2) ≤ Real.log (↑(2^(M*k^2):ℕ):ℝ) := by
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have hl := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
    (by positivity : 0 ≤ (M:ℝ)*k^2)
  linarith only [hl,mul_le_mul_of_nonneg_right hm (sq_nonneg (k:ℝ))]

end FiveCycle.NumberRisk
end

/- Upstream section NumberSample. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor

namespace FiveCycle.NumberSample

open FiveCycle.NumberOverlap FiveCycle.NumberRisk

variable {s d r m F R : ℕ}

set_option maxHeartbeats 850000 in
def size (s F m : ℕ) := F*(bits s m+1)^7*W s m^800

set_option maxHeartbeats 850000 in
theorem growth (p : Parameters s d) (hf : 0 < F) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      W s m^800 ≤ size s F m ∧ size s F m ≤ W s m^801 ∧
      10*(width d+1)*amp (width d) ≤ W s m ∧
      10*payment s d R m*(2*bits s m:ℝ)^4 ≤ W s m ∧
      (2*bits s m:ℝ)^2 ≤ W s m := by
  filter_upwards [NumberFloor.growth p (F*128) 7,
    NumberFloor.growth p (↑(10*(width d+1)*amp (width d):ℕ):ℝ) 0,
    NumberFloor.growth p (640*factor d R) 6,
    NumberFloor.growth p 4 2,eventually_ge_atTop 1] with m ha hb hc he hm
  have hh := (initial p hm).2.1
  have ht : F*(bits s m+1)^7 ≤ W s m := by
    refine (Nat.mul_le_mul_left F (Nat.pow_le_pow_left
      (show bits s m+1 ≤ 2*bits s m by omega) 7)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact_mod_cast ha
  rw [pow_zero,mul_one] at hb
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_,by exact_mod_cast hb,?_,?_⟩
  · rw [size,pow_succ' _ 800]
    exact Nat.mul_le_mul_right _ ht
  · unfold payment
    linarith only [hc]
  · linarith only [he]

set_option maxHeartbeats 850000 in
theorem compares {w k D : ℕ} (hw : 2 ≤ w) (hd : 0 < D) (hr : 1000 ≤ r)
    (hlo : w^800 ≤ k) (hhi : k ≤ w^801) (hD : 10*(D+1)*amp D ≤ w) :
    w ≤ amp D*k ∧ amp D*k ≤ w^802 ∧ 10*(D+1)*(amp D*k) ≤ w^r ∧
    16 ≤ w^r := by
  have ha : 0 < amp D := by unfold amp; positivity
  have hh : amp D ≤ w := (Nat.le_mul_of_pos_left _ (by positivity)).trans hD
  have he : 0 < w := by omega
  refine ⟨((Nat.le_self_pow (by decide : 800 ≠ 0) w).trans hlo).trans
    (Nat.le_mul_of_pos_left _ ha),?_,?_,?_⟩
  · rw [pow_succ' w 801]
    exact Nat.mul_le_mul hh hhi
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul hD hhi).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right he (by omega))
  exact (Nat.pow_le_pow_left hw 4).trans (Nat.pow_le_pow_right he (by omega))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem small (p : Good s d r) (hr : 1000 ≤ r) (hm : 0 < m)
    {a H : ℝ} (ha : 0 < a) (hu : a ≤ (W s m:ℝ)^802)
    (he : 10*H*(2*bits s m:ℝ)^4 ≤ W s m) (hg : 0 < H) :
    2*(a*(2*H+1)) ≤ (Z s d m:ℝ)^(11/100:ℝ) ∧
    a/(2*bits s m:ℝ)^2 ≤ Z s d m := by
  obtain ⟨hw,hb,_,_⟩ := initial p.toParameters hm
  have h0 : (100:ℝ) ≤ bits s m := by exact_mod_cast hb
  have ht : (1:ℝ) < W s m := by exact_mod_cast hw
  have hd := p.big
  have hs : 10000*d ≤ 8*s := by
    have := p.margin
    nlinarith
  have hx : W s m^10000 ≤ Z s d m := by
    rw [W,← pow_mul,Z]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by omega),(powers s m).1]
    linarith only [Nat.mul_le_mul_left (step s m) hs]
  have hw' : 2*(2*H+1) ≤ (W s m:ℝ)^2 := by
    have hh := one_le_pow₀ (show (1:ℝ) ≤ 2*bits s m by linarith) (n := 4)
    have h2 : (2:ℝ) ≤ W s m := by exact_mod_cast hw
    nlinarith only [mul_le_mul_of_nonneg_left hh hg.le,he,h2,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (W s m))]
  have hx' : (W s m:ℝ)^10000 ≤ Z s d m := by exact_mod_cast hx
  constructor
  · calc
      _ = a*(2*(2*H+1)) := by ring
      _ ≤ (W s m:ℝ)^802 * (W s m:ℝ)^2 := mul_le_mul hu hw' (by positivity) (by positivity)
      _ ≤ (W s m:ℝ)^1100 := by
        rw [← pow_add]; exact pow_le_pow_right₀ ht.le (by decide)
      _ = ((W s m:ℝ)^10000)^(11/100:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx' (by norm_num)
  exact (div_le_self ha.le (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*bits s m))).trans
    (hu.trans ((pow_le_pow_right₀ ht.le (by decide : 802 ≤ 10000)).trans hx'))

end FiveCycle.NumberSample
end

/- Upstream section NumberPop. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.NumberPop

set_option maxHeartbeats 650000 in
private theorem room_power {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    (W s m^2 * B s m)^100 ≤ X s m^6 := by
  have hw := (initial p hm).1
  have hs := (widths p hm).1
  have hB : B s m^20 = X s m := by
    rw [B, ← pow_mul, (lengths p m).2.2.2.2.1, X]
  have hW : W s m^200 ≤ X s m := by
    rw [(powers s m).2.1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = W s m^200 * (B s m^20)^5 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ X s m * (X s m)^5 := by rw [hB]; exact Nat.mul_le_mul_right _ hW
    _ = _ := (pow_succ' _ 5).symm

set_option maxHeartbeats 650000 in
theorem room {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    W s m^2 * B s m ≤ X s m := by
  have hx : 0 < X s m := by unfold X; positivity
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (100 : ℕ) ≠ 0)).mp
  exact (room_power p hm).trans (Nat.pow_le_pow_right hx (by decide))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in

theorem pop {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      93 * Real.log (↑(X s m+1 : ℕ) : ℝ) ≤
        100 * Real.log ((N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8) := by
  filter_upwards [NumberFloor.sizes p hR, NumberFloor.growth p (64*R) 1,
    eventually_ge_atTop 1] with m hsize hg hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  have hW₀ : (0 : ℝ) < W s m := Nat.cast_pos.mpr (by omega)
  have hN₀ : (0 : ℝ) < N s R m := Nat.cast_pos.mpr hn
  have hB₀ : (0 : ℝ) < B s m := by unfold B; positivity
  have hx₀ : (0 : ℝ) < X s m := by unfold X; positivity
  have hx₁ : (1 : ℝ) ≤ X s m := by exact_mod_cast hw.le.trans hWX
  have hmul : 8 * (X s m : ℝ) ≤ (W s m : ℝ) * N s R m := by
    have h16 : 16*(R : ℝ)*bits s m ≤ W s m := by
      rw [pow_one] at hg
      have ht : 0 ≤ (R : ℝ)*bits s m := by positivity
      linarith only [hg, ht]
    calc
      _ ≤ 8 * (2*(R : ℝ)*bits s m*N s R m) :=
        mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = (16*(R : ℝ)*bits s m)*N s R m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h16 hN₀.le
  let base : ℝ := (W s m : ℝ)^2 * B s m
  have hb₀ : 0 < base := by dsimp [base]; positivity
  have hcompare : (X s m : ℝ)/base ≤ (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 := by
    rw [show (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 =
        (N s R m : ℝ)/(8*(W s m : ℝ)*B s m) by ring]
    apply (div_le_div_iff₀ hb₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hmul
      (show 0 ≤ (W s m : ℝ)*B s m by positivity)
    dsimp [base]
    convert h using 1 <;> ring
  have hpow : base^100 ≤ (X s m : ℝ)^6 := by
    dsimp [base]
    exact_mod_cast room_power p hm
  have hbase := Real.log_le_log (pow_pos hb₀ _) hpow
  rw [Real.log_pow, Real.log_pow] at hbase
  have hhigh := Real.log_le_log (div_pos hx₀ hb₀) hcompare
  rw [Real.log_div hx₀.ne' hb₀.ne'] at hhigh
  have hx93 : (2 : ℝ)^93 ≤ X s m := by
    exact_mod_cast (show (2 : ℕ)^93 ≤ X s m by
      unfold X
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hlower := Real.log_le_log (show (0 : ℝ) < 2^93 by positivity) hx93
  rw [Real.log_pow] at hlower
  have hxplus : (↑(X s m+1 : ℕ) : ℝ) ≤ 2*(X s m : ℝ) := by
    push_cast
    linarith
  have hupper := Real.log_le_log (show (0 : ℝ) < (↑(X s m+1 : ℕ) : ℝ) by positivity) hxplus
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hupper
  norm_num only [Nat.cast_ofNat] at hbase hlower
  linarith only [hbase, hhigh, hlower, hupper]

end FiveCycle.NumberPop
end

/- Upstream section NumberEnergy. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.NumberEnergy

set_option maxHeartbeats 650000 in
noncomputable def C (s d R : ℕ) : ℝ :=
  16 * (2 + (4*(R : ℝ)*P s)^2 * (24*(G d)^2+24) * Real.exp 16)

set_option maxHeartbeats 650000 in
theorem positive (s d R : ℕ) : 0 < C s d R := by
  unfold C
  positivity

set_option maxHeartbeats 650000 in
theorem energy {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      PrimePair.upper (X s m+1) (width d) (Z s d m) (W s m) (bits s m) (N s R m)
        (1/((W s m : ℝ)*B s m)) ((W s m : ℝ)/T s m) (W s m) ≤
          (C s d R /16)*(N s R m : ℝ)^2 := by
  filter_upwards [NumberFloor.sizes p hR,
    NumberFloor.growth p (8*(R : ℝ)*(width d : ℝ)^2) 2, NumberFloor.growth p 4 2,
    eventually_ge_atTop 1] with m hsize hg h4 hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  obtain ⟨hlog, hfee, hzband⟩ := NumberFloor.price p hm
  let x : ℝ := X s m
  let x' : ℝ := ↑(X s m+1 : ℕ)
  let w : ℝ := W s m
  let b : ℝ := B s m
  let t : ℝ := T s m
  let l : ℝ := bits s m
  let n : ℝ := N s R m
  let D : ℝ := width d
  let f : ℝ := PrimeCharge.fee (X s m+1) (W s m)
  let g : ℝ := l * (7056 / Real.log (Z s d m))
  have hl : 0 < l := Nat.cast_pos.mpr (by omega)
  have hw₀ : 0 < w := Nat.cast_pos.mpr (by omega)
  have hb₀ : 0 < b := by dsimp [b, B]; positivity
  have ht₀ : 0 < t := by dsimp [t, T]; positivity
  have hn₀ : 0 ≤ n := (Nat.cast_pos.mpr hn : (0 : ℝ) < N s R m).le
  have hx₀ : 0 ≤ x := Nat.cast_nonneg _
  have hx'₀ : 0 ≤ x' := Nat.cast_nonneg _
  have hR₀ : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hP₀ : 0 ≤ P s := by unfold P; positivity
  have hX : x' ≤ 2*x := by
    have hh : (1 : ℝ) ≤ (X s m : ℝ) := by exact_mod_cast hw.le.trans hWX
    dsimp [x', x]
    push_cast
    linarith
  have hlog' : Real.log x' ≤ 2*l := by
    change 1 + Real.log x' ≤ 2*l at hlog
    linarith
  have hg' : 8*(R : ℝ)*D^2*l^2 ≤ w := hg
  have hwt : w^2 ≤ t := by
    have hNat : W s m^2 ≤ T s m := by
      rw [(powers s m).2.2]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    dsimp [w, t]
    exact_mod_cast hNat
  have hroom : w^2*b ≤ x := by
    dsimp [w, b, x]
    exact_mod_cast NumberPop.room p hm
  have hscale : 0 < 2*(R : ℝ)*l := mul_pos (mul_pos (by norm_num) hR₀) hl
  have hsize' : x ≤ (2*(R : ℝ)*l)*n := hsize
  have ha : D^2 * Real.log x' / (1/(w*b)) ≤ n := by
    apply le_of_mul_le_mul_left _ hscale
    rw [div_div_eq_mul_div, div_one]
    calc
      _ ≤ (2*(R : ℝ)*l) * ((D^2*(2*l))*(w*b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) (mul_nonneg hw₀.le hb₀.le)) hscale.le
      _ = (4*(R : ℝ)*D^2*l^2)*(w*b) := by ring
      _ ≤ w*(w*b) := mul_le_mul_of_nonneg_right
        (le_trans (by linarith only [show 0 ≤ (R : ℝ)*D^2*l^2 by positivity]) hg')
        (mul_nonneg hw₀.le hb₀.le)
      _ = w^2*b := by ring
      _ ≤ x := hroom
      _ ≤ _ := hsize'
  have hc : x'*(D^2 * Real.log x')*(w/t) ≤ n := by
    have hratio : ((8*(R : ℝ)*D^2*l^2)*w)/t ≤ 1 := by
      apply (div_le_iff₀ ht₀).mpr
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hg' hw₀.le).trans (by simpa only [pow_two] using hwt)
    apply le_of_mul_le_mul_left _ hscale
    calc
      _ ≤ (2*(R : ℝ)*l) * ((2*x)*(D^2*(2*l))*(w/t)) := by
        apply mul_le_mul_of_nonneg_left _ hscale.le
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hw₀.le ht₀.le)
        calc
          _ ≤ x'*(D^2*(2*l)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) hx'₀
          _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = x * (((8*(R : ℝ)*D^2*l^2)*w)/t) := by ring
      _ ≤ x := mul_le_of_le_one_right hx₀ hratio
      _ ≤ _ := hsize'
  have hf₀ : 0 ≤ f := by
    have h := Real.log_pos (by exact_mod_cast hw : (1 : ℝ) < W s m)
    dsimp [f, PrimeCharge.fee]
    exact div_nonneg (by positivity) h.le
  have hf : f ≤ 2*(R : ℝ)*P s*n := by
    calc
      _ ≤ P s*x/l := hfee
      _ ≤ P s*((2*(R : ℝ)*l)*n)/l :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hP₀) hl.le
      _ = _ := by
        field_simp [hl.ne']
  have hg₀ : 0 ≤ g := by
    have hZ : 1 < Z s d m := by
      have hh := (NumberBase.compare p hm).1
      have hW : W s m ≤ W s m^2 := Nat.le_self_pow (by decide) _
      omega
    have h := Real.log_pos (by exact_mod_cast hZ : (1 : ℝ) < Z s d m)
    dsimp [g]
    exact mul_nonneg hl.le (div_nonneg (by norm_num) h.le)
  have hgb : g ≤ G d := by
    change 1+g ≤ G d at hzband
    linarith
  have hlog₀ : 0 ≤ 1 + Real.log x' := by
    have hx'₁ : 1 ≤ x' := by
      dsimp [x']
      exact_mod_cast (show 1 ≤ X s m+1 by omega)
    linarith [Real.log_nonneg hx'₁]
  have hlogSq : (1+Real.log x')^2/w ≤ 1 := by
    change 1 + Real.log x' ≤ 2*l at hlog
    have hh := pow_le_pow_left₀ hlog₀ hlog 2
    exact (div_le_iff₀ hw₀).mpr (by
      rw [one_mul]
      change 4*l^2 ≤ w at h4
      linarith only [hh, h4])
  have hbracket : 24*g^2 + 24*(1 + Real.log x')^2/w ≤ 24*(G d)^2 + 24 := by
    have hh := pow_le_pow_left₀ hg₀ hgb 2
    rw [mul_div_assoc]
    linarith only [hh, hlogSq]
  have hfSq : (2*f)^2 ≤ (4*(R : ℝ)*P s*n)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hf₀)
    linarith only [hf]
  change n * (D^2 * Real.log x' / (1/(w*b)) + x'*(D^2 * Real.log x')*(w/t)) +
        ((2*f)^2 * (24*g^2 + 24*(1 + Real.log x')^2/w)) * Real.exp 16 ≤ _
  calc
    _ ≤ n*(n+n) + ((4*(R : ℝ)*P s*n)^2 * (24*(G d)^2+24)) * Real.exp 16 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc) hn₀) ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hfSq hbracket (by positivity) (sq_nonneg _)
    _ = _ := by
      change _ = (C s d R / 16) * n^2
      unfold C
      ring

end FiveCycle.NumberEnergy
end

/- Upstream section NumberScalars. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor

namespace FiveCycle.NumberScalars

open FiveCycle.NumberOverlap FiveCycle.NumberRisk FiveCycle.NumberSample FiveCycle.NumberOuter

variable {s d r m F R M : ℕ}

set_option maxHeartbeats 850000 in
def amount (d : ℕ) := 4*amp (width d)*(width d+1)

set_option maxHeartbeats 850000 in
def Constant (s d R M : ℕ) : Prop :=
  0 < M ∧ 200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2 ≤ M

set_option maxHeartbeats 850000 in
theorem exists_constant (s d R : ℕ) : ∃ M : ℕ, Constant s d R M := by
  obtain ⟨M,h⟩ := exists_nat_gt
    (200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2)
  have := NumberEnergy.positive s d R
  exact ⟨M,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) h),h.le⟩

set_option maxHeartbeats 850000 in
structure Shape (F R M b l q : ℕ) (u : Numbers s d r m) : Prop where
  pool : u.N = N s R m
  D : u.D = width d
  a : u.a = (↑(amp (width d)*size s F m:ℕ):ℝ)
  h : u.h = 2*bits s m
  target : u.target = (↑(W s m^r:ℕ):ℝ)
  K : u.K = amount d*size s F m
  degree_eq : u.degree = degree (width d) (size s F m) (W s m^r)
  mix : u.s = b
  freq : u.m = l
  top : u.qmax = q
  V : u.V = 2^(M*(size s F m)^2)
  G : u.G = payment s d R m
  t : u.t = W s m^r
  J : u.J = s
  j : u.j = bits s m
  Y : u.Y = W s m

set_option maxHeartbeats 850000 in
theorem build (p : Good s d r) (hr : 1000 ≤ r) (hf : 0 < F) (hR : 0 < R)
    (hM : Constant s d R M) : ∀ᶠ m : ℕ in atTop,
      ∀ b l q : ℕ, ∃ u : Numbers s d r m, Shape F R M b l q u := by
  have hp := p.toParameters
  filter_upwards [NumberFloor.sizes hp hR, NumberSample.growth hp hf R,
    NumberPop.pop hp hR, product p hR, NumberEnergy.energy hp hR, overlap p hR,
    eventually_ge_atTop 1] with m hn hc hpop hprod he ho hm
  obtain ⟨hw,hb,_,_⟩ := initial hp hm
  obtain ⟨hz,hzx,hzD,hj,hJ⟩ := NumberBase.compare hp hm
  obtain ⟨hh,hx,_,_,hspace,_⟩ := gap p hm
  have hd : 0 < width d := by unfold width; omega
  obtain ⟨hlo,hhi,hD,hpay,hfe⟩ := hc
  obtain ⟨ha,hau,hs,ht⟩ := compares hw hd hr hlo hhi hD
  have hk : 0 < size s F m := lt_of_lt_of_le (by positivity) hlo
  have ha' : (0:ℝ) < (↑(amp (width d)*size s F m:ℕ):ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hg : 0 < payment s d R m := by unfold payment factor; positivity
  obtain ⟨hsm,hfl⟩ := small p hr hm ha' (by exact_mod_cast hau) hpay hg
  have ht' : 0 < T s m := by unfold T; positivity
  have hM' := hM.1
  intro b l q
  refine ⟨{
    N := N s R m
    D := width d
    a := (↑(amp (width d)*size s F m:ℕ):ℝ)
    h := 2*bits s m
    target := (↑(W s m^r:ℕ):ℝ)
    K := amount d*size s F m
    degree := degree (width d) (size s F m) (W s m^r)
    s := b
    m := l
    qmax := q
    C := NumberEnergy.C s d R
    V := 2^(M*(size s F m)^2)
    G := payment s d R m
    t := W s m^r
    J := s
    j := bits s m
    L := T s m
    Q := W s m
    Y := W s m
    hN := hn.1
    hA := by unfold B; positivity
    hB := one_lt_pow₀ hw (by decide)
    hH := hh
    hW := by omega
    ha := ha'
    hh := (price hp hm).1
    hG := hg
    hT := by positivity
    hX := hx.trans (Nat.le_succ _)
    hzX := (Nat.le_mul_of_pos_left _ (by omega)).trans (hzx.trans (Nat.le_succ _))
    hD := lt_trans (by omega) hzD
    hJ := hJ
    hj := hj
    hL := ht'
    hLT := le_rfl
    hQ := by omega
    hZ := hz
    hY := by exact_mod_cast hw
    space := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hspace.trans (Nat.le_succ _))
    pop := hpop
    small := hsm
    floor := hfl
    product := hprod
    hC := NumberEnergy.positive _ _ _
    ht := by positivity
    fixed := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (Nat.cast_nonneg _))
      (by positivity)).trans hprod
    energy := he
    overlap := ho
    large_fee := hfe.trans (Nat.cast_le.mpr ha)
    degree_bound := (bounds hd hk ht).1
    pos := one_lt_pow₀ (by decide) (by positivity)
    pair := pair hM.2 _
    count := by
      unfold amount
      push_cast
      linarith
    risk := risk hd hk ht hs (hpay.trans (Nat.cast_le.mpr ha))
  },by constructor <;> rfl⟩

end FiveCycle.NumberScalars
end

/- Upstream section NumberTests. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor

namespace FiveCycle.NumberTests

open FiveCycle.NumberScalars FiveCycle.NumberOuter FiveCycle.CutoffMenu

variable {s d r : ℕ}

set_option maxHeartbeats 850000 in
def Compatible (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R M : ℕ, 0 < R → 0 < M →
    ∃ F t : ℕ, 0 < F ∧ ∀ J : ℕ, ∀ u : Menu J, (∀ i, t ≤ u.n i) →
      ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ v b l q : ℕ, m ≤ v ∧
        ∀ x : Numbers s d r m, Shape F R M b l q x →
          ∀ i : Fin J, Nonempty (CleanPackage.Test x u A (W s m) v j i)

set_option maxHeartbeats 850000 in
def Budget : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ r : ℕ, 1000 ≤ r ∧
    ∃ᶠ s : ℕ in atTop, Good s d r ∧ Compatible s d r

set_option maxHeartbeats 850000 in
theorem task (p : Good s d r) (hr : 1000 ≤ r) (hc : Compatible s d r) :
    Task s d r := by
  obtain ⟨A,hA,h⟩ := hc
  refine ⟨A,hA,?_⟩
  intro R hR
  obtain ⟨M,hM⟩ := exists_constant s d R
  obtain ⟨F,t,hf,hu⟩ := h R M hR hM.1
  refine ⟨t,?_⟩
  intro J u ht
  obtain ⟨j,hj⟩ := hu J u ht
  refine ⟨j,?_⟩
  filter_upwards [hj,build p hr hf hR hM] with m he hb
  obtain ⟨v,b,l,q,hv,hq⟩ := he
  obtain ⟨x,hx⟩ := hb b l q
  exact ⟨v,hv,⟨⟨x,hx.D,hx.pool,hx.j,hx.Y,hq x hx⟩⟩⟩

set_option maxHeartbeats 850000 in
theorem numerical (h : Budget) : BoxClosure.Numerical := by
  apply Filter.Eventually.frequently
  filter_upwards [h] with d hd
  obtain ⟨r,hr,hs⟩ := hd
  refine ⟨r+4,?_⟩
  exact hs.mono fun s hx =>
    ⟨hx.1.toParameters,fun δ hδ => NumberOuter.sizes hx.1 (task hx.1 hr hx.2) δ hδ⟩

end FiveCycle.NumberTests
end

/- Upstream section JointBase. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointBase

set_option maxHeartbeats 850000 in
structure Base (s d r : ℕ) extends Good s d r where
  c : ℕ
  U : ℕ
  H : ℕ
  P : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  order_eq : C = amount d
  hC : 0 < C
  hc : 0 < c
  hcD : 100000000*d*width d ≤ c
  hU : 6400000*(C+1) ≤ U
  hH : H = 4*C*U
  hP : 1000 ≤ P
  hP' : 10000*c*H ≤ P
  hU' : U+804 ≤ 64*P
  hA : 0 < A
  hB : 0 < B
  high : 384*4410000*H*A ≤ 8*s
  slots : P*A = 500*c*s
  master : 36*s ≤ B*U*A
  upper : 1000*P ≤ 8*s
  large : 7000*P ≤ r

variable {s d r : ℕ}

set_option maxHeartbeats 850000 in
theorem enough (h : ∀ s d r : ℕ, Base s d r → NumberTests.Compatible s d r) :
    NumberTests.Budget := by
  filter_upwards [eventually_ge_atTop 100000] with d hd
  let C := amount d
  let c := 100000000*d*width d
  let U := 100000000*(C+1)
  let H := 4*C*U
  let P := 1000000000*4410000*c*H
  let B := 10000000000*4410000*C
  let r := 256000*P+800
  have hd' : 0 < d := by omega
  have hD : 0 < width d := by unfold width; omega
  have hC : 0 < C := by unfold C amount NumberRisk.amp; positivity
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < U := by unfold U; positivity
  have hh : 0 < H := by unfold H; positivity
  have he : 1000 ≤ P := by
    have := Nat.mul_pos hc hh
    unfold P
    linarith
  refine ⟨r,by unfold r; omega,frequently_atTop.mpr ?_⟩
  intro n
  let S := 40000*d*(2*d*(r+10)+n+1)
  let s := P*S
  let A := 500*c*S
  have hS : 2*d*(r+10)+n+1 ≤ S :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hs : S ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  have hmargin : 2*d*(r+10) ≤ s :=
    (Nat.le_add_right _ n).trans ((Nat.le_succ _).trans (hS.trans hs))
  have hp : Good s d r := by
    have hl : 2*d ≤ 2*d*(r+10) := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨⟨hd,hl.trans hmargin,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _⟩,by unfold r; omega,hmargin⟩
  refine ⟨s,(Nat.le_add_left _ _).trans ((Nat.le_succ _).trans (hS.trans hs)),hp,h s d r ⟨hp,c,U,H,P,A,B,C,rfl,hC,hc,le_rfl,?_,rfl,he,
    ?_,?_,by unfold A; positivity,by unfold B; positivity,?_,?_,?_,?_,?_⟩⟩
  · unfold U; omega
  · unfold P
    linarith only [Nat.zero_le (c*H)]
  · have hl : U ≤ c*C*U := Nat.le_mul_of_pos_left _ (by positivity)
    have hm : 1 ≤ U := hu
    unfold P H
    linarith only [hl,hm]
  · unfold A s P
    linarith only [Nat.zero_le (c*H*S)]
  · unfold A s; ring
  · unfold s P H B A
    linarith only [Nat.zero_le (c*C*U*S)]
  · unfold s
    have h' : 1000 ≤ 8*S := by
      have := Nat.le_mul_of_pos_right (2*d) (by omega : 0 < r+10)
      omega
    linarith only [Nat.mul_le_mul_left P h']
  · unfold r; omega

end FiveCycle.JointBase
end

/- Upstream section JointGrid. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointGrid

open FiveCycle.JointBase
variable {s d r m : ℕ} (o : Base s d r)

set_option maxHeartbeats 850000 in
def mulR := (64*4410000)*(20000000*o.c)*50*(24*s)
set_option maxHeartbeats 850000 in
def F := o.A*mulR o^8
set_option maxHeartbeats 850000 in
def amb := o.C*o.A
set_option maxHeartbeats 850000 in
def v (m : ℕ) := mulR o*(bits s m+1)*W s m^100
set_option maxHeartbeats 850000 in
def k (m : ℕ) := NumberSample.size s (F o) m
set_option maxHeartbeats 850000 in
def rho (m : ℕ) := (v o m)^8/(64*4410000)
set_option maxHeartbeats 850000 in
def E (m : ℕ) := k o m/(20000000*o.c)
set_option maxHeartbeats 850000 in
def order (m : ℕ) := 20000*E o m
set_option maxHeartbeats 850000 in
def freq (m : ℕ) := 1000*order o m-1
set_option maxHeartbeats 850000 in
def slope (m : ℕ) := o.H*k o m/(24*s)
set_option maxHeartbeats 850000 in
def Pbit (m : ℕ) := o.P * step s m
set_option maxHeartbeats 850000 in
def Hbit (m : ℕ) := o.H * step s m
set_option maxHeartbeats 850000 in
def Ubit (m : ℕ) := o.U * step s m
set_option maxHeartbeats 850000 in
def win (m : ℕ) := (8+2*amb o)*v o m^8
set_option maxHeartbeats 850000 in
def tower (m : ℕ) := (bits s m+1)^(24*s)
set_option maxHeartbeats 850000 in
def idx (m : ℕ) := 16*s*((o.C*k o m+1)*(4000*o.B*tower (s := s) m))

set_option maxHeartbeats 850000 in
theorem positive : 0 < mulR o ∧ 0 < F o ∧ 0 < o.H ∧ 0 < o.U := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hc := o.hc
  have ha := o.hA
  have hu : 0 < o.U := by have := o.hU; omega
  have := o.hC
  rw [o.hH]
  unfold F mulR
  exact ⟨by positivity,by positivity,by positivity,hu⟩

set_option maxHeartbeats 850000 in
theorem exacts (m : ℕ) :
    v o m^8 = 64*4410000*rho o m ∧ k o m = 20000000*o.c*E o m ∧
    24*s*slope o m = o.H*k o m := by
  have hd : mulR o ∣ k o m := by
    unfold k NumberSample.size F
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _
  have hv : 64*4410000 ∣ v o m := by
    unfold v mulR
    repeat' first | exact dvd_rfl | apply dvd_mul_of_dvd_left
  have he : 20000000*o.c ∣ mulR o := by
    unfold mulR
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hs : 24*s ∣ mulR o := dvd_mul_left _ _
  exact ⟨(Nat.mul_div_cancel' (hv.trans (dvd_pow_self _ (by decide)))).symm,
    (Nat.mul_div_cancel' (he.trans hd)).symm,
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hs.trans hd) _)⟩

set_option maxHeartbeats 850000 in
theorem lengths (m : ℕ) :
    k o m*(bits s m+1) = o.A*v o m^8 ∧
    k o m = o.A*mulR o*W s m^100*v o m^7 ∧
    o.C*k o m*(bits s m+1) = amb o*v o m^8 := by
  unfold k NumberSample.size F v amb
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 850000 in
theorem weights (hm : 0 < m) :
    0 < k o m ∧ 0 < E o m ∧ 0 < rho o m ∧
    k o m = o.c*(freq o m+1) ∧ freq o m = 2*(500*order o m-1)+1 ∧
    10000000*(E o m+1) ≤ freq o m+1 := by
  obtain ⟨hr,hf,_,_⟩ := positive o
  have hw := (initial o.toParameters hm).1
  have hv : 0 < v o m := by unfold v; positivity
  have hk : 0 < k o m := by unfold k NumberSample.size; positivity
  obtain ⟨hv',hk',_⟩ := exacts o m
  have he := Nat.pos_of_mul_pos_left (hk.trans_eq hk')
  have hp := Nat.pos_of_mul_pos_left ((pow_pos hv 8).trans_eq hv')
  refine ⟨hk,he,hp,?_,?_,?_⟩
  · rw [freq,order,Nat.sub_add_cancel (by omega)]
    linarith only [hk']
  · unfold freq order; omega
  · unfold freq order; omega

end FiveCycle.JointGrid
end

/- Upstream section JointHeight. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointHeight

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

set_option maxHeartbeats 850000 in
theorem bounds (hm : 0 < m) :
    0 < step s m ∧ bits s m + 1 ≤ 9*s*step s m ∧
    1000*Pbit o m ≤ bits s m ∧ 0 < Pbit o m ∧
    10000*o.c*Hbit o m ≤ Pbit o m ∧ 7000*Pbit o m ≤ step s m*r := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hw : 0 < step s m := by unfold step; positivity
  have hp := o.hP
  rw [(powers s m).1,Pbit,Hbit]
  exact ⟨hw,by linarith only [Nat.mul_pos hs hw],
    by linarith only [Nat.mul_le_mul_right (step s m) o.upper],by positivity,
    by linarith only [Nat.mul_le_mul_right (step s m) o.hP'],
    by linarith only [Nat.mul_le_mul_right (step s m) o.large]⟩

set_option maxHeartbeats 850000 in
theorem high (m : ℕ) : 6*(Hbit o m*k o m) ≤ rho o m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*4410000*(bits s m+1) by positivity)
  have he := Nat.mul_le_mul_right (step s m*v o m^8) o.high
  have hw := congrArg (fun q => o.H*step s m*q) (JointGrid.lengths o m).1
  have hh := congrArg (fun q => q*(bits s m+1)) (exacts o m).1
  have hb := congrArg (fun q => q*v o m^8) (powers s m).1
  unfold Hbit
  linarith only [he,hw,hh,hb,Nat.zero_le (v o m^8)]

set_option maxHeartbeats 850000 in
theorem master (hm : 0 < m) (hv : 4 ≤ v o m) :
    2*SieveDyadic.bits (v o m) ≤ Ubit o m*o.B*k o m := by
  have he : 2*SieveDyadic.bits (v o m) ≤ 3*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hl := Nat.mul_le_mul_right (step s m*v o m^8) o.master
  have ht := Nat.mul_le_mul_right (v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.U*step s m*o.B*q) (JointGrid.lengths o m).1
  unfold Ubit
  linarith only [hl,ht,hw,Nat.zero_le (s*step s m*v o m^8)]

set_option maxHeartbeats 850000 in
theorem top (hm : 0 < m) (hv : 4 ≤ v o m) :
    16*SieveDyadic.bits (v o m) ≤ Pbit o m*freq o m := by
  have he : 16*SieveDyadic.bits (v o m) ≤ 24*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  have hc := o.hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < o.c*(bits s m+1) by positivity)
  have hl := congrArg (fun q => q*(step s m*v o m^8)) o.slots
  have ht := Nat.mul_le_mul_right (o.c*v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.P*step s m*q) (JointGrid.lengths o m).1
  have hs : k o m ≤ 2*o.c*freq o m := by
    have hh : 1 ≤ freq o m := by
      have := (weights o hm).2.1
      unfold freq order; omega
    rw [(weights o hm).2.2.2.1]
    linarith only [Nat.mul_le_mul_left o.c hh]
  have hi := Nat.mul_le_mul_right (o.P*step s m*(bits s m+1)) hs
  unfold Pbit
  linarith only [hl,ht,hw,hi,Nat.zero_le (o.c*s*step s m*v o m^8)]

set_option maxHeartbeats 850000 in
theorem plan (hm : 0 < m) :
    Ubit o m*(o.C*k o m)+(bits s m+1)*(slope o m-1) ≤ Hbit o m*k o m := by
  have he := Nat.mul_le_mul_left (bits s m+1) (Nat.sub_le (slope o m) 1)
  have hh := Nat.mul_le_mul_right (slope o m) (bounds o hm).2.1
  have hs := congrArg (fun q => step s m*q) (exacts o m).2.2
  have hl := congrArg (fun q => step s m*q*k o m) o.hH
  unfold Ubit Hbit
  linarith only [he,hh,hs,hl,Nat.zero_le (step s m*o.H*k o m)]

end FiveCycle.JointHeight
end

/- Upstream section JointGrowth. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointGrowth

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

set_option maxHeartbeats 850000 in
theorem poly (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*(bits s m+1)^b ≤ W s m := by
  filter_upwards [growth o.toParameters (↑(a*2^b:ℕ):ℝ) b,eventually_ge_atTop 1]
    with m hh hm
  have ht := (initial o.toParameters hm).2.1
  refine (Nat.mul_le_mul_left a (Nat.pow_le_pow_left
    (show bits s m+1 ≤ 2*bits s m by omega) b)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem floor (hm : 0 < m) :
    m ≤ step s m ∧ step s m ≤ bits s m ∧ m ≤ W s m ∧ W s m ≤ v o m ∧
    v o m ≤ k o m ∧ 2*v o m^7+1 ≤ order o m := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  obtain ⟨hw,_,hl,_⟩ := initial o.toParameters hm
  have he : step s m ≤ bits s m := by
    rw [(powers s m).1]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr := (positive o).1
  have hv : W s m ≤ v o m := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hk : v o m ≤ k o m := by
    rw [(JointGrid.lengths o m).2.1]
    have := o.hA
    exact (Nat.le_self_pow (by decide : 7 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨hl,he,hl.trans (Nat.lt_two_pow_self (n := step s m)).le,hv,hk,?_⟩
  have hc := o.hc
  have hA := o.hA
  have hr' : 3000*o.c ≤ mulR o := by
    have hh : 1 ≤ 24*s := by omega
    unfold mulR
    linarith only [Nat.mul_le_mul_left o.c hh,hc]
  have hu : 3000*o.c ≤ o.A*mulR o*W s m^100 :=
    (hr'.trans (Nat.le_mul_of_pos_left _ hA)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hi : 1 ≤ v o m^7 := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*o.c by positivity)
  unfold order
  linarith only [(JointGrid.lengths o m).2,(exacts o m).2.1,
    Nat.mul_le_mul_right (v o m^7) hu,Nat.mul_le_mul_left o.c hi]

set_option maxHeartbeats 850000 in
theorem lower (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*k o m ≤ rho o m := by
  filter_upwards [eventually_ge_atTop (a*o.A*(64*4410000)),eventually_ge_atTop 1]
    with m hh hm
  obtain ⟨hl,he,_⟩ := floor o hm
  have hn : a*o.A*(64*4410000) ≤ bits s m+1 := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hs := congrArg (fun q => a*q) (JointGrid.lengths o m).1
  have hv := congrArg (fun q => a*o.A*q) (exacts o m).1
  linarith only [hs,hv,Nat.mul_le_mul_right (rho o m) hn]

omit o in
set_option maxHeartbeats 850000 in
theorem far (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*m^b ≤ 2^m := by
  filter_upwards [SieveDyadic.dominates (a:ℝ) b] with m hh
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem grows :
    Tendsto (v o) atTop atTop ∧ Tendsto (k o) atTop atTop ∧ Tendsto (rho o) atTop atTop := by
  have hv : Tendsto (v o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨_,_,hh,ht,_⟩ := floor o hm
    exact hh.trans ht
  have hk : Tendsto (k o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hv
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (floor o hm).2.2.2.2.1
  refine ⟨hv,hk,tendsto_atTop_mono' atTop ?_ hk⟩
  filter_upwards [lower o 1] with m hm
  simpa only [one_mul] using hm

end FiveCycle.JointGrowth
end

/- Upstream section JointRate. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointRate

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

set_option maxHeartbeats 850000 in
theorem tag {w L n v k b : ℕ} (hw : 10 ≤ w) (hv : v ≤ w^101)
    (hk : k ≤ w^801) (hb : b ≤ w) (hn : n ≤ w) (hp : L ≤ w) :
    (8+2*L)*v^8+b*k+n+v^8 ≤ w^1000 ∧ 1+v+L*v^8+2*SieveDyadic.bits v ≤ w^1000 := by
  have hw' : 0 < w := by omega
  have he : v^8 ≤ w^808 := by
    rw [show 808 = 101*8 by decide,pow_mul]
    exact Nat.pow_le_pow_left hv _
  have hx : v^7 ≤ w^808 := (Nat.pow_le_pow_left hv 7).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right hw' (by decide))
  have hl : b*k ≤ w^808 := (Nat.mul_le_mul hb hk).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hu : v ≤ w^808 := hv.trans (Nat.pow_le_pow_right hw' (by decide))
  have hh : w ≤ w^808 := Nat.le_self_pow (by decide) _
  have hy : L*v^8 ≤ w^809 := (Nat.mul_le_mul hp he).trans_eq (pow_succ' w 808).symm
  have ht : 10*w^809 ≤ w^1000 := (Nat.mul_le_mul_right _ hw).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hi : 10*w^808 ≤ w^809 := (Nat.mul_le_mul_right _ hw).trans_eq (pow_succ' w 808).symm
  unfold SieveDyadic.bits
  constructor <;> linarith

set_option maxHeartbeats 850000 in
theorem master {w k B C S s : ℕ} (hw : 1 ≤ w) (hk : k ≤ w^801)
    (hL : 4000*B*S ≤ w) (hm : 16*s*(C+1) ≤ w) :
    16*s*((C*k+1)*(4000*B*S)) ≤ w^804 ∧ 12*(4*B*k)*S ≤ w^804 := by
  have hw' : 0 < w := hw
  have hc : C*k+1 ≤ (C+1)*w^801 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.one_le_pow _ _ hw')
  constructor
  · refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hL)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_right _ hm)).trans
      (by rw [← pow_succ',← pow_succ]; exact Nat.pow_le_pow_right hw' (by decide))
  calc
    _ ≤ (4000*B*S)*k := by linarith only [Nat.zero_le (B*S*k)]
    _ ≤ w*w^801 := Nat.mul_le_mul hL hk
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide)

end FiveCycle.JointRate
end

/- Upstream section JointTail. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointTail

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointGrowth

set_option maxHeartbeats 850000 in
def rest (s d C : ℕ) := 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000

set_option maxHeartbeats 850000 in
structure Basic (o : Base s d r) (m : ℕ) : Prop where
  hm : 1 ≤ m
  hw : 10 ≤ W s m
  hv : 4 ≤ v o m
  hrest : rest s d o.C ≤ step s m
  hn : bits s m + 1 ≤ W s m
  hp : Pbit o m ≤ W s m
  hk : W s m^800 ≤ k o m
  hbig : k o m ≤ W s m^801
  hv' : v o m ≤ W s m^101
  tag : win o m+Hbit o m*k o m+(bits s m+1)+v o m^8 ≤ W s m^1000
  idx : 1+v o m+amb o*v o m^8+2*SieveDyadic.bits (v o m) ≤ W s m^1000
  rate : 4000*o.B*tower (s := s) m ≤ W s m
  diagonal : JointGrid.idx o m ≤ W s m^804
  small : 12*(4*o.B*k o m)*tower (s := s) m ≤ W s m^804

set_option maxHeartbeats 850000 in
theorem basic : ∀ᶠ m : ℕ in atTop, Basic o m := by
  filter_upwards [eventually_ge_atTop 10,eventually_ge_atTop (rest s d o.C),
    eventually_ge_atTop (amb o),eventually_ge_atTop (16*s*(o.C+1)),
    poly o 1 1,poly o o.P 1,poly o (mulR o) 1,poly o (4000*o.B) (24*s),
    NumberSample.growth o.toParameters (positive o).2.1 1] with
    m hm hr hl hj hn hp hv ht hk
  obtain ⟨hstep,he,hw,hwv,hvk,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  rw [pow_one,one_mul] at hn
  rw [pow_one] at hp hv
  have hp' : Pbit o m ≤ W s m :=
    (Nat.mul_le_mul_left o.P (he.trans (Nat.le_succ _))).trans hp
  have hv' : v o m ≤ W s m^101 := by
    rw [v,pow_succ' _ 100]
    exact Nat.mul_le_mul_right _ hv
  have hh : Hbit o m ≤ W s m := by
    have := (JointHeight.bounds o (show 0 < m by omega)).2.2.2.2.1
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hc)).trans
      (this.trans hp')
  have he' := JointRate.tag (hm.trans hw) hv' hk.2.1 hh hn (hl.trans hw)
  have hc := JointRate.master (show 1 ≤ W s m by omega) hk.2.1 ht (hj.trans hw)
  exact ⟨by omega,hm.trans hw,by omega,hr.trans hstep,hn,hp',hk.1,hk.2.1,hv',
    he'.1,he'.2,ht,hc.1,hc.2⟩

set_option maxHeartbeats 850000 in
structure Further (o : Base s d r) (m : ℕ) : Prop where
  hv : v o m^30 ≤ 2^v o m
  hK : amb o ≤ v o m
  hw : win o m+1 ≤ 2^v o m
  hr : win o m+1 ≤ 2^rho o m
  hB : 4*(4*4410000)+2 ≤ rho o m
  hsum : 100*k o m ≤ 2^k o m
  hρ : 2*(o.C+1)*k o m ≤ rho o m
  hsize : 2*v o m+2 ≤ k o m

set_option maxHeartbeats 850000 in
theorem further : ∀ᶠ m : ℕ in atTop, Further o m := by
  obtain ⟨hv,hk,hr⟩ := grows o
  filter_upwards [hv.eventually (far 1 30),hv.eventually (eventually_ge_atTop (amb o)),
    hv.eventually (far (8+2*amb o+1) 8),
    hr.eventually (far ((8+2*amb o)*(64*4410000)+1) 1),
    hr.eventually (eventually_ge_atTop (4*(4*4410000)+2)),hk.eventually (far 100 1),
    lower o (2*(o.C+1)),basic o] with m hv' hA h1 h2 h3 h4 h5 h
  rw [one_mul] at hv'
  rw [pow_one] at h2 h4
  have he := h.hv
  have ht := (JointGrowth.floor o h.hm).2.2.2.2.2
  have hu := (weights o h.hm).2.2.2.1
  have ho : freq o m+1 ≤ k o m := by
    exact (Nat.le_mul_of_pos_left _ o.hc).trans_eq hu.symm
  refine ⟨hv',hA,?_,?_,h3,h4,h5,?_⟩
  · rw [win]
    linarith only [h1,Nat.one_le_pow 8 (v o m) (by omega)]
  · rw [win,(exacts o m).1]
    linarith only [h2,h3]
  · have := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
    unfold freq at ho
    omega

end FiveCycle.JointTail
end
