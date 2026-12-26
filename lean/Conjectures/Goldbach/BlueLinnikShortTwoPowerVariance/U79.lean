import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U78
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger079 for the common LinnikFiveUnconditional environment.

/- MadroneLinear -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)

lemma wall_zero [NeZero n] : (𝔼 i, wall W i) = 0 := by
  simp only [wall,base,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,Caper.star_total]
  ring

lemma shift [NeZero n] (f : Row n) (x : ℝ) : tilt W (fun i => f i-x) = tilt W f := by
  simp only [tilt,mul_sub,expect_sub_distrib,←expect_mul,wall_zero,zero_mul,sub_zero]

lemma tilt_eq (hf : (𝔼 i, f i) = 0) :
    gain * (4 * cost W (sym f 1 1 1)) = tilt W f := by
  rw [first_cost]
  simp only [tilt,wall,sub_mul,mul_assoc,expect_sub_distrib,←mul_expect,hf,mul_zero,sub_zero]

lemma tilt_at {W : Point n} (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    gain * (4 * cost W (Redwood.slice f Pack.one)) = tilt W f :=
  (at_one hW f) ▸ tilt_eq W hf

end
end Linnik2.Madrone

end

/- MadroneRecipe -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)

variable (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (f g e : Row n)

lemma expansion :
    Redwood.recipe a₀ a₁ a₂ a₃ a₄ a₅ f g e =
      a₀ • (1 : Point n) + a₁ • Redwood.slice f Pack.one + a₂ • Redwood.slice g Pack.one +
      a₃ • Redwood.slice f Pack.two + a₄ • Redwood.slice f Pack.three +
      a₅ • Redwood.slice e Pack.two := by
  funext i j k l
  simp only [Redwood.recipe,Redwood.slice,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

lemma priced_eq (A : Point n) : priced W A = cost W A := rfl

variable {W}

theorem evaluate (hW : Regular W) (hf : (𝔼 i, f i) = 0) (hg : (𝔼 i, g i) = 0) :
    gain * cost W (Redwood.recipe a₀ a₁ a₂ a₃ a₄ a₅ f g e) =
      a₀ * base W + a₁/4 * tilt W f + a₂/4 * tilt W g +
      a₃/6 * two W f + a₄/4 * three W f + a₅/6 * two W e := by
  rw [expansion,←priced_eq]
  simp only [map_add,map_smul,smul_eq_mul,priced_eq]
  rw [plain_cost,←tilt_at hW hf,←tilt_at hW hg,base,two,two,three]
  ring

end
end Linnik2.Madrone

end

/- MadroneShapes -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)
open Redwood (recipe top4 topC item menu)
open Heron
variable (m r s x : ℝ)

lemma slice3 :
    Redwood.slice u Pack.three =
      recipe (m^3) (3*m^2) 0 (3*m) 1 0 (displaced n m u) 0 0 := by
  funext i j k l
  simp only [recipe,Redwood.slice,gather,Briar.displaced,Pack.one,Pack.two,Pack.three]
  ring

lemma sliceC :
    Redwood.slice u topC =
      recipe (m-3*m^2+3*m^3) ((1-3*m)^2) 0 (9*m-3) 3 0 (displaced n m u) 0 0 := by
  funext i j k l
  simp only [recipe,Redwood.slice,gather,Briar.displaced,topC,Pack.one,Pack.two,Pack.three]
  ring

lemma sliceB :
    Redwood.slice u Pack.sharp =
      recipe (m^3+(1-3*m+r)*r/2) (3*m^2+(1-3*m-r)/2) ((3*m-1)/2-r)
        (3*m-9/8) 1 (1/2) (displaced n m u) (fun i => u i^2 - (m-r)) (Banyan.boost u m r) := by
  funext i j k l
  rw [Redwood.slice,Pack.centered_sharp _ m r]
  simp only [recipe,gather,Briar.displaced,Banyan.boost,Pack.one,Pack.two,Pack.three,
    Pack.leaf,Pack.center,Pack.boosted]
  ring

lemma slice4 :
    Redwood.slice u (fun v => top4 v (m-x)) =
      recipe (Petal.constant m s x) (4*Petal.entry m s x) (2*(s+x^2))
        (6*(m^2-x^2)) (4*(m-x)) 1 (displaced n m u) (Briar.residual n 0 (s+m^2) u)
        (Briar.residual n (m-x) (s+x^2) u) := by
  funext i j k l
  rw [Redwood.slice,←Redwood.fourth_formula m s x]
  simp only [recipe,gather,Briar.displaced,Briar.residual,Pack.center,Pack.sq,sub_zero]

end
end Linnik2.Madrone

end

/- MadroneSingles -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)
open Redwood (recipe top4 topC item menu)
open Heron
variable (m r s x : ℝ)
variable [NeZero n] {W} (hW : Regular W)

lemma shift1 (W : Point n) : tilt W (displaced n (plain n u) u) = tilt W u :=
  shift W u _
lemma shift2 (W : Point n) : tilt W (fun i => u i ^ 2 - Blue.squared n u) = tilt W (sqv u) :=
  shift W (sqv u) _

include hW
lemma read3 :
    gain * cost W (Redwood.slice u Pack.three) =
      threePay (base W) (plain n u) (tilt W u) (two W (centre u)) (three W (centre u)) := by
  rw [slice3 u (plain n u),evaluate _ _ _ _ _ _ _ _ _ hW (Larch.mass_zero u) Larch.fact4,shift1]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,threePay]
  ring

lemma readC :
    gain * cost W (Redwood.slice u topC) =
      extraPay (base W) (plain n u) (tilt W u) (two W (centre u)) (three W (centre u)) := by
  rw [sliceC u (plain n u),evaluate _ _ _ _ _ _ _ _ _ hW (Larch.mass_zero u) Larch.fact4,shift1]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,extraPay]
  ring

lemma readB :
    gain * cost W (Redwood.slice u Pack.sharp) =
      plusPay (base W) (plain n u) (Blue.squared n u) (tilt W u) (tilt W (sqv u))
      (two W (centre u)) (three W (centre u)) (two W (rise u)) := by
  rw [sliceB u (plain n u) (plain n u - Blue.squared n u),sub_sub_cancel,
    evaluate _ _ _ _ _ _ _ _ _ hW (Larch.mass_zero u) (Larch.fact3 u),shift1,shift2]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,plusPay,Larch.rise]
  ring

end
end Linnik2.Madrone

end

/- MadroneMenu -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)
open Redwood (recipe top4 topC item menu)
open Heron
variable (m r s x : ℝ)
variable [NeZero n] {W} (hW : Regular W)

include hW
lemma read4 (x : ℝ) :
    gain * cost W (Redwood.slice u (fun v => top4 v (plain n u - x))) =
      fourPay (base W) (plain n u) (Blue.squared n u) (tilt W u) (tilt W (sqv u))
      (two W (centre u)) (three W (centre u)) (two W (bend u x)) x := by
  have hv : Briar.residual n 0 (Blue.squared n u - plain n u ^ 2 + plain n u ^ 2) u =
      fun i => u i^2 - Blue.squared n u := by simp [Briar.residual,funext_iff]
  rw [slice4 u (plain n u) (Blue.squared n u - plain n u^2) x,hv,
    evaluate _ _ _ _ _ _ _ _ _ hW (Larch.mass_zero u) (Larch.fact3 u),shift1,shift2]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,fourPay,Larch.bend,Petal.constant,Petal.entry]
  ring

theorem menu_eq :
    gain * menu W u =
      pick (base W) (plain n u) (Blue.squared n u) (tilt W u) (tilt W (sqv u))
        (two W (centre u)) (three W (centre u))
        (fun x => two W (bend u x)) (two W (Larch.rise u)) := by
  simp only [menu,item,mul_min_of_nonneg _ _ Larch.gain_pos.le,plain_cost,
    read3 u hW,readC u hW,readB u hW,read4 u hW,Larch.pick]
  rfl

end
end Linnik2.Madrone

end

/- OsierData -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Osier

end

/- OsierCheck -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

end
end Linnik2.Osier

end

/- OsierCash -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

end
end Linnik2.Osier

end

/- OsierStep -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

def shift (σ : Equiv.Perm I) (f : I → ℝ) := fun i => 3*f i - f (σ i)
def delta (g : D → ℝ) := fun i => 3*g i - g (pre i)

lemma parts (hc : Clock σ ι) (F : D → ℝ) (f : I → ℝ) :
    (𝔼 i, delta F (ι i)*f i) = 𝔼 i, F (ι i)*shift σ f i := by
  simp only [delta,shift,sub_mul,mul_sub,expect_sub_distrib,mul_assoc (3:ℝ),mul_left_comm _ (3:ℝ)]
  congr 1
  symm
  exact Fintype.expect_equiv σ _ _ fun i => by simp only [hc.next,pre,add_sub_cancel_right]

def delta2 (A : RealMat) : RealMat := fun i j =>
  delta (fun s => delta (A s) j) i

def delta3 (A : RealCube) : RealCube := fun i j k =>
  delta (fun s => delta2 (A s) j k) i

lemma by_two (hc : Clock σ ι) (A : RealMat) (f : I → ℝ) :
    weigh ι (delta2 A) f = weigh ι A (shift σ f) := by
  unfold weigh delta2
  have hw (i j : I) (x : ℝ) : x*f i*f j = x*f j*f i := by ring
  conv_lhs =>
    enter [2,i,2,j]
    rw [hw i j]
  simp only [←expect_mul]
  have hd (i : D) :
      (𝔼 j, delta (fun s => delta (A s) (ι j)) i * f j) =
      delta (fun s => 𝔼 j, A s (ι j) * shift σ f j) i := by
    simp only [delta,sub_mul,expect_sub_distrib,mul_assoc (3:ℝ),←mul_expect]
    simpa only [delta,sub_mul,mul_assoc (3:ℝ),expect_sub_distrib,←mul_expect] using
      congrArg₂ (fun x y : ℝ => 3*x-y) (parts hc (A i) f) (parts hc (A (pre i)) f)
  simp_rw [hd]
  rw [parts hc]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  exact expect_congr rfl fun j _ => by ring

lemma by_three (hc : Clock σ ι) (A : RealCube) (f : I → ℝ) :
    toll ι (delta3 A) f = toll ι A (shift σ f) := by
  have hh (i : D) : weigh ι (delta3 A i) f =
      delta (fun j => weigh ι (A j) (shift σ f)) i := by
    change _ = 3*weigh ι (A i) (shift σ f) - weigh ι (A (pre i)) (shift σ f)
    rw [←by_two hc,←by_two hc (A (pre i))]
    simp only [weigh,delta3,delta,sub_mul,expect_sub_distrib,mul_assoc (3:ℝ),←mul_expect]
  simp only [toll_outer,hh]
  exact parts hc _ _

end
end Linnik2.Osier

end

/- OsierEnergy -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

open Tamarack (rough)
lemma shifted (σ : Equiv.Perm I) (u : I → ℝ) :
    (𝔼 i, shift σ u i^2) = 4*Tamarack.energy σ u := by
  have he (i : I) : shift σ u i^2 =
      6*u i^2 + 3*(u i-u (σ i))^2 - 2*u (σ i)^2 := by unfold shift; ring
  have hp : (𝔼 i, u (σ i)^2) = 𝔼 i, u i^2 := Fintype.expect_equiv σ _ _ fun _ => rfl
  simp only [he,expect_sub_distrib,expect_add_distrib,←mul_expect,hp,Tamarack.energy,rough]
  ring

lemma triple_diff (r : Bool) :
    cNorm (tt r) 6615 = delta3 (cNorm (field r) 775680006004722000) := by
  funext i j k
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (cert_three r i j k)
  simp only [lift3,lift2,lift1,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [cNorm,delta3,delta2,delta,Int.cast_ofNat]
  linarith only [hz]

lemma triple_rate [Nonempty I] (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (base3 r) u| ≤ 0.0966*Tamarack.energy σ u*√(Tamarack.energy σ u) := by
  rw [high_map r ι hu,triple_diff,by_three hc]
  refine (space hc (cash r) (by norm_num) (by norm_num) (by norm_num) (shift σ u)).trans_eq ?_
  rw [shifted,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by norm_num]
  push_cast; ring

end
end Linnik2.Osier

end

/- OsierFirst -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

def fee (r : Bool) (i : D) := (first r i:ℝ)/(531440*735)

lemma fee_cost (r : Bool) :
    (𝔼 i, fee r i^2) ≤ (0.17113:ℝ)^2/4 := by
  have ht : ((∑ i, (first r i)^2 : ℤ):ℝ) ≤ 13404582885657600 := by
    exact_mod_cast cash_first r
  simp only [fee,expect_eq_sum_div_card,card_univ,D,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,Nat.cast_ofNat]
  linarith only [ht]

lemma fee_delta (r : Bool) : core r = delta (fee r) := by
  funext i
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (cert_first r i)
  simp only [lift1,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [core,delta,fee]
  linarith only [hz]

variable [Nonempty I]
lemma first_rate (r : Bool) (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core r (ι i)*w i)^2 ≤ 0.17113^2*Tamarack.energy σ w := by
  rw [fee_delta,parts hc]
  have ht : (𝔼 i, fee r (ι i)^2) ≤ 0.17113^2/4 :=
    (hc.mean (fun j => fee r j ^ 2)).trans_le (fee_cost r)
  refine (expect_mul_sq_le_sq_mul_sq ..).trans
    ((mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [shifted]
  ring

lemma mixed {z : R105} (hz : Legal z) (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, score z (ι i)*w i)^2 ≤ 0.17113^2*Tamarack.energy σ w := by
  obtain ⟨r,t,ht⟩ := score_exists hz.1 hz.2.1 hz.2.2
  simp only [ht]
  exact first_rate r (hc.shift t) w

end
end Linnik2.Osier

end

/- OsierResult -/
section
namespace Linnik2.Osier
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

open Caper (window)
variable [NeZero n] {z : R105}
theorem orbit [Nonempty I] (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (baseC z) u| ≤ 0.0966*Tamarack.energy σ u*√(Tamarack.energy σ u) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have ht (i j k : D) : baseC z i j k = base3 r (i-t) (j-t) (k-t) := by
    rw [h,←see3,←shiftC _ t (i-t) (j-t) (k-t),sub_add_cancel,sub_add_cancel,sub_add_cancel]
  simp only [toll,ht]
  exact triple_rate r (hc.shift t) hu

lemma rotates (hn : 12 ∣ n) : Clock (finRotate n) (Cinnamon.time 12) := by
  have he : finRotate n = tick n := by
    ext i
    rw [finRotate_apply]; rfl
  rw [he]
  exact clock hn

theorem cubic (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    |tri (window b) f| ≤
      0.0966*Tamarack.energy (finRotate n) f*√(Tamarack.energy (finRotate n) f) := by
  simp only [tri,third35 hn]
  exact orbit (Caper.valid35 b) (rotates hn) hf

theorem linear (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (f : Fin n → ℝ) :
    (𝔼 i, Madrone.root b i * f i)^2 ≤
      0.17113^2*Tamarack.energy (finRotate n) f :=
  mixed (Caper.valid35 b) (rotates hn) f

end
end Linnik2.Osier

end

/- AspenFlat -/
section
namespace Linnik2.Aspen
open Finset Real Blue
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}

def neutral : Mulberry.Gauge where
  field := fun _ _ => 0
  unit := by simp

def fixed (n : ℕ) (hp : 0 < x) (hy : 0 ≤ y) : OfferAt n where
  rho := uniform
  tax := uniform
  sigma := uniform
  field := fun _ _ => 0
  width := fun _ => 0
  gauge := neutral
  second := Balsam.empty 2 n
  smooth := Balsam.empty 2 n
  raw := Balsam.empty 3 n
  filtered := Balsam.empty 3 n
  p := x
  β := 0
  γ := y
  pos := hp
  slope := le_rfl
  floor := hy

theorem flat (hW : Regular W) (h : 4.09754 * base W < x) :
    ValidPrice W (x / gain) := by
  have hn : 0 ≤ avg4 W := expect_nonneg fun i _ => expect_nonneg fun j _ =>
    expect_nonneg fun k _ => expect_nonneg fun l _ => hW.nn i j k l
  have hp : 0 < (x / gain - 4.09754 * avg4 W) / 2.2043 := by
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    rw [lt_div_iff₀ Larch.gain_pos]
    unfold base at h
    linarith only [h]
  refine ⟨fixed n hp hn,fun _ => avg4 W,⟨?_,?_⟩,?_,?_⟩
  · intro u _
    simp only [net,fixed,zero_mul,sub_zero,sub_self]
    exact hp.le
  · intro u v _ _ _
    exact Or.inr (Or.inl (by simp [net,fixed]))
  · intro u _
    exact (min_le_left _ _).trans_eq (Madrone.plain_cost W)
  · simp only [OfferAt.quote,fixed]
    rw [div_mul_cancel₀ _ (by norm_num : (2.2043:ℝ) ≠ 0)]
    exact le_of_eq (by ring)

end
end Linnik2.Aspen

end

/- AspenBasis -/
section
namespace Linnik2.Aspen
open Finset Real Blue
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}

def band (b : (ZMod 35)ˣ) (W : Point n) := dot (gap b W) (gap b W)

def budget (d x y r : ℝ) := 0.81661*d + 0.6875*(d-1)^2 + 0.265625*x + y + 0.042*r

lemma band_nn : 0 ≤ band b W := dot_nonneg _

variable [NeZero n]
lemma linear_sq (hn : 12 ∣ n) :
    Madrone.linear b W ^ 2 ≤ band b W := by
  have hq : (𝔼 i, root b i * gap b W i)^2 ≤ 0.27542^2 * (𝔼 i, gap b W i ^ 2) :=
    (Mint.Legal.cost (Caper.valid35 b) (Osier.rotates hn) (gap b W)).trans (min_le_right _ _)
  rw [Madrone.linear,div_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 0.27542^2),
    band,Balsam.dot_self,mul_comm]
  exact hq

lemma value (hn : 12 ∣ n) :
    amount b W = budget (base W) (band b W) (restCost b W) (Madrone.linear b W) := by
  rw [Madrone.amount,budget,band,Madrone.squared b W hn]
  ring

lemma wall_zero : (𝔼 i : Fin n, wall W i) = 0 := by
  rw [show wall W = (fun i => gain*Caper.star W i - 4 * base W) by rfl]
  rw [expect_sub_distrib,←mul_expect,Caper.star_total,expect_const univ_nonempty,base]
  ring

lemma root_zero (hn : 12 ∣ n) : (𝔼 i : Fin n, root b i) = 0 :=
  Mint.Legal.zero (Caper.valid35 b) (Osier.rotates hn)

end
end Linnik2.Aspen

end

/- AspenBox -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}

structure Box (d x y r : ℝ) : Prop where
  left : 0.15 < d
  right : d < 6.622
  corr : r^2 ≤ x
  first : x < 28
  charge : 0 ≤ y
  high : y < 7.197
  flat : budget d x y r ≤ 4.09754*d

theorem inside (hr : r^2 ≤ x) (hy : 0 ≤ y) (hf : budget d x y r ≤ 4.09754*d) :
    Box d x y r := by
  unfold budget at hf
  have hx : -0.001661 ≤ 0.265625*x + 0.042*r := by
    linarith only [hr,sq_nonneg (r+0.042/0.53125)]
  have h : -7.195295 ≤ -4.65593*d + 0.6875*d^2 + 0.6875 := by
    linarith only [sq_nonneg (d-4.65593/1.375)]
  exact ⟨by linarith only [hf,hy,hx,sq_nonneg (d-0.15)],
    by linarith only [hf,hy,hx,sq_nonneg (d-6.622)], hr,
    by linarith only [hf,h,hy,hr,sq_nonneg (r+5.3)],hy,
    by linarith only [hf,h,hx],hf⟩

def Middle := ∀ (n : ℕ) [NeZero n], 2520 ∣ n → ∀ (b : (ZMod 35)ˣ) (W : Point n),
    Regular W → Box (base W) (band b W) (restCost b W) (Madrone.linear b W) →
      ValidPrice W (amount b W / gain)

theorem Middle.schedule (H : Middle) : Madrone.Schedule := by
  intro n _ hn b W hW
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  rcases lt_or_ge (4.09754 * base W) (amount b W) with h|h
  · exact flat hW h
  rw [value hk] at h
  exact H n hn b W hW (inside (linear_sq hk) (Madrone.rest_nn b W) h)

end
end Linnik2.Aspen

end

/- AspenChoice -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

structure PDF (f : Fin n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ f i
  sum : (𝔼 i, f i) = 1

def supply (f : Fin n → ℝ) (d : ℕ) : Fin d → ℝ :=
  if h : n = d then h ▸ f else fun _ => 1

lemma supply_self : supply f n = f := by simp [supply]

def PDF.law (hf : PDF f) : Law where
  p d i := supply f d i / d
  nn d i := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    by_cases h : n = d
    · subst d
      rw [supply_self]
      exact hf.nn i
    simp [supply,h]
  total d _ := by
    have h : (𝔼 i, supply f d i) = 1 := by
      by_cases h : n = d
      · subst d
        rw [supply_self]
        exact hf.sum
      simp [supply,h]
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin] at h
    rw [←sum_div]
    exact h

lemma PDF.score (hf : PDF f) (u : Fin n → ℝ) :
    selected hf.law n u = 𝔼 i, f i * u i^2 := by
  simp only [selected,law,supply_self,div_mul_eq_mul_div,←sum_div,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin]

def mix (f : Fin n → ℝ) (r : ℝ) := fun i => (1-r) + r * f i

lemma PDF.mix [NeZero n] (hf : PDF f) (hr : r ∈ Set.Icc (0:ℝ) 1) : PDF (mix f r) := by
  constructor
  · exact fun i => add_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg hr.1 (hf.nn i))
  simp only [Aspen.mix,expect_add_distrib,expect_const univ_nonempty,←mul_expect,hf.sum]
  ring

lemma PDF.blend [NeZero n] (hf : PDF f) (hr : r ∈ Set.Icc (0:ℝ) 1) (u : Fin n → ℝ) :
    selected (hf.mix hr).law n u = squared n u + r*(selected hf.law n u - squared n u) := by
  simp only [PDF.score,Aspen.mix,add_mul,mul_assoc,←mul_expect,expect_add_distrib,squared]
  ring

end
end Linnik2.Aspen

end

/- AspenFloor -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Madrone (tilt)
open Larch (sqv)

lemma range_root (b : (ZMod 35)ˣ) (i : Fin n) : root b i ∈ Set.Icc (-0.398:ℝ) 0.441 := by
  obtain ⟨h₃,h₅,h₇⟩ := Caper.valid35 b
  obtain ⟨c,r,h⟩ := Mint.score_exists h₃ h₅ h₇
  rw [root,h]
  exact Mint.ranged _ _

def pad (k : ℝ) := 1/(4*(k-0.398))
def density (b : (ZMod 35)ˣ) (W : Point n) (k : ℝ) (i : Fin n) :=
  (k + wall W i + pad k*(gap b W i)^2)/(k+pad k*band b W)

lemma pad_pos (hk : 0.398 < x) : 0 < pad x := by unfold pad; positivity
lemma denom_pos (hk : 0.398 < x) : 0 < x+pad x*band b W := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (pad_pos hk).le band_nn)

lemma corrected_nn (hk : 0.398 < x) (hy : -0.398 ≤ y) :
    0 ≤ x+t+pad x*(t-y)^2 := by
  have h : 0 < 4*(x-0.398) := by linarith
  rw [pad,div_mul_eq_mul_div,add_div' _ _ _ h.ne',le_div_iff₀ h]
  linarith only [sq_nonneg (t-y+2*(x-0.398)),mul_nonneg (sub_nonneg.mpr hy) h.le]

variable [NeZero n]

lemma corrected (b : (ZMod 35)ˣ) (W : Point n) (hk : 0.398 < x) :
    PDF (density b W x) := by
  constructor
  · exact fun i => div_nonneg (corrected_nn hk (range_root b i).1) (denom_pos hk).le
  simp only [density,←expect_div,expect_add_distrib,expect_const univ_nonempty,wall_zero, add_zero,←mul_expect,←Balsam.dot_self]
  exact div_self (denom_pos hk (b:=b) (W:=W)).ne'

def extra (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  𝔼 i, gap b W i ^ 2 * u i ^ 2

lemma evaluate (b : (ZMod 35)ˣ) (W : Point n) (hk : 0.398 < x) (u : Fin n → ℝ) :
    selected (corrected b W hk).law n u =
      (x * squared n u + tilt W (sqv u) + pad x * extra b W u) / (x + pad x * band b W) := by
  rw [PDF.score]
  simp only [density,div_mul_eq_mul_div,←expect_div,add_mul,expect_add_distrib,mul_assoc,
    ←mul_expect,extra,tilt,sqv,squared]

end
end Linnik2.Aspen

end

/- AspenMass -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Madrone (tilt)
open Larch (sqv)
variable [NeZero n]

lemma gap_mean (hn : 12 ∣ n) : (𝔼 i, gap b W i) = 0 := by
  simp only [gap,expect_sub_distrib,wall_zero,root_zero hn,sub_self]

omit [NeZero n] in
lemma extra_bound (hu : valid u) : extra b W u ∈ Set.Icc (0:ℝ) (band b W) := by
  rw [band,Balsam.dot_self]
  exact ⟨expect_nonneg fun i _ => by positivity,expect_le_expect fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hu.2 i).1 (hu.2 i).2)⟩

lemma extra_main (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    dot (gap b W) u ^ 2 ≤ extra b W u := by
  have he := expect_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
    (fun i => gap b W i * u i)
  simpa only [extra,dot,one_mul,one_pow,expect_const univ_nonempty,mul_pow] using he

omit [NeZero n] in
lemma extra_weight (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    dot (gap b W) (sqv u)^2 ≤ squared n u * extra b W u := by
  have h := Arcade.jensen (fun i => sq_nonneg (u i)) (gap b W)
  rw [Balsam.dot_symm]
  simpa only [sqv,dot,squared,extra,mul_comm] using h

lemma extra_reverse (hn : 12 ∣ n) (hu : valid u) :
    dot (gap b W) (sqv u)^2 ≤ (1-squared n u) * (band b W-extra b W u) := by
  have h := Arcade.jensen
    (fun i => sub_nonneg.mpr (pow_le_one₀ (hu.2 i).1 (hu.2 i).2 (n:=2))) (gap b W)
  rw [Balsam.dot_symm,band,Balsam.dot_self]
  simpa only [sqv,dot,squared,extra,sub_mul,one_mul,expect_sub_distrib,gap_mean hn,
    expect_const univ_nonempty,zero_sub,neg_sq,mul_comm] using h

end
end Linnik2.Aspen

end

/- AspenSplit -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

variable {p A B z w : ℝ}

theorem twoPrices (hp : 0 < p) (hc : A ≤ p)
    (h : ∀ r ∈ Set.Ico (0:ℝ) p, A < p - (1-z)*r ∨ B ≤ w*r) :
    A ≤ z*p ∨ B ≤ 0 ∨ A*w+(1-z)*B ≤ w*p := by
  rcases le_or_gt A (z*p) with he|he
  · exact Or.inl he
  have hz : 0 < 1-z := by
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul]
    exact he.trans_le hc
  let v := (p-A)/(1-z)
  have hv : v ∈ Set.Ico (0:ℝ) p :=
    ⟨div_nonneg (sub_nonneg.mpr hc) hz.le,(div_lt_iff₀ hz).mpr (by linarith only [he])⟩
  have heq : (1-z)*v = p-A := mul_div_cancel₀ _ hz.ne'
  rcases h v hv with h₁|h₁
  · linarith only [h₁,heq]
  refine Or.inr (Or.inr ?_)
  linarith only [mul_le_mul_of_nonneg_left h₁ hz.le,congrArg (· * w) heq]

def debit (W : Point n) (F : OfferAt n) (u : Fin n → ℝ) :=
  gain*menu W u - (gain*F.β)*trimmed F.tax n u - gain*F.γ

lemma debit_eq (W : Point n) (F : OfferAt n) (u : Fin n → ℝ) :
    debit W F u = gain * net F (menu W) u := by
  rw [debit,net]; ring

structure Terms (W : Point n) (F : OfferAt n) : Prop where
  peak : ∀ u, fair u → debit W F u ≤ gain*F.p
  test : ∀ u v, fair u → fair v → F.MayPair u v →
    ∀ r ∈ Set.Ico (0:ℝ) (gain*F.p),
      debit W F u < gain*F.p - (1-F.z u)*r ∨ debit W F v ≤ F.z v*r

theorem Terms.ready {F : OfferAt n} (h : Terms W F) : Ready F (menu W) := by
  constructor
  · intro u hu
    apply le_of_mul_le_mul_left _ Larch.gain_pos
    rw [←debit_eq]
    exact h.peak u hu
  intro u v hu hv huv
  have hh := twoPrices (mul_pos Larch.gain_pos F.pos) (h.peak u hu) (h.test u v hu hv huv)
  rw [debit_eq,debit_eq] at hh
  rcases hh with he|he|he
  · exact Or.inl (le_of_mul_le_mul_left (by linarith only [he]) Larch.gain_pos)
  · exact Or.inr (Or.inl (le_of_mul_le_mul_left (by linarith only [he]) Larch.gain_pos))
  exact Or.inr (Or.inr (le_of_mul_le_mul_left (by linarith only [he]) Larch.gain_pos))

theorem Terms.valid {F : OfferAt n} (h : Terms W F)
    (hc : gain * F.quote ≤ x) : ValidPrice W (x / gain) :=
  ⟨F,menu W,h.ready,fun _ _ => le_rfl,(le_div_iff₀ Larch.gain_pos).mpr
    (by rwa [mul_comm])⟩

end
end Linnik2.Aspen

end

/- AspenMotion -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Mulberry (centre centre_eq)
open Hemlock (prev power)

lemma rough_centre (u : Fin n → ℝ) :
    Tamarack.rough (finRotate n) (centre u) = roughness u := by
  simp only [Tamarack.rough,centre,sub_sub_sub_cancel_right,roughness]

lemma motion_four [NeZero n] (u : Fin n → ℝ) :
    roughness u ≤ 4*(squared n u-plain n u^2) := by
  rw [←rough_centre,←centre_eq]
  have he := Tamarack.diff (finRotate n) (centre u) (-1)
  linarith only [he,expect_nonneg (s:=univ) fun i _ =>
    sq_nonneg ((-1)*centre u i - centre u (finRotate n i))]

lemma wrap {f : Fin (n+1) → ℝ} (h : valid f) (i : Fin (n+1)) :
    (f i-f (finRotate (n+1) i))^2 ≤
      (f (finRotate (n+1) i)-f (prev (finRotate (n+1) i)))^2+
        if i = Fin.last n then 1 else 0 := by
  split_ifs with e
  · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    simpa only [sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (Hemlock.abs_diff (h.2 i) (h.2 (finRotate (n+1) i))) 2
  have h₁ : i.val < n := by
    by_contra! hh
    apply e
    exact Fin.ext (show i.val = n from by omega)
  have he : prev (finRotate (n+1) i) = i := by
    obtain ⟨k,hk⟩ := i
    rw [finRotate_of_lt (show k < n from h₁)]
    rfl
  rw [add_zero,he,sub_sq_comm]

lemma cost_cycle (h : valid u) :
    roughness u ≤ (𝔼 i, (u i-u (prev i))^2) + 1/(n:ℝ) := by
  cases n with
  | zero => exact (h.1 rfl).elim
  | succ n =>
    have hh := expect_le_expect (s:=univ) fun i _ => wrap h i
    have hx : (𝔼 i : Fin (n+1), if i = Fin.last n then (1:ℝ) else 0) =
        1/(↑(n+1:ℕ):ℝ) := by
      rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
      simp
    rw [expect_add_distrib,hx,turns (fun i => (u i-u (prev i))^2)] at hh
    exact hh

lemma motion_cap (hu : fair u) :
    plain n u+5*squared n u+0.583*roughness u ≤ 3.2839+0.583*(1/n) := by
  have h := hu.2.2.2.1
  simp only [motionPay,power,expect_add_distrib,←mul_expect] at h
  rw [plain,squared]
  linarith only [h,cost_cycle hu.1]

end
end Linnik2.Aspen

end

/- AspenProfile -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

variable {m V J : ℝ}

structure Profile (m V J : ℝ) : Prop where
  start : 0 ≤ m
  last : m ≤ 0.71652
  moment : m^2 ≤ V
  shape : V ≤ m
  second : V ≤ 0.52206
  fifth : m+5*V ≤ 3.2839
  nonneg : 0 ≤ J
  variance : J ≤ 4*(V-m^2)
  path : J ≤ 5.124*(m-V)+0.000794
  motion : m+5*V+0.583*J ≤ 3.284132
  black : 5*V+1.42*J ≤ 2.6588
  white : m+5*V+1.77*J ≤ 3.3499
  berry : -0.5*m+5*V+1.45*J ≤ 2.3567
  red : -1.5*m+5*V+1.5*J ≤ 1.7907

lemma profile [NeZero n] (hn : 2520 ∣ n) (hu : fair u) :
    Profile (plain n u) (squared n u) (roughness u) := by
  have hp : (2520:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (NeZero.pos n) hn
  have hq := one_div_le_one_div_of_le (by norm_num : 0 < (2520:ℝ)) hp
  have hs : 0 ≤ squared n u - plain n u ^ 2 := by
    rw [←Mulberry.centre_eq]
    exact expect_nonneg fun _ _ => sq_nonneg _
  have ht : squared n u ≤ plain n u := expect_le_expect fun i _ =>
    (show u i^2 ≤ u i by nlinarith only [(hu.1.2 i).1,(hu.1.2 i).2])
  obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ := hu.2.2.2
  refine ⟨(Mulberry.mean_mem hu.1).1,hu.2.2.1.1,sub_nonneg.mp hs,ht,hu.2.2.1.2.1,
    hu.2.2.1.2.2,expect_nonneg fun _ _ => sq_nonneg _,motion_four _,?_,?_,?_,?_,h₃,h₄⟩
  · have hz := hu.2.1.roughness_bound hu.1.2
    rw [show (2:ℝ)/n = 2*(1/n) by ring] at hz
    linarith only [hq,hz]
  · linarith only [hq,motion_cap hu]
  · simpa only [crest,Cord.want,zero_mul,zero_add,squared,roughness] using h₁
  simpa only [crest,Cord.want,one_mul,plain,squared,roughness] using h₂

lemma Profile.range (h : Profile m V J) :
    V ∈ Set.Icc (0:ℝ) 0.52206 ∧ V-m^2 ∈ Set.Icc (0:ℝ) (1/4) ∧
    m-V ∈ Set.Icc (0:ℝ) (1/4) ∧ J ∈ Set.Icc (0:ℝ) 1 :=
  ⟨⟨(sq_nonneg _).trans h.moment,h.second⟩,⟨sub_nonneg.mpr h.moment,
    by linarith only [h.shape,sq_nonneg (m-1/2)]⟩,⟨sub_nonneg.mpr h.shape,
    by linarith only [h.moment,sq_nonneg (m-1/2)]⟩,h.nonneg,
    by linarith only [h.variance,h.shape,sq_nonneg (m-1/2)]⟩

end
end Linnik2.Aspen

end

/- AshFacePoint -/
section
namespace Linnik2.AshFace
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def req (a f g c x y : ℝ) := a*x + f*x^2 + g*x^3 + c*(x-y)^2

lemma point_algebra {N M A F G C L E U V K B D u v i j : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hD : 0 < D)
    (h : (A*i*N^2+F*i^2*N+G*i^3+C*(i^2+j^2)*N+U*N^3)*(2*D*v^2)
     + L*N^2*(K*u^2*(N+j)+2*v^2*N*B) ≤
    (2*C*i*j*N+(E+V)*N^3)*(2*D*v^2) + L*N^2*(4*K*u*v*i)) :
    req (A/M) (F/M) (G/M) (C/M) (i/N) (j/N) + U/M ≤
      L/M * (2*(K/D)*(u/v)*(i/N) - (K/D)*(u/v)^2/2*(1+j/N) - B/D) +
        E/M + V/M := by
  unfold req
  field_simp
  linarith only [h]

lemma point_sound {N M A F G C L E U V P Q u v i j n : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hQ : 0 < Q)
    (h : point N M A F G C L E U V (tilt P Q n) (debit P Q n) (denom Q n) u v i j = true) :
    req (A/M) (F/M) (G/M) (C/M) (i/N) (j/N) + (U:ℝ)/M ≤
      (L:ℝ)/M * line n (P/Q) (u/v) (i/N) (j/N) + (E:ℝ)/M + (V:ℝ)/M := by
  simp only [point,decide_eq_true_eq] at h
  have hp := point_algebra (A:=(A:ℝ)) (F:=(F:ℝ)) (G:=(G:ℝ)) (C:=(C:ℝ)) (L:=(L:ℝ)) (E:=(E:ℝ))
    (U:=(U:ℝ)) (V:=(V:ℝ)) (K:=(tilt P Q n:ℝ)) (B:=(debit P Q n:ℝ))
    (u:=(u:ℝ)) (i:=(i:ℝ)) (j:=(j:ℝ)) (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)
    (Nat.cast_pos.mpr hv) (denom_pos hQ n) (by exact_mod_cast h)
  have hd := (denom_pos hQ n).ne'
  rw [tilt_eq P Q n hQ, debit_eq P Q n hQ,mul_div_cancel_left₀ _ hd,
    mul_div_cancel_left₀ _ hd] at hp
  refine hp.trans_eq ?_
  unfold line tax
  ring

end
end Linnik2.AshFace

end

/- AshFaceScan -/
section
namespace Linnik2.AshFace
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t a b c : ℝ} {n i j d : ℕ}

namespace Table

variable (T : Table)

def X (i : ℕ) : ℝ := (i:ℝ)/T.N
def Y (i : ℕ) : ℝ := (T.W i:ℝ)/T.M

def cost (x y : ℝ) := req ((T.A:ℝ)/T.M) ((T.F:ℝ)/T.M) ((T.G:ℝ)/T.M) ((T.C:ℝ)/T.M) x y

def affine (i j : ℕ) (x y : ℝ) :=
  (T.L:ℝ)/T.M * line T.n ((T.P i j:ℝ)/T.Q) ((u i:ℝ)/T.v j) x y + (T.E:ℝ)/T.M

lemma corners (hs : T.scan = true) (hi : i < T.N) (hj : j < T.N) :
    let check := fun l h => T.cost (T.X l) (T.X h) + T.Y l ≤
      T.affine i j (T.X l) (T.X h) + T.Y h
    ((check i j ∧ check i (j+1)) ∧ check (i+1) j) ∧ check (i+1) (j+1) := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hs
  have hh := hs.2 i hi j hj
  simp only [quad,Bool.and_eq_true] at hh
  have hv : 0 < T.v j := Nat.succ_pos _
  exact ⟨⟨⟨point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.1,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.2⟩

end Table

end
end Linnik2.AshFace

end

/- AshFaceBlend -/
section
namespace Linnik2.AshFace
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

namespace Table
variable (T : Table)

lemma mix_left (hu : u ∈ Set.Icc (0:ℝ) 1) (a b y r s z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : T.cost a y + r ≤ T.affine i j a y + z)
    (h2 : T.cost b y + s ≤ T.affine i j b y + z) :
    T.cost (mix a b u) y + mix r s u ≤ T.affine i j (mix a b u) y + z := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    have hx : 0 ≤ mix a b u := add_nonneg (mul_nonneg h ha) (mul_nonneg h' hb)
    have hp : 0 ≤ (T.F:ℝ)/T.M + (T.C:ℝ)/T.M + (T.G:ℝ)/T.M*(a+b+mix a b u) := by
      positivity
    have hn := mul_nonneg hp (mul_nonneg (mul_nonneg h' h) (sq_nonneg (a-b)))
    unfold mix at hn
    linarith only [hn]
  · unfold affine line mix
    ring

lemma mix_right (hu : u ∈ Set.Icc (0:ℝ) 1) (a b x r s z : ℝ)
    (h1 : T.cost x a + z ≤ T.affine i j x a + r)
    (h2 : T.cost x b + z ≤ T.affine i j x b + s) :
    T.cost x (mix a b u) + z ≤ T.affine i j x (mix a b u) + mix r s u := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    linear_combination ((T.C:ℝ)/T.M)*u*(1-u) * neg_nonpos.mpr (sq_nonneg (a-b))
  · unfold affine line mix
    ring

end Table

end
end Linnik2.AshFace

end

/- AshFaceCover -/
section
namespace Linnik2.AshFace
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

namespace Table
variable (T : Table)

def carrier (x z : ℝ) : Prop := ∃ i : ℕ, i < T.N ∧
  ∃ u ∈ Set.Icc (0:ℝ) 1, mix (T.X i) (T.X (i+1)) u = x ∧ mix (T.Y i) (T.Y (i+1)) u = z

lemma cover (hN : 0 < T.N) (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ z, T.carrier x z := by
  let i := min ⌊x*T.N⌋₊ (T.N-1)
  let u := x*T.N - i
  have hi : i < T.N := (min_le_right _ _).trans_lt (by omega)
  have h1 : (i:ℝ) ≤ x*T.N :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hx.1 (by positivity)))
  have h2 : x*T.N ≤ (i:ℝ)+1 := by
    by_cases h : ⌊x*T.N⌋₊ ≤ T.N-1
    · simpa only [i,min_eq_left h] using (Nat.lt_floor_add_one (x*T.N)).le
    · have e : T.N = i+1 := by unfold i; omega
      refine (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2).trans_eq ?_
      exact_mod_cast e
  refine ⟨_,i,hi,u,⟨sub_nonneg.mpr h1,sub_le_iff_le_add'.mpr h2⟩,?_,rfl⟩
  unfold u mix X
  push_cast
  field_simp
  ring

lemma pair (hs : T.scan = true) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : T.carrier x a) (hb : T.carrier y b) :
    T.cost x y + a ≤ T.L/(T.M:ℝ) * earn T.n x y + T.E/(T.M:ℝ) + b := by
  obtain ⟨i,hi,u,hu,rfl,rfl⟩ := ha
  obtain ⟨j,hj,v,hv,rfl,rfl⟩ := hb
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := T.corners hs hi hj
  have ha := T.mix_left hu _ _ _ _ _ _ (by unfold X; positivity) (by unfold X; positivity) h1 h3
  have hb := T.mix_left hu _ _ _ _ _ _ (by unfold X; positivity) (by unfold X; positivity) h2 h4
  refine (T.mix_right hv _ _ _ _ _ _ ha hb).trans ?_
  unfold affine
  gcongr
  exact line_le _ (by positivity) hx.1 hy.1 _

end Table

end
end Linnik2.AshFace

end

/- AshFaceMean -/
section
namespace Linnik2.AshFace
open Linnik2.Cord hiding Table req point point_algebra point_sound want
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def want (a f g c : ℝ) (v : Fin d → ℝ) :=
  a*(𝔼 i, v i)+f*(𝔼 i, v i^2)+g*(𝔼 i, v i^3)+c*(𝔼 i, (v i-v (finRotate d i))^2)

theorem Table.bound [NeZero d] (T : Table) (hs : T.scan = true) (v : Fin d → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    want (T.A/(T.M:ℝ)) (T.F/(T.M:ℝ)) (T.G/(T.M:ℝ)) (T.C/(T.M:ℝ)) v ≤
      T.L/(T.M:ℝ)*pressure T.n v + T.E/(T.M:ℝ) := by
  have hN : 0 < T.N := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs).1 :
    0 < T.N ∧ 0 < T.M ∧ 0 < T.Q).1
  choose z hz using fun i => T.cover hN (hv i)
  have he : (𝔼 i, z (finRotate d i)) = 𝔼 i, z i := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (finRotate d) z]
  have hh := expect_le_expect (s:=univ) fun i _ =>
    T.pair hs (hv i) (hv (finRotate d i)) (hz i) (hz _)
  simp only [cost,req,expect_add_distrib,←mul_expect,he] at hh
  have hc : (𝔼 _i : Fin d, (T.E:ℝ)/T.M) = T.E/(T.M:ℝ) := by
    simp [expect_eq_sum_div_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [hc] at hh
  exact le_of_add_le_add_right hh

end
end Linnik2.AshFace

end

/- AshFaceFirst -/
section
namespace Linnik2.AshFace
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cutFirst {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    0.065*plain d v + 0*squared d v + 0.62*(𝔼 i, v i^3) + 0.335*roughness v ≤ 0.34947 := by
  have hh := Table.bound _ scanFirst v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [cardFirst,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.AshFace

end

/- AshFaceSecond -/
section
namespace Linnik2.AshFace
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cutSecond {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    0.38*plain d v + 0*squared d v + 0.33*(𝔼 i, v i^3) + 0.228*roughness v ≤ 0.40191 := by
  have hh := Table.bound _ scanSecond v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [cardSecond,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.AshFace

end

/- AshFaceThird -/
section
namespace Linnik2.AshFace
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cutThird {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    0.015*plain d v + 0.31*squared d v + 0.35*(𝔼 i, v i^3) + 0.28*roughness v ≤ 0.34709 := by
  have hh := Table.bound _ scanThird v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [cardThird,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.AshFace

end

/- AshFaceFourth -/
section
namespace Linnik2.AshFace
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cutFourth {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    0.28*plain d v + 0*squared d v + 0.412*(𝔼 i, v i^3) + 0.253*roughness v ≤ 0.37578 := by
  have hh := Table.bound _ scanFourth v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [cardFourth,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.AshFace

end

/- AshFaceResult -/
section
namespace Linnik2.Aspen
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

structure Higher (m V J H : ℝ) : Prop where
  first : 0.065*m + 0.62*H + 0.335*J ≤ 0.34947
  second : 0.38*m + 0.33*H + 0.228*J ≤ 0.40191
  third : 0.015*m + 0.31*V + 0.35*H + 0.28*J ≤ 0.34709
  fourth : 0.28*m + 0.412*H + 0.253*J ≤ 0.37578

lemma higher [NeZero n] (hu : fair u) :
    Higher (plain n u) (squared n u) (roughness u) (𝔼 i, u i^3) :=
  ⟨by simpa only [zero_mul,add_zero] using AshFace.cutFirst hu,
   by simpa only [zero_mul,add_zero] using AshFace.cutSecond hu,
   AshFace.cutThird hu, by simpa only [zero_mul,add_zero] using AshFace.cutFourth hu⟩

end
end Linnik2.Aspen

end

/- CottonDigits -/
section
namespace Linnik2.Cotton
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Cotton

end

/- CottonTrade -/
section
namespace Linnik2.Cotton
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {k p : ℤ} {R : Mat}

lemma combine (ι : I → D) (b : Bool) (k : ℤ) (f : I → ℝ) :
    weigh ι (Larch.norm (aug b k) (4410*144*735^2)) f =
    weigh ι (Larch.norm (gg b) (4410*144)) f + (k:ℝ)*(𝔼 i, anti b (ι i)*f i)^2 := by
  have h : ∀ g : I → ℝ, (𝔼 i, g i)^2 = 𝔼 i, 𝔼 j, g i * g j := by
    intro g
    rw [sq,expect_mul]
    simp only [mul_expect]
  rw [h]
  simp only [weigh,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  simp only [Larch.norm,aug,anti,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow]
  ring

lemma joint [Nonempty I] (b : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0)
    (hh : Test (aug b k) R (4410*144*735^2) p 100000) :
    weigh ι (base2 b) u + k*(𝔼 i, core b (ι i)*u i)^2 ≤
      p/100000*Tamarack.rough σ u := by
  rw [low_map b ι hu,low_diff,by_two hc,hc.exchange b]
  have ht := limit hc hh (by norm_num) (by norm_num) (Larch.step σ u)
  rw [combine,Int.cast_ofNat] at ht
  exact ht

end
end Linnik2.Cotton

end

/- CottonResult -/
section
namespace Linnik2.Cotton
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ} {z : R105}

structure Trade (B y J : ℝ) : Prop where
  one : B + y^2 ≤ 0.0762*J
  three : B + 3*y^2 ≤ 0.1127*J
  six : B + 6*y^2 ≤ 0.2*J
  ten : B + 10*y^2 ≤ 0.33655*J

lemma origin (b : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    Trade (weigh ι (base2 b) u) (𝔼 i, core b (ι i)*u i) (Tamarack.rough σ u) := by
  constructor
  · convert joint b hc hu (check1 b) using 1 <;> norm_num
  · convert joint b hc hu (check3 b) using 1; norm_num
  · convert joint b hc hu (check6 b) using 1; norm_num
  convert joint b hc hu (check10 b) using 1; norm_num

lemma orbit (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    Trade (weigh ι (baseB z) u) (𝔼 i, score z (ι i)*u i) (Tamarack.rough σ u) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have hb (i j : D) : baseB z i j = base2 r (i-t) (j-t) := by
    rw [h,←see2,←shiftB _ t (i-t) (j-t),sub_add_cancel,sub_add_cancel]
  have hs (i : D) : score z i = core r (i-t) := by
    rw [h,←score_orbit r t (i-t),sub_add_cancel]
  simp only [weigh,hb,hs]
  exact origin r (hc.shift t) hu

theorem result [NeZero n] (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    Trade (bin (Caper.window b) f) (𝔼 i, Madrone.root b i * f i)
      (Tamarack.rough (finRotate n) f) := by
  simp only [bin,second35 hn]
  exact orbit (Caper.valid35 b) (Osier.rotates hn) hf

end
end Linnik2.Cotton

end

/- PlumDigits -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Plum

end

/- PlumCheck -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Plum

end

/- PlumBank -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Plum

end

/- PlumDrift -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

def shift (σ : Equiv.Perm I) (f : I → ℝ) := fun i => 2*f i - f (σ i)
def delta (g : D → ℝ) := fun i => 2*g i - g (pre i)

lemma parts (hc : Clock σ ι) (F : D → ℝ) (f : I → ℝ) :
    (𝔼 i, delta F (ι i)*f i) = 𝔼 i, F (ι i)*shift σ f i := by
  simp only [delta,shift,sub_mul,mul_sub,expect_sub_distrib,mul_assoc (2:ℝ),mul_left_comm _ (2:ℝ)]
  congr 1
  symm
  exact Fintype.expect_equiv σ _ _ fun i => by simp only [hc.next,pre,add_sub_cancel_right]

def delta2 (A : RealMat) : RealMat := fun i j =>
  delta (fun s => delta (A s) j) i

lemma by_two (hc : Clock σ ι) (A : RealMat) (f : I → ℝ) :
    weigh ι (delta2 A) f = weigh ι A (shift σ f) := by
  unfold weigh delta2
  have hw (i j : I) (x : ℝ) : x*f i*f j = x*f j*f i := by ring
  conv_lhs =>
    enter [2,i,2,j]
    rw [hw i j]
  simp only [←expect_mul]
  have hd (i : D) :
      (𝔼 j, delta (fun s => delta (A s) (ι j)) i * f j) =
      delta (fun s => 𝔼 j, A s (ι j) * shift σ f j) i := by
    simp only [delta,sub_mul,expect_sub_distrib,mul_assoc (2:ℝ),←mul_expect]
    simpa only [delta,sub_mul,mul_assoc (2:ℝ),expect_sub_distrib,←mul_expect] using
      congrArg₂ (fun x y : ℝ => 2*x-y) (parts hc (A i) f) (parts hc (A (pre i)) f)
  simp_rw [hd]
  rw [parts hc]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  exact expect_congr rfl fun j _ => by ring

lemma shifted (σ : Equiv.Perm I) (u : I → ℝ) :
    (𝔼 i, shift σ u i^2) = var u + 2*Tamarack.rough σ u := by
  have he (i : I) : shift σ u i^2 =
      2*u i^2 + 2*(u i-u (σ i))^2 - u (σ i)^2 := by unfold shift; ring
  have hp : (𝔼 i, u (σ i)^2) = 𝔼 i, u i^2 := Fintype.expect_equiv σ _ _ fun _ => rfl
  simp only [he,expect_sub_distrib,expect_add_distrib,←mul_expect,hp,Tamarack.rough,var]
  ring

def drift (A : RealCube) : RealCube := fun i => delta2 (A i)
lemma toll_drift (hc : Clock σ ι) (A : RealCube) (u : I → ℝ) :
    toll ι (drift A) u ^ 2 ≤ energy ι A u * (var u + 2*Tamarack.rough σ u)^2 := by
  have h : toll ι (drift A) u = 𝔼 j, 𝔼 k, Larch.slice ι A u j k * (shift σ u j * shift σ u k) := by
    simp only [toll_outer,drift,by_two hc]
    simp only [weigh,expect_mul]
    rw [expect_comm]
    refine expect_congr rfl fun j _ => ?_
    rw [expect_comm]
    simp only [Larch.slice,expect_mul]
    refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
    ring
  have h₁ := expect_mul_sq_le_sq_mul_sq univ
    (fun p : I × I => Larch.slice ι A u p.1 p.2) (fun p => shift σ u p.1*shift σ u p.2)
  rw [←univ_product_univ,expect_product,expect_product,expect_product] at h₁
  simp only [mul_pow,←mul_expect,←expect_mul,shifted] at h₁
  rw [h,energy,sq (var u + 2*Tamarack.rough σ u)]
  simpa only [←mul_expect,←expect_mul,shifted] using h₁

end
end Linnik2.Plum

end

/- PlumRotate -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

def rotate (A : RealCube) : RealCube := fun i j k => A j k i

lemma toll_rotate (ι : I → D) (A : RealCube) (f : I → ℝ) :
    toll ι (rotate A) f = toll ι A f := by
  unfold toll
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun k _ => expect_congr rfl fun i _ => ?_
  unfold rotate
  ring

def form (b : Bool) := cNorm (field b) bank

lemma symm (b : Bool) (i j k : D) :
    drift (form b) i j k + rotate (drift (form b)) i j k + rotate (rotate (drift (form b))) i j k =
      3 * cNorm (tt b) 6615 i j k := by
  have he := congrArg (fun t : ℤ => (t:ℝ)) (split_test b i j k)
  simp only [lap,index,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at he
  simp only [drift,form,bank,rotate,cNorm,delta2,delta,Int.cast_ofNat]
  linarith only [he]

lemma total (b : Bool) (ι : I → D) (f : I → ℝ) :
    toll ι (drift (form b)) f = toll ι (cNorm (tt b) 6615) f := by
  let A := drift (form b)
  have hh : toll ι A f + toll ι (rotate A) f + toll ι (rotate (rotate A)) f =
      3 * toll ι (cNorm (tt b) 6615) f := by
    simp only [toll,mul_expect,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ => ?_
    rw [←mul_assoc,←mul_assoc,←mul_assoc,←symm]
    unfold A
    ring
  rw [toll_rotate,toll_rotate,toll_rotate] at hh
  change toll ι A f = _
  linarith only [hh]

end
end Linnik2.Plum

end

/- PlumPrefix -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

lemma tag_step :
    Larch.norm (diff2 tag) 1 = Larch.delta2 (Larch.norm tag 1) := by
  funext i j
  simp only [Larch.norm,Larch.delta2,Larch.delta,diff2,Int.cast_sub,Int.cast_one,Int.cast_add,div_one]
  ring

lemma ledger [Nonempty I] (hc : Clock σ ι) (f : I → ℝ) :
    weigh ι (Larch.norm (diff2 tag) 1) f ≤ Tamarack.rough σ f := by
  rw [tag_step,Larch.by_two hc]
  have he : weigh ι (Larch.norm tag 1) (Larch.step σ f) ≤
    1 * (𝔼 i, Larch.step σ f i ^ 2) := by
    apply row_bound hc <;> intro i <;>
      rw [Fintype.expect_eq_sum_div_card] <;>
      norm_num [Larch.norm,D,tag,apply_ite]
  rwa [one_mul] at he

lemma combine (b : Bool) (r z : ℤ) (ι : I → D) (f : I → ℝ) :
    weigh ι (Larch.norm (plus b r z) weight) f =
      weigh ι (Larch.norm (hh b) 4410) f + r*weigh ι (matOf (form b)) f -
      (z:ℝ)/100000*weigh ι (Larch.norm (diff2 tag) 1) f := by
  have hq : matOf (form b) = Larch.norm (area b) (bank^2*144) := by
    rw [form,mat_cNorm,show square (field b) = area b by exact funext fun i => funext (area_test b i)]
  rw [hq]
  simp only [weigh,mul_expect,←expect_sub_distrib,←expect_add_distrib]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  simp only [Larch.norm,weight,plus,bank,Int.cast_sub,Int.cast_pow,
    Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
  ring

end
end Linnik2.Plum

end

/- PlumTrade -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

variable [Nonempty I]

theorem charge {b : Bool} {r z p : ℤ} {R : Mat}
    (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0)
    (hz : 0 ≤ z) (ht : Test (plus b r z) R weight p 100000) :
    weigh ι (base2 b) u + r * energy ι (form b) u ≤
      (p:ℝ)/100000*var u+(z:ℝ)/100000*Tamarack.rough σ u := by
  have h := limit hc ht (by norm_num [weight,bank]) (by norm_num) u
  rw [combine,Int.cast_ofNat,←energy_eq hc] at h
  rw [low_map b ι hu]
  have hc' : 0 ≤ (z:ℝ)/100000 := div_nonneg (by exact_mod_cast hz) (by norm_num)
  exact (sub_le_iff_le_add.mp h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ledger hc u) hc'))

structure Rule (B C S J : ℝ) : Prop where
  exists_energy : ∃ e : ℝ, 0 ≤ e ∧ C^2 ≤ e*(S+2*J)^2 ∧
    B+7*e ≤ 0.0021*S+0.078*J ∧ B+12*e ≤ 0.0034*S+0.086*J ∧
    B+16*e ≤ 0.0035*S+0.094*J ∧ B+20*e ≤ 0.00575*S+0.102*J

theorem origin (b : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    Rule (weigh ι (base2 b) u) (toll ι (base3 b) u) (var u) (Tamarack.rough σ u) := by
  refine ⟨⟨energy ι (form b) u,expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _,
     ?_,?_,?_,?_,?_⟩⟩
  · rw [high_map b ι hu,←total]
    exact toll_drift hc (form b) u
  · convert charge hc hu (by norm_num) (good7 b) using 1; norm_num
  · convert charge hc hu (by norm_num) (good12 b) using 1; norm_num
  · convert charge hc hu (by norm_num) (good16 b) using 1; norm_num
  convert charge hc hu (by norm_num) (good20 b) using 1; norm_num

end
end Linnik2.Plum

end

/- PlumResult -/
section
namespace Linnik2.Plum
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

variable [Nonempty I] {z : R105}

theorem orbit (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    Rule (weigh ι (baseB z) u) (toll ι (baseC z) u) (var u) (Tamarack.rough σ u) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have hb (i j : D) : baseB z i j = base2 r (i-t) (j-t) := by
    rw [h,←see2,←shiftB _ t (i-t) (j-t),sub_add_cancel,sub_add_cancel]
  have ht (i j k : D) : baseC z i j k = base3 r (i-t) (j-t) (k-t) := by
    rw [h,←see3,←shiftC _ t (i-t) (j-t) (k-t),sub_add_cancel,sub_add_cancel,sub_add_cancel]
  simp only [weigh,toll,hb,ht]
  exact origin r (hc.shift t) hu

theorem result [NeZero n] (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    Rule (bin (Caper.window b) f) (tri (Caper.window b) f) (var f)
      (Tamarack.rough (finRotate n) f) := by
  simp only [bin,tri,second35 hn,third35 hn]
  exact orbit (Caper.valid35 b) (Osier.rotates hn) hf

end
end Linnik2.Plum

end

/- LotusBed -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Bed where
  D : ℝ
  x : ℝ
  l : ℝ
  t : ℝ
  B : ℝ
  P : ℝ
  C : ℝ
  Q : ℝ

def Bed.U (R : Bed) := R.t^2
def Bed.delta (R : Bed) := R.D-1
def Bed.budget (R : Bed) := Aspen.budget R.D R.x R.U R.l
structure Bed.Legal (R : Bed) : Prop where
  inner : Aspen.Box R.D R.x R.U R.l
  t : 0 ≤ R.t
  b : 0 ≤ R.B
  p : 0 ≤ R.P
  c : 0 ≤ R.C
  q : 0 ≤ R.Q
  sum : 512*R.U = 36*R.B^2 + 78*R.P^2 + 5*R.C + 12*R.Q

def bed (b : (ZMod 35)ˣ) (W : Point n) : Bed where
  D := base W
  x := band b W
  l := Madrone.linear b W
  t := √(restCost b W)
  B := √(dot (Madrone.bin b W) (Madrone.bin b W))
  P := √(dot (pair (finRotate n) (Madrone.bin b W)) (pair (finRotate n) (Madrone.bin b W)))
  C := dot (Madrone.tri b W) (Madrone.tri b W)
  Q := dot (triple (finRotate n) (Madrone.tri b W)) (triple (finRotate n) (Madrone.tri b W))

lemma bed_U : (bed b W).U = restCost b W := sq_sqrt (Madrone.rest_nn b W)

lemma lawful (h : Aspen.Box (base W) (band b W) (restCost b W) (Madrone.linear b W)) :
    (bed b W).Legal := by
  refine ⟨by rw [bed_U]; exact h,sqrt_nonneg _,sqrt_nonneg _,sqrt_nonneg _,dot_nonneg _,
    dot_nonneg _,?_⟩
  rw [bed_U]
  simp only [bed,sq_sqrt (dot_nonneg _),restCost,Madrone.highCost]
  ring

lemma bed_budget [NeZero n] (hn : 12 ∣ n) :
    (bed b W).budget = amount b W := by rw [Bed.budget,bed_U,Aspen.value hn]; rfl

lemma quad_sq (H : Balsam.Q n) (f : Fin n → ℝ) :
    quad H f ^ 2 ≤ dot H H * var f ^ 2 := by
  rw [Balsam.quad]
  change (𝔼 i, H i * Balsam.prod f f i)^2 ≤ _
  refine (expect_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  rw [←Balsam.dot_self,←Balsam.dot_self,Balsam.dot_prod,Balsam.dot_self f,sq]
  rfl

lemma cube_sq (K : Balsam.C n) (f : Fin n → ℝ) :
    cube K f ^ 2 ≤ dot K K * var f ^ 3 := by
  rw [Balsam.cube]
  change (𝔼 i, K i * Balsam.prod (Balsam.prod f f) f i)^2 ≤ _
  refine (expect_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  rw [←Balsam.dot_self,←Balsam.dot_self,Balsam.dot_prod,Balsam.dot_prod,Balsam.dot_self f,
    pow_succ,sq]
  rfl

end
end Linnik2.Lotus

end

/- LotusLift -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Bed.cover (R : Bed) (S J : ℝ) := min (R.B*S) (R.P*(S+(3/4)*J))
def Bed.Cubes (R : Bed) (S J c : ℝ) :=
  c^2 ≤ R.C*S^3 ∧ c^2 ≤ R.Q*(S+(3/4)*J)^3

def full (W : Point n) (b : (ZMod 35)ˣ) (f : Fin n → ℝ) :=
  Larch.bin (window b) f + (bed b W).cover (var f) (rough (finRotate n) f)

lemma quad_le (H : Balsam.Q n) (f : Fin n → ℝ) :
    quad H f ≤ √(dot H H)*var f := by
  have hv : 0 ≤ var f := expect_nonneg fun _ _ => sq_nonneg _
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
  rw [sq_abs,mul_pow,sq_sqrt (dot_nonneg _)]
  exact quad_sq H f

lemma smooth_le (H : Balsam.Q n) (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    quad H f ≤ √(dot (pair σ H) (pair σ H))*energy σ f := by
  have hv := Tamarack.energy_nn σ f
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
  rw [sq_abs,mul_pow,sq_sqrt (dot_nonneg _),sq (energy σ f),Balsam.dot_self]
  exact Tamarack.two_bound σ f f H

lemma lift_two (b : (ZMod 35)ˣ) (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    two W f ≤ full W b f := by
  rw [Madrone.two_eq b hW hf]
  exact add_le_add le_rfl (le_min (quad_le _ _) (smooth_le _ _ _))

lemma lift_three (b : (ZMod 35)ˣ) (W : Point n) (f : Fin n → ℝ) :
    (bed b W).Cubes (var f) (rough (finRotate n) f) (cube (Madrone.tri b W) f) := by
  refine ⟨cube_sq _ _,?_⟩
  change _ ≤ dot _ _ * energy (finRotate n) f ^ 3
  rw [Balsam.dot_self,pow_succ _ 2,sq (energy _ _)]
  exact Tamarack.three_bound (finRotate n) f f f (Madrone.tri b W)

variable [NeZero n]

lemma tick_eq : Larch.tick n = finRotate n := by ext i; rw [finRotate_apply]; rfl

lemma low (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    Larch.bin (window b) f ≤ min (0.15*var f) (0.0682*rough (finRotate n) f) ∧
    |Larch.tri (window b) f| ≤ min (0.396*var f*√(var f))
      (0.315*rough (finRotate n) f*√(rough (finRotate n) f)) := by
  rw [←tick_eq]
  exact Larch.low hn b hf

end
end Linnik2.Lotus

end

/- LotusLeaf -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Leaf where
  m : ℝ
  V : ℝ
  J : ℝ
  H : ℝ
  K : ℝ
  y : ℝ
  w : ℝ
  y₀ : ℝ
  w₀ : ℝ
  X : ℝ
  B : ℝ
  C : ℝ
  L : ℝ
  Y : ℝ

def Leaf.S (o : Leaf) := o.V-o.m^2
def Leaf.G (o : Leaf) := o.S+(3/4)*o.J
def Leaf.R (o : Leaf) := o.y-o.y₀
def Leaf.T (o : Leaf) := o.w-o.w₀
def Leaf.total (o : Leaf) := o.C+o.L

def leaf (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) : Leaf where
  m := plain n u
  V := squared n u
  J := roughness u
  H := 𝔼 i, u i^3
  K := 𝔼 i, u i^4
  y := tilt W u
  w := tilt W (sqv u)
  y₀ := dot (root b) u
  w₀ := dot (root b) (sqv u)
  X := extra b W u
  B := Larch.bin (window b) (centre u)
  C := |Larch.tri (window b) (centre u)|
  L := cube (Madrone.tri b W) (centre u)
  Y := gain*menu W u

lemma leaf_R : (leaf b W u).R = dot (gap b W) u := by
  simp only [Leaf.R,leaf,tilt,gap,Balsam.dot,sub_mul,expect_sub_distrib]

lemma leaf_T : (leaf b W u).T = dot (gap b W) (sqv u) := by
  simp only [Leaf.T,leaf,tilt,gap,Balsam.dot,sub_mul,expect_sub_distrib]

variable [NeZero n]
lemma leaf_S : (leaf b W u).S = var (centre u) := (Mulberry.centre_eq u).symm
omit [NeZero n] in
lemma leaf_J : (leaf b W u).J = rough (finRotate n) (centre u) := (Aspen.rough_centre u).symm
lemma leaf_G : (leaf b W u).G = energy (finRotate n) (centre u) := by
  rw [Leaf.G,leaf_S,leaf_J]; rfl

lemma leaf_y (hn : 12 ∣ n) :
    (leaf b W u).y₀ = (𝔼 i, root b i * centre u i) := by
  simp only [centre,mul_sub,expect_sub_distrib,←expect_mul,Aspen.root_zero hn,zero_mul,
    sub_zero,leaf,Balsam.dot]

lemma leaf_three (hW : Regular W) :
    three W (centre u) ≤ (leaf b W u).total := by
  rw [Madrone.three_eq (f:=centre u) b hW (Larch.mass_zero u)]
  exact add_le_add (le_abs_self _) le_rfl

end
end Linnik2.Lotus

end

/- LotusCrown -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Crown (R : Bed) (o : Leaf) : Prop where
  profile : Aspen.Profile o.m o.V o.J
  extra : Aspen.Higher o.m o.V o.J o.H
  first : o.y₀^2 ≤ min (0.19084^2*o.J) (0.27542^2*o.S)
  osier : o.y₀^2 ≤ 0.17113^2*o.G
  second : o.B ≤ min (0.15*o.S) (0.0682*o.J)
  both : Cotton.Trade o.B o.y₀ o.J
  abs : 0 ≤ o.C
  third : o.C ≤ min (0.396*o.S*√o.S) (0.315*o.J*√o.J)
  filtered : o.C ≤ 0.0966*o.G*√o.G
  mix : Plum.Rule o.B o.C o.S o.J
  cubes : R.Cubes o.S o.J o.L

lemma rule_abs {A c S : ℝ} (h : Plum.Rule A c S J) : Plum.Rule A |c| S J := by
  obtain ⟨e,h₁,h₂,h₃⟩ := h.exists_energy
  exact ⟨⟨e,h₁,by rwa [sq_abs],h₃⟩⟩

variable [NeZero n]

lemma crown (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) (hu : fair u) :
    Crown (bed b W) (leaf b W u) := by
  have h := dvd_trans (by decide : 12 ∣ 2520) hn
  have hc : (𝔼 i, centre u i) = 0 := Larch.mass_zero u
  have hl := low h b hc
  refine ⟨Aspen.profile hn hu,Aspen.higher hu,?_,?_,?_,?_,abs_nonneg _,?_,?_,?_,?_⟩
  · rw [leaf_y h,leaf_S,leaf_J]
    exact Mint.Legal.cost (Caper.valid35 b) (Osier.rotates h) _
  · rw [leaf_y h,leaf_G]
    exact Osier.linear h b _
  · rw [leaf_S,leaf_J]; exact hl.1
  · rw [leaf_y h,leaf_J]; exact Cotton.result h b hc
  · rw [leaf_S,leaf_J]; exact hl.2
  · rw [leaf_G]; exact Osier.cubic h b hc
  · rw [leaf_S,leaf_J]; exact rule_abs (Plum.result h b hc)
  rw [leaf_S,leaf_J]; exact lift_three _ _ _

end
end Linnik2.Lotus

end

/- LotusCut -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Larch (cut)

def Leaf.span (o : Leaf) (p : ℝ) := o.K - 2*p*o.H + p^2*o.V - (o.V-p*o.m)^2
def Leaf.motion (o : Leaf) (p : ℝ) :=
  min (4*o.span p) ((max p (2-p))^2*o.J)
def Leaf.bend (o : Leaf) (R : Bed) (p : ℝ) :=
  let S := o.span p
  let J := o.motion p
  min (0.15*S) (0.0682*J) + R.cover S J

lemma motion (f : Fin n → ℝ) :
    rough (finRotate n) f ≤ 4*var f := by
  have he := Tamarack.diff (finRotate n) f (-1)
  unfold var
  linarith only [he,expect_nonneg (s:=univ) fun i _ =>
    sq_nonneg ((-1)*f i - f (finRotate n i))]

lemma cut_motion (hu : valid u) (p : ℝ) :
    rough (finRotate n) (cut u p) ≤ (max p (2-p))^2*roughness u := by
  unfold rough roughness
  rw [mul_expect]
  exact expect_le_expect fun i _ =>
    Mint.drift (hu.2 i) (hu.2 _) (le_max_left _ _) (le_max_right _ _)

variable [NeZero n]

lemma cut_zero (u : Fin n → ℝ) (p : ℝ) : (𝔼 i, cut u p i) = 0 := by
  simp only [cut,Mint.form,plain,squared,expect_sub_distrib,←mul_expect,
    expect_const univ_nonempty,sub_self]

lemma cut_span (p : ℝ) :
    var (cut u p) = (leaf b W u).span p := by
  have e (i : Fin n) : cut u p i ^ 2 =
      u i^4-2*p*u i^3+p^2*u i^2-2*(squared n u-p*plain n u)*(u i^2-p*u i)
        +(squared n u-p*plain n u)^2 := by simp only [cut,Mint.form]; ring
  simp only [var,e,Leaf.span,leaf,plain,squared,expect_add_distrib,expect_sub_distrib,
    ←mul_expect,expect_const univ_nonempty]
  ring

lemma cut_le (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W)
    (hu : valid u) (p : ℝ) :
    two W (cut u p) ≤ (leaf b W u).bend (bed b W) p := by
  have h := cut_zero u p
  have hm : rough (finRotate n) (cut u p) ≤ (leaf b W u).motion p := by
    rw [Leaf.motion,←cut_span]
    exact le_min (motion _) (cut_motion hu p)
  refine (lift_two b hW h).trans ?_
  rw [full,Leaf.bend,cut_span (W:=W) (b:=b)]
  refine add_le_add ?_ ?_
  · have hl := (low hn b h).1
    rw [cut_span (W:=W) (b:=b)] at hl
    exact hl.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))
  exact min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))
      (sqrt_nonneg _))

end
end Linnik2.Lotus

end

/- LotusBounds -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Larch (fourPay threePay extraPay plusPay)
variable {B C L B' C' L' : ℝ}

lemma mono_four (hx : x ∈ Set.Icc (0:ℝ) m) (hB : B ≤ B') (hC : C ≤ C') (hL : L ≤ L') :
    fourPay d m V y z B C L x ≤ fourPay d m V y z B' C' L' x := by
  have h : x^2 ≤ m^2 := pow_le_pow_left₀ hx.1 hx.2 2
  exact add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr h)))
    (mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hx.2))) (div_le_div_of_nonneg_right hL (by norm_num))

lemma mono_three (hm : 0 ≤ m) (hB : B ≤ B') (hC : C ≤ C') :
    threePay d m y B C ≤ threePay d m y B' C' := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by positivity)))
    (div_le_div_of_nonneg_right hC (by norm_num))

lemma mono_extra (hm : 1/3 ≤ m) (hB : B ≤ B') (hC : C ≤ C') :
    extraPay d m y B C ≤ extraPay d m y B' C' := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by linarith only [hm])))
    (mul_le_mul_of_nonneg_left hC (by norm_num))

lemma mono_plus (hm : 3/8 ≤ m) (hB : B ≤ B') (hC : C ≤ C') (hL : L ≤ L') :
    plusPay d m V y z B C L ≤ plusPay d m V y z B' C' L' := add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hB (by linarith only [hm])))
    (div_le_div_of_nonneg_right hC (by norm_num))) (div_le_div_of_nonneg_right hL (by norm_num))

def Leaf.bin (o : Leaf) (R : Bed) := o.B+R.cover o.S o.J
def Leaf.four (o : Leaf) (R : Bed) (t : ℝ) :=
  let x := o.m*t
  fourPay R.D o.m o.V o.y o.w (o.bin R) o.total (o.bend R (2*(o.m-x))) x

structure Bounds (R : Bed) (o : Leaf) : Prop where
  cap : o.Y ≤ R.D
  a : o.Y ≤ o.four R 0
  b : o.Y ≤ o.four R 0.16
  c : o.Y ≤ o.four R 0.33
  d : o.Y ≤ o.four R 0.5
  three : o.Y ≤ threePay R.D o.m o.y (o.bin R) o.total
  edge : 1/3 ≤ o.m → o.Y ≤ extraPay R.D o.m o.y (o.bin R) o.total
  plus : 3/8 ≤ o.m → o.Y ≤ plusPay R.D o.m o.V o.y o.w (o.bin R) o.total (o.bend R (-1/2))

end
end Linnik2.Lotus

end

/- LotusRead -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]
lemma upper (hW : Regular W) :
    two W (centre u) ≤ (leaf b W u).bin (bed b W) := by
  rw [Leaf.bin,leaf_S,leaf_J]
  exact lift_two (f:=centre u) b hW (Larch.mass_zero u)

open Larch (fourPay)

lemma stencil (hn : 12 ∣ n) (hW : Regular W) (hu : valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (leaf b W u).Y ≤ fourPay (base W) (plain n u) (squared n u) (tilt W u)
        (tilt W (sqv u)) (two W (centre u)) (three W (centre u))
        (two W (Larch.bend u (plain n u*t))) (plain n u*t)) :
    (leaf b W u).Y ≤ (leaf b W u).four (bed b W) t := by
  have hm := (Mulberry.mean_mem hu).1
  have hl := cut_le hn b hW hu (2*(plain n u-plain n u*t))
  rw [←Larch.bend_cut] at hl
  exact h.trans (mono_four ⟨mul_nonneg hm ht.1,mul_le_of_le_one_right hm ht.2⟩
    (upper hW) (leaf_three hW) hl)

theorem bounds (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : valid u) :
    Bounds (bed b W) (leaf b W u) := by
  have h := (Madrone.menu_eq u hW).le
  simp only [Larch.pick,le_min_iff] at h
  obtain ⟨hc,⟨ha,hb⟩,⟨hd,he⟩,h₃,h₄,h₅⟩ := h
  have hq := upper (b:=b) (u:=u) hW
  have ht := leaf_three (b:=b) (u:=u) hW
  have hl := cut_le hn b hW hu (-1/2)
  rw [←Larch.rise_cut] at hl
  exact ⟨hc,stencil hn hW hu (by constructor <;> norm_num) ha,
    stencil hn hW hu (by constructor <;> norm_num) hb,
    stencil hn hW hu (by constructor <;> norm_num) hd,
    stencil hn hW hu (by constructor <;> norm_num) he,
    h₃.trans (mono_three (Mulberry.mean_mem hu).1 hq ht),
    fun hp => h₄.trans (mono_extra hp hq ht),fun hp => h₅.trans (mono_plus hp hq ht hl)⟩

end
end Linnik2.Lotus

end

/- LotusRoot -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]
lemma root_norm (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    var (root b : Fin n → ℝ) ≤ 0.27542^2 := by
  have h : dot (root b) (root b : Fin n → ℝ)^2 ≤ 0.27542^2*var (root b : Fin n → ℝ) :=
    (Mint.Legal.cost (Caper.valid35 b) (Osier.rotates hn)
      (root b : Fin n → ℝ)).trans (min_le_right _ _)
  rw [Balsam.dot_self] at h
  unfold var at *
  nlinarith only [h,expect_nonneg (s:=univ) fun i _ => sq_nonneg ((root b : Fin n → ℝ) i)]

omit [NeZero n] in
lemma corr_eq : dot (root b) (gap b W) = 0.27542*(bed b W).l := by
  simp only [bed,Madrone.linear,Balsam.dot,gap]
  ring

def Bed.A (R : Bed) := 0.27542^2+2*0.27542*R.l+R.x

lemma wall_norm (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) :
    var (wall W) ≤ (bed b W).A := by
  have he (i : Fin n) : wall W i ^ 2 =
      root b i ^ 2 + 2*(root b i * gap b W i) + gap b W i ^ 2 := by unfold gap; ring
  unfold var Bed.A
  simp only [he,expect_add_distrib,←mul_expect]
  have hc : (𝔼 i, root b i * gap b W i) = 0.27542*(bed b W).l := corr_eq
  rw [hc,mul_assoc 2]
  refine add_le_add (add_le_add (root_norm hn b) le_rfl) ?_
  change _ ≤ band b W
  rw [band,Balsam.dot_self]

lemma root_weighted (hn : 12 ∣ n) {p q : ℝ} (hp : ∀ i : Fin n, 0 ≤ p+q*root b i)
    (u : Fin n → ℝ) :
    (p * plain n u + q * dot (root b) u)^2 ≤
      p*(p*squared n u+q*dot (root b) (sqv u)) := by
  have h := Arcade.jensen hp u
  simpa only [add_mul,mul_assoc,expect_add_distrib,←mul_expect,expect_const univ_nonempty,
    Aspen.root_zero hn,mul_zero,add_zero,plain,squared,Balsam.dot,sqv] using h

end
end Linnik2.Lotus

end

/- LotusGram -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Leaf.Gram (o : Leaf) (R : Bed) :=
  ∀ a b c d : ℝ, (a*o.m+b*o.V)^2 ≤
    a^2*o.V+2*a*b*o.H+b^2*o.K+c^2*0.27542^2+d^2*R.x+
      2*a*c*o.y₀+2*b*c*o.w₀+2*a*d*o.R+2*b*d*o.T+2*c*d*(0.27542*R.l)

lemma square_four (a p c d x y z : ℝ) :
    (a*x+p*x^2+c*y+d*z)^2 =
      a^2*x^2+2*a*p*x^3+p^2*x^4+c^2*y^2+d^2*z^2+
        2*a*c*(y*x)+2*p*c*(y*x^2)+2*a*d*(z*x)+2*p*d*(z*x^2)+2*c*d*(y*z) := by ring

variable [NeZero n]

lemma gram (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    (leaf b W u).Gram (bed b W) := by
  intro a p c d
  rw [leaf_R,leaf_T,←corr_eq]
  let F := fun i => a*u i+p*u i^2+c*root b i+d*gap b W i
  have he : (𝔼 i, F i) = a*plain n u+p*squared n u := by
    simp only [F,expect_add_distrib,←mul_expect,Aspen.root_zero hn,Aspen.gap_mean hn,
      mul_zero,add_zero,plain,squared]
  have h : (𝔼 i, F i)^2 ≤ 𝔼 i, F i^2 := by
    simpa only [one_mul,one_pow,expect_const univ_nonempty] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) F
  rw [he] at h
  refine h.trans ?_
  simp only [F,square_four,expect_add_distrib,←mul_expect,leaf,bed,band,←sq,
    Balsam.dot,sqv,squared]
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  exact
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (root_norm hn b) (sq_nonneg _)))

end
end Linnik2.Lotus

end

/- LotusMoments -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Moments (o : Leaf) : Prop where
  low : 0 ≤ o.K
  tail : o.K ≤ o.H
  mid : o.H ≤ o.V
  first : o.V^2 ≤ o.m*o.H
  second : (o.m-o.V)^2 ≤ (1-o.m)*(o.V-o.H)
  third : (o.V-o.H)^2 ≤ (o.m-o.V)*(o.H-o.K)

variable [NeZero n]

lemma moments (b : (ZMod 35)ˣ) (W : Point n) (hu : valid u) : Moments (leaf b W u) := by
  have h (i) : 0 ≤ u i-u i^2 := sub_nonneg.mpr
    (by nlinarith only [(hu.2 i).1,(hu.2 i).2])
  have e (i) : u i^2 * u i^2 = u i^4 := by ring
  have f (i) : u i^2 * u i = u i^3 := by ring
  have g (i) : u i * u i^2 = u i^3 := by ring
  simp only [leaf,plain,squared]
  refine ⟨expect_nonneg fun _ _ => by positivity,?_,?_,?_,?_,?_⟩
  · exact expect_le_expect fun i _ =>
      pow_le_pow_of_le_one (hu.2 i).1 (hu.2 i).2 (by decide)
  · exact expect_le_expect fun i _ =>
      pow_le_pow_of_le_one (hu.2 i).1 (hu.2 i).2 (by decide)
  · simpa only [g,←sq] using Arcade.jensen (fun i => (hu.2 i).1) u
  · simpa only [sub_mul,one_mul,g,←sq,expect_sub_distrib,expect_const univ_nonempty] using
      Arcade.jensen (fun i => sub_nonneg.mpr (hu.2 i).2) u
  simpa only [sub_mul,g,e,f,←sq,expect_sub_distrib] using Arcade.jensen h u

end
end Linnik2.Lotus

end

/- LotusExtra -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]

lemma extra_tail (hn : 12 ∣ n) (hu : valid u) :
    dot (gap b W) u^2 ≤ (1-plain n u)*(band b W-extra b W u) := by
  have h := Arcade.jensen (fun i => sub_nonneg.mpr (hu.2 i).2) (gap b W)
  simp only [sub_mul (1:ℝ) (u _),one_mul,expect_sub_distrib,expect_const univ_nonempty,Aspen.gap_mean hn,
    zero_sub,neg_sq] at h
  rw [Balsam.dot_symm,Balsam.dot,band,Balsam.dot_self,plain,extra]
  refine h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (sub_nonneg.mpr
    (Mulberry.mean_mem hu).2))
  exact expect_le_expect fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (show u i^2 ≤ u i by nlinarith only [(hu.2 i).1,(hu.2 i).2]) (sq_nonneg _)

lemma centre_dot (f u : Fin n → ℝ) :
    dot (centre u) (centre f) = dot f u-plain n u*plain n f := by
  rw [Balsam.dot_symm]
  simp only [Balsam.dot,centre,plain,sub_mul,mul_sub,expect_sub_distrib,←expect_mul,←mul_expect,
    expect_const univ_nonempty]
  ring

lemma extra_mid (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    (dot (gap b W) (sqv u)-plain n u*dot (gap b W) u)^2 ≤
      (squared n u-plain n u^2)*(extra b W u-dot (gap b W) u^2) := by
  let f := fun i => gap b W i*u i
  have h := expect_mul_sq_le_sq_mul_sq univ (centre u) (centre f)
  change dot (centre u) (centre f)^2 ≤ _ at h
  rw [centre_dot,Mulberry.centre_eq,Mulberry.centre_eq] at h
  simpa only [squared,plain,Balsam.dot,f,extra,sqv,mul_pow,mul_assoc,←sq] using h

end
end Linnik2.Lotus

end

/- LotusRules -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Between (x y : ℝ) := -0.398*x ≤ y ∧ y ≤ 0.441*x

lemma bet (b : (ZMod 35)ˣ) (hf : ∀ i, 0 ≤ f i) : Between (𝔼 i, f i) (dot (root b) f) := by
  rw [Between,mul_expect,mul_expect]
  exact ⟨expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (Aspen.range_root b i).1 (hf i),
    expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (Aspen.range_root b i).2 (hf i)⟩

structure Rules (R : Bed) (o : Leaf) : Prop where
  crown : Crown R o
  bounds : Bounds R o
  seq : Moments o
  gram : o.Gram R
  low : Between o.m o.y₀
  sq : Between o.V o.w₀
  rest : Between (o.m-o.V) (o.y₀-o.w₀)
  plus : (0.398*o.m+o.y₀)^2 ≤ 0.398*(0.398*o.V+o.w₀)
  minus : (0.441*o.m-o.y₀)^2 ≤ 0.441*(0.441*o.V-o.w₀)
  range : o.X ∈ Set.Icc (0:ℝ) R.x
  x₁ : o.R^2 ≤ o.X
  x₂ : o.R^2 ≤ (1-o.m)*(R.x-o.X)
  x₃ : o.T^2 ≤ o.V*o.X
  x₄ : o.T^2 ≤ (1-o.V)*(R.x-o.X)
  x₅ : (o.T-o.m*o.R)^2 ≤ o.S*(o.X-o.R^2)

variable [NeZero n]

theorem rules (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : fair u) :
    Rules (bed b W) (leaf b W u) := by
  have h := dvd_trans (by decide : 12 ∣ 2520) hn
  refine ⟨crown hn b W hu,bounds h b hW hu.1,moments b W hu.1,gram h b W u,
    bet b fun i => (hu.1.2 i).1,bet b fun _ => sq_nonneg _,?_,?_,?_,Aspen.extra_bound hu.1,
    ?_,?_,?_,?_,?_⟩
  · have hm (i) : 0 ≤ u i-u i^2 := sub_nonneg.mpr
      (by nlinarith only [(hu.1.2 i).1,(hu.1.2 i).2])
    simpa only [leaf,sqv,squared,plain,Balsam.dot,mul_sub,expect_sub_distrib] using bet b hm
  · have ha (i : Fin n) : 0 ≤ 0.398+1*root b i := by linarith only [(Aspen.range_root b i).1]
    simpa only [leaf,one_mul] using root_weighted h ha u
  · have ha (i : Fin n) : 0 ≤ 0.441+(-1)*root b i := by linarith only [(Aspen.range_root b i).2]
    simpa only [leaf,neg_one_mul,←sub_eq_add_neg] using root_weighted h ha u
  · rw [leaf_R];exact Aspen.extra_main b W u
  · rw [leaf_R];exact extra_tail h hu.1
  · rw [leaf_T];exact Aspen.extra_weight b W u
  · rw [leaf_T];exact Aspen.extra_reverse h hu.1
  rw [leaf_T,leaf_R];exact extra_mid b W u

end
end Linnik2.Lotus

end

/- LotusScale -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def eps : ℝ := 0.0000000001
def pad (x : ℝ) := √(x+eps)
def scale (x : ℝ) (f : I → ℝ) := fun i => f i / pad x

lemma eps_pos : 0 < eps := by norm_num [eps]
lemma pad_pos (hx : 0 ≤ x) : 0 < pad x := sqrt_pos.mpr (add_pos_of_nonneg_of_pos hx eps_pos)
lemma pad_sq (hx : 0 ≤ x) : pad x ^ 2 = x+eps :=
  sq_sqrt (add_nonneg hx eps_pos.le)

lemma norm_scaled {F : I → ℝ} (hf : var F ≤ x) : var (scale x F) ≤ 1 := by
  have hx := (show 0 ≤ var F from expect_nonneg fun _ _ => sq_nonneg _).trans hf
  simp only [var,scale,div_pow,←expect_div,pad_sq hx]
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hx eps_pos),one_mul]
  exact hf.trans (le_add_of_nonneg_right eps_pos.le)

omit [Fintype I] in
lemma mask_scale (σ : Equiv.Perm I) (f : I → ℝ) (r : ℝ) (i : I) :
    Tamarack.mask σ (fun j => f j / r) i = Tamarack.mask σ f i / r := by
  have h : (fun j => f j/r) = r⁻¹ • f := by ext j; simp [div_eq_inv_mul]
  rw [h,map_smul,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

omit [Fintype I] in
lemma triple_scale (σ : Equiv.Perm I) (f : (I × I) × I → ℝ) (x : ℝ) :
    triple σ (scale x f) = scale x (triple σ f) := by
  ext i
  simp only [scale,triple,pair,mask_scale]

lemma cube_scale (K : Balsam.C n) (f : Fin n → ℝ) (x : ℝ) :
    cube (scale x K) f = cube K f / pad x := by
  simp only [cube,scale,Balsam.dot,div_mul_eq_mul_div,←expect_div]

end
end Linnik2.Lotus

end

/- LotusAxis -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Wing Plane)
def rate (x : ℝ) := pad x*(√2)^3
def slow (o : Leaf) := (3/4)*o.J

structure Axis (b : (ZMod 35)ˣ) (W : Point n) (x : ℝ) (cost : Leaf → ℝ)
    (A : Plane 3 n) : Prop where
  head : ∀ u, valid u → rate x * A.base u = (leaf b W u).L
  extra : ∀ u, valid u → A.extra u = cost (leaf b W u)

lemma axis_head {A : Plane 3 n} {F : Wing n} (hx : 0 ≤ x) (K : Balsam.C n)
    (ha : F.Represents 3 (fun u => cube (scale x K) (centre u)) A) (hu : valid u) :
    rate x * A.base u = cube K (centre u) := by
  rw [rate,mul_assoc,(ha hu).1]
  change pad x * cube (scale x K) (centre u) = _
  rw [cube_scale,mul_div_cancel₀ _ (pad_pos hx).ne']

lemma raw_axis (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Axis b W (bed b W).C (fun _ => 0) A := by
  let K := Madrone.tri b W
  have h : var K ≤ (bed b W).C := (Balsam.dot_self K).symm.le
  obtain ⟨A,hA⟩ := Wing.raw_cube _ (norm_scaled h)
  refine ⟨A,fun u hu => axis_head (dot_nonneg _) K hA hu,?_⟩
  exact fun u hu => Wing.raw_extra hA hu

lemma smooth_axis (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Axis b W (bed b W).Q slow A := by
  let K := Madrone.tri b W
  let σ := finRotate n
  have h : var (triple σ K) ≤ (bed b W).Q := (Balsam.dot_self _).symm.le
  have ht := norm_scaled h
  rw [←triple_scale] at ht
  obtain ⟨A,hA⟩ := Wing.smoothed_cube σ _ ht
  refine ⟨A,fun u hu => axis_head (dot_nonneg _) K hA hu,?_⟩
  intro u hu
  rw [Wing.smooth_extra _ hA hu,slow,leaf_J]

end
end Linnik2.Lotus

end

/- LotusCube -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def trim (x : ℝ) := x-0.0000001
def Cone (x y E F S T X : ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    max 0 (a*trim E+b*trim F)^2 ≤ (1+eps)*(x+eps)*
      (a^2*(S+2*eps)^3 + b^2*(T+2*eps)^3 + 2*a*b*(X+y)^3)

lemma rate_sq (hx : 0 ≤ x) : rate x ^ 2 = 8*(x+eps) := by
  rw [rate,mul_pow,←pow_mul,mul_comm (3:ℕ),pow_mul,pad_sq hx,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma rate_pos (hx : 0 ≤ x) : 0 < rate x :=
  mul_pos (pad_pos hx) (by positivity)

lemma trim_le (hx : 0 ≤ x) (hr : x ≤ 800) (p : ℝ) :
    trim (rate x*p) ≤ rate x*(p-2*eps) := by
  have ht : rate x ≤ 100 := by
    apply (sq_le_sq₀ (rate_pos hx).le (by norm_num : (0:ℝ) ≤ 100)).mp
    rw [rate_sq hx,eps]; linarith only [hr]
  unfold trim eps
  linarith only [ht]

variable {E F S T X : ℝ}

lemma lift_cone (hx : 0 ≤ x) (hr : x ≤ 800) (hy : r ≤ y)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    max 0 (a*(E-2*eps)+b*(F-2*eps))^2 ≤ (1+eps)*
      (a^2*((S+2*eps)/2)^3+b^2*((T+2*eps)/2)^3+2*a*b*((X+r)/2)^3)) :
    Cone x y (rate x*E) (rate x*F) S T X := by
  intro a b ha hb
  have hp := (rate_pos hx).le
  have h₁ := max_le (mul_nonneg hp (le_max_left (0:ℝ) (a*(E-2*eps)+b*(F-2*eps))))
    (show a*trim (rate x*E)+b*trim (rate x*F) ≤
      rate x * max 0 (a*(E-2*eps)+b*(F-2*eps)) by
      refine (add_le_add (mul_le_mul_of_nonneg_left (trim_le hx hr E) ha)
        (mul_le_mul_of_nonneg_left (trim_le hx hr F) hb)).trans ?_
      rw [mul_left_comm a,mul_left_comm b,←mul_add]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
  refine (pow_le_pow_left₀ (le_max_left _ _) h₁ 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h a b ha hb) (sq_nonneg _)).trans ?_
  have h₂ : (X+r)^3 ≤ (X+y)^3 := by
    have h₃ := mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (sq_nonneg (2*X+r+y))
       (add_nonneg (sq_nonneg (X+r)) (sq_nonneg (X+y))))
    linarith only [h₃]
  rw [rate_sq hx]
  have he := eps_pos
  linarith only [mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (1+eps)*(x+eps)*(2*a*b) by positivity)]

end
end Linnik2.Lotus

end

/- LotusPair -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Plane)
variable {A : Plane 3 n} {cost : Leaf → ℝ}

def joint (x : ℝ) (c : Leaf → ℝ) (o o' : Leaf) (w : ℝ) :=
  Cone x (√(c o+eps)*√(c o'+eps)) o.L o'.L (o.S+c o) (o'.S+c o') w

lemma Axis.joint (ha : Axis b W x cost A) (hx : 0 ≤ x) (hr : x ≤ 800)
    (hu : valid u) (hv : valid v) (h : A.Price eps u v z) :
    Lotus.joint x cost (leaf b W u) (leaf b W v) z := by
  obtain ⟨r,hr',hh⟩ := h
  have he := (le_abs_self r).trans hr'
  rw [Plane.capacity,ha.extra _ hu,ha.extra _ hv] at he
  rw [Lotus.joint,←ha.head _ hu,←ha.head _ hv]
  apply lift_cone hx hr he
  simp only [Plane.diagFee,Plane.scale,ha.extra _ hu,ha.extra _ hv] at hh
  exact hh

structure Axes (b : (ZMod 35)ˣ) (W : Point n) (A B : Plane 3 n) : Prop where
  raw : Axis b W (bed b W).C (fun _ => 0) A
  smooth : Axis b W (bed b W).Q slow B

theorem axes (b : (ZMod 35)ˣ) (W : Point n) : ∃ A B, Axes b W A B := by
  obtain ⟨A,hA⟩ := raw_axis b W
  obtain ⟨B,hB⟩ := smooth_axis b W
  exact ⟨A,B,hA,hB⟩

structure CubicPair (R : Bed) (o o' : Leaf) (z : ℝ) : Prop where
  raw : Cone R.C eps o.L o'.L o.S o'.S z
  smooth : Cone R.Q (√(slow o+eps)*√(slow o'+eps)) o.L o'.L o.G o'.G z

lemma Axes.both {B : Plane 3 n} (h : Axes b W A B) (hR : (bed b W).Legal)
    (hu : valid u) (hv : valid v) (ha : A.Price eps u v z) (hb : B.Price eps u v z) :
    CubicPair (bed b W) (leaf b W u) (leaf b W v) z := by
  have hC : (bed b W).C ≤ 800 := by
    linarith only [hR.inner.high,hR.sum,hR.q,sq_nonneg ((bed b W).B),sq_nonneg ((bed b W).P)]
  have hQ : (bed b W).Q ≤ 800 := by
    linarith only [hR.inner.high,hR.sum,hR.c,sq_nonneg ((bed b W).B),sq_nonneg ((bed b W).P)]
  refine ⟨?_,h.smooth.joint hR.q hQ hu hv hb⟩
  simpa only [joint,zero_add,add_zero,Real.mul_self_sqrt eps_pos.le] using
    h.raw.joint hR.c hC hu hv ha

end
end Linnik2.Lotus

end

/- LotusGauge -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]
open Mulberry (Gauge)

lemma A_nonneg (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) : 0 ≤ (bed b W).A :=
  (show 0 ≤ var (wall W) from expect_nonneg fun _ _ => sq_nonneg _).trans
    (wall_norm hn b W)

def gauge (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) : Gauge where
  field := Aspen.supply (scale (bed b W).A (wall W))
  unit d _ := by
    by_cases h : n = d
    · subst d
      rw [Aspen.supply_self]
      exact norm_scaled (wall_norm hn b W)
    simp [Aspen.supply,h]

lemma gauge_cov (hn : 12 ∣ n) :
    (gauge hn b W).cov u = (leaf b W u).y/pad (bed b W).A := by
  simp only [Gauge.cov,gauge,Aspen.supply_self,scale,div_mul_eq_mul_div,←expect_div,
    centre,mul_sub,expect_sub_distrib,←expect_mul,Aspen.wall_zero,zero_mul,zero_div,sub_zero,leaf,tilt]

omit [NeZero n] in
lemma gauge_rim (hn : 12 ∣ n) :
    (gauge hn b W).rim u = let o := leaf b W u
      √(o.m^2-o.V^2-((o.m*o.w-o.V*o.y)/pad (bed b W).A)^2/o.m) := by
  simp only [Gauge.rim,radius,rawGap,gauge,Aspen.supply_self,scale,div_mul_eq_mul_div,
    ←expect_div,leaf,tilt,sqv,squared,plain,one_pow,one_mul,←sub_div,mul_div_assoc']

lemma gauge_diag (hn : 12 ∣ n) :
    (gauge hn b W).diag eps u =
      (leaf b W u).S-((leaf b W u).y/pad (bed b W).A)^2+11*eps := by
  rw [Gauge.diag,gauge_cov]
  rfl

end
end Linnik2.Lotus

end

/- LotusProject -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable {S T U H : ℝ}

lemma bilateral (hS : 0 ≤ S) (hT : 0 ≤ T) (h : |z| ≤ √S*√T) (a b : ℝ) :
    0 ≤ a^2*S + 2*a*b*z + b^2*T := by
  have he : -(2*a*b*z) ≤ 2* |a| * |b| *(√S*√T) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hq := sq_nonneg (|a| *√S-|b| *√T)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt hS,sq_sqrt hT] at hq
  linarith only [he,hq]

def Projection (S T X U H D : ℝ) :=
  ∀ a b : ℝ, (a*U+b*H)^2 ≤ D*(a^2*(S+11*eps)+2*a*b*X+b^2*(T+11*eps))

lemma project (hx : 0 ≤ x)
    (h₁ : 0 ≤ S-(U/pad x)^2+11*eps) (h₂ : 0 ≤ T-(H/pad x)^2+11*eps)
    (h : |z-U/pad x*(H/pad x)| ≤
      √(S-(U/pad x)^2+11*eps)*√(T-(H/pad x)^2+11*eps)) :
    Projection S T z U H (x+eps) := by
  intro a b
  have ht := bilateral h₁ h₂ h a b
  have he : ((a*U+b*H)/pad x)^2 ≤ a^2*(S+11*eps)+2*a*b*z+b^2*(T+11*eps) := by
    simp only [add_div,mul_div_assoc] at *
    linarith only [ht]
  rw [div_pow,pad_sq hx,div_le_iff₀ (add_pos_of_nonneg_of_pos hx eps_pos),mul_comm _ (x+eps)] at he
  exact he

open Mulberry (Gauge)
variable [NeZero n]

lemma projected (hn : 12 ∣ n) (hu : valid u) (hv : valid v)
    (h : -Balsam.depth (gauge hn b W) eps u v ≤ z ∧
          z ≤ Balsam.ceiling (gauge hn b W) eps u v) :
    Projection (leaf b W u).S (leaf b W v).S z (leaf b W u).y (leaf b W v).y
      ((bed b W).A+eps) := by
  have h₁ := (Gauge.diag_pos (gauge hn b W) eps_pos hu).le
  have h₂ := (Gauge.diag_pos (gauge hn b W) eps_pos hv).le
  have lo := (neg_le_neg (min_le_right _ _)).trans h.1
  have hi := h.2.trans (min_le_right _ _)
  simp only [Balsam.tube,gauge_cov,gauge_diag] at h₁ h₂ lo hi
  exact project (A_nonneg hn b W) h₁ h₂ (abs_le.mpr
    ⟨by linarith only [lo],by linarith only [hi]⟩)

end
end Linnik2.Lotus

end

/- LotusArc -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Leaf.Arc (o : Leaf) (x r : ℝ) :=
  r^2 ≤ o.m^2-o.V^2 ∧
    (o.m*o.w-o.V*o.y)^2 ≤ (x+eps)*o.m*(o.m^2-o.V^2-r^2)

lemma arc_bound {c : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hv : 0 ≤ V) (hV : V ≤ m)
    (h : c^2 ≤ (x+eps)*m*(m^2-V^2))
    (hrn : 0 ≤ r) (hr : r ≤ √(m^2-V^2-(c/pad x)^2/m)) :
    r^2 ≤ m^2-V^2 ∧ c^2 ≤ (x+eps)*m*(m^2-V^2-r^2) := by
  have h₀ : 0 < x+eps := add_pos_of_nonneg_of_pos hx eps_pos
  have h₁ : 0 ≤ m^2-V^2 := sub_nonneg.mpr (pow_le_pow_left₀ hv hV 2)
  rcases hm.eq_or_lt with hm|hm
  · rw [←hm,div_zero,sub_zero] at hr
    have hr' := hr.trans (le_of_eq (sqrt_eq_zero_of_nonpos (by linarith [sq_nonneg V])))
    rw [le_antisymm hr' hrn]
    simpa only [sq,zero_mul,sub_zero] using And.intro h₁ h
  rw [div_pow,pad_sq hx,div_div] at hr
  have hp := mul_pos h₀ hm
  have hd : 0 ≤ m^2-V^2-c^2/((x+eps)*m) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hp,mul_comm]
    exact h
  have hq := (le_sqrt (by assumption : 0 ≤ r) hd).mp hr
  refine ⟨hq.trans (sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)),?_⟩
  rw [mul_comm,←div_le_iff₀ hp]
  linarith only [hq]

variable [NeZero n]

lemma arc_real (hn : 12 ∣ n) (hu : valid u) (hr : 0 ≤ r)
    (ht : r ≤ (gauge hn b W).rim u) :
    (leaf b W u).Arc (bed b W).A r := by
  have hm := (Mulberry.mean_mem hu).1
  have hv : squared n u ≤ plain n u := expect_le_expect fun i _ =>
    (show u i^2 ≤ u i by nlinarith only [(hu.2 i).1,(hu.2 i).2])
  have ht' := (moments b W hu).mid.trans hv
  rw [gauge_rim] at ht
  refine arc_bound (A_nonneg hn b W) hm (expect_nonneg fun _ _ => sq_nonneg _) hv ?_ hr ht
  have ha := A_nonneg hn b W
  have h₀ : 0 < (bed b W).A+eps := add_pos_of_nonneg_of_pos ha eps_pos
  have hw : var (wall W) ≤ pad (bed b W).A ^ 2 := by
    rw [pad_sq ha]
    exact (wall_norm hn b W).trans (le_add_of_nonneg_right eps_pos.le)
  have hh := Finch.Gannet.Canopy.residual (wall W) hu.2 hw
  rw [pad_sq ha] at hh
  change (plain n u * tilt W (sqv u) - squared n u * tilt W u)^2 ≤
    ((bed b W).A+eps)*(plain n u^2*(leaf b W u).H-plain n u*squared n u^2) at hh
  simp only [leaf] at hh ht' ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left ht' (mul_nonneg h₀.le (sq_nonneg (plain n u)))]

end
end Linnik2.Lotus

end

/- LotusJoint -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Session Plane)
structure Close (R : Bed) (o o' : Leaf) (z : ℝ) : Prop where
  bottom : -(1-o.m)*(1-o'.m)-2*eps ≤ z
  upper : ∃ r : ℝ, 0 ≤ r ∧ o.m*o'.m+z-4*eps ≤ r ∧ o.Arc R.A r ∧ o'.Arc R.A r
  proj : Projection o.S o'.S z o.y o'.y (R.A+eps)
  cube : CubicPair R o o' z

variable [NeZero n]
lemma close (hn : 12 ∣ n) (hR : (bed b W).Legal) {A B : Plane 2 n} {C D : Plane 3 n}
    (hp : Axes b W C D) (hu : valid u) (hv : valid v)
    (h : Session (gauge hn b W) A B C D eps u v) :
    ∃ z : ℝ, Close (bed b W) (leaf b W u) (leaf b W v) z := by
  obtain ⟨z,hz,_,_,_,hc,hd⟩ := h
  refine ⟨z,?_,?_,projected hn hu hv hz,hp.both hR hu hv hc hd⟩
  · have hlo := (neg_le_neg (min_le_left _ _)).trans hz.1
    simp only [leaf]
    linarith only [hlo]
  have h₁ := hz.2.trans (min_le_left _ _)
  let r := max 0 (plain n u*plain n v+z-4*eps)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,le_max_right _ _,arc_real hn hu hr ?_,arc_real hn hv hr ?_⟩
  · refine max_le (by exact sqrt_nonneg _) ?_
    linarith only [h₁,min_le_left ((gauge hn b W).rim u) ((gauge hn b W).rim v)]
  refine max_le (by exact sqrt_nonneg _) ?_
  linarith only [h₁,min_le_right ((gauge hn b W).rim u) ((gauge hn b W).rim v)]

omit [NeZero n] in
lemma paired {F : OfferAt n} (hu : fair u) (hv : fair v) (h : F.MayPair u v) :
    pairwise F.sigma u v := by
  by_contra hh
  apply h.1
  exact Or.inl (Or.inl (Or.inl (Or.inl
    ⟨⟨hu.2.2.1.1,hu.2.2.1.2.1⟩,⟨hv.2.2.1.1,hv.2.2.1.2.1⟩,hh⟩)))

end
end Linnik2.Lotus

end

/- LotusMix -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Mix where
  α : ℝ
  μ : ℝ
  root : 0 ≤ α
  wall : 0 ≤ μ
  total : μ+0.398*α ≤ 1

def Mix.value (M : Mix) (v : Leaf) (z : ℝ) := v.V + M.μ*(z-v.V) + M.α*v.w₀

def Mix.fill (M : Mix) (b : (ZMod 35)ˣ) (W : Point n) (k : ℝ) :=
  fun i => (1-M.μ)+M.μ*Aspen.density b W k i+M.α*Madrone.root b i

variable [NeZero n]
open Aspen (PDF)

lemma Mix.pdf (M : Mix) (b : (ZMod 35)ˣ) (W : Point n) (hn : 12 ∣ n) (hk : 0.398 < x) :
    PDF (M.fill b W x) := by
  have h := Aspen.corrected b W hk
  constructor
  · intro i
    unfold fill
    linarith only [M.total,mul_nonneg M.wall (h.nn i),
      mul_le_mul_of_nonneg_left (Aspen.range_root b i).1 M.root]
  simp only [fill,expect_add_distrib,←mul_expect,expect_const univ_nonempty,h.sum,
    Aspen.root_zero hn,mul_zero,mul_one,add_zero,sub_add_cancel]

def Z (R : Bed) (o : Leaf) (k : ℝ) :=
  (k*o.V+o.w+Aspen.pad k*o.X)/(k+Aspen.pad k*R.x)

lemma Mix.read (M : Mix) (hn : 12 ∣ n) (hk : 0.398 < x) :
    selected (M.pdf b W hn hk).law n u =
      M.value (leaf b W u) (Z (bed b W) (leaf b W u) x) := by
  have h : Z (bed b W) (leaf b W u) x = selected (Aspen.corrected b W hk).law n u :=
    (Aspen.evaluate b W hk u).symm
  rw [value,h,PDF.score,PDF.score]
  simp only [fill,add_mul,mul_assoc,expect_add_distrib,←mul_expect,leaf,squared,Balsam.dot,sqv]
  ring

end
end Linnik2.Lotus

end

/- LotusPrice -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {p q m V J : ℝ}

structure Price where
  p : ℝ
  β : ℝ
  γ : ℝ
  k : ℝ
  pos : 0 < p
  slope : 0 ≤ β
  floor : 0 ≤ γ
  safe : 0.398 < k
  rho : Mix
  tax : Mix

def Price.z (F : Price) (R : Bed) (o : Leaf) := F.rho.value o (Z R o F.k)
def Price.taxed (F : Price) (R : Bed) (o : Leaf) := F.tax.value o (Z R o F.k)
def Price.due (F : Price) (R : Bed) (o : Leaf) :=
  o.Y - F.β*(1.18*F.taxed R o-(F.taxed R o)^2) - F.γ

def Leaf.orbit (o : Leaf) := o.m+0.4*o.V+0.15*o.J

structure Couple (R : Bed) (o o' : Leaf) (k : ℝ) : Prop where
  means : o.m+o'.m ≤ 1.350733
  motion : o.orbit+o'.orbit ≤ 1.670305
  twice : o.m+2*o.V+(o'.m+2*o'.V) ≤ 3.198811
  weight : o.V+o'.V ≤ 1.000001
  selected : Z R o k + Z R o' k ≤ 1.000001
  shared : ∃ r : ℝ, Close R o o' r

structure Price.Pass (F : Price) (R : Bed) : Prop where
  cost : 2.2043*F.p+1.27101*F.β+4.09754*F.γ ≤ R.budget
  cap : ∀ o, Rules R o → F.due R o ≤ F.p
  test : ∀ o o', Rules R o → Rules R o' → Couple R o o' F.k →
    ∀ r ∈ Set.Ico (0:ℝ) F.p,
      F.due R o < F.p-(1-F.z R o)*r ∨ F.due R o' ≤ F.z R o'*r

open Balsam (Plane)
variable [NeZero n] {A B : Plane 3 n}

def Price.offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 3 n) : OfferAt n where
  rho := (F.rho.pdf b W hn F.safe).law
  tax := (F.tax.pdf b W hn F.safe).law
  sigma := (Aspen.corrected b W F.safe).law
  field := gauge hn b W |>.field
  width := fun _ => 1
  gauge := gauge hn b W
  second := Balsam.empty 2 n
  smooth := Balsam.empty 2 n
  raw := A
  filtered := B
  p := F.p/gain
  β := F.β/gain
  γ := F.γ/gain
  pos := div_pos F.pos Larch.gain_pos
  slope := div_nonneg F.slope Larch.gain_pos.le
  floor := div_nonneg F.floor Larch.gain_pos.le

lemma Price.debit (F : Price) (hn : 12 ∣ n) :
    Aspen.debit W (F.offer hn b W A B) u = F.due (bed b W) (leaf b W u) := by
  simp only [Aspen.debit,offer,due,trimmed,taxed,mul_div_cancel₀ _ Larch.gain_pos.ne']
  rw [Mix.read F.tax hn F.safe]
  rfl

lemma Price.score (F : Price) (hn : 12 ∣ n) :
    (F.offer hn b W A B).z u = F.z (bed b W) (leaf b W u) := F.rho.read hn F.safe

end
end Linnik2.Lotus

end

/- LotusResult -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Plane)
variable [NeZero n] {F : Price} {A B : Plane 3 n}

lemma couple (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W A B)
    (hu : fair u) (hv : fair v) (h : (F.offer hn b W A B).MayPair u v) :
    Couple (bed b W) (leaf b W u) (leaf b W v) F.k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := paired hu hv h
  refine ⟨h₁,h₂,h₃,h₄,?_,close hn hR hp hu.1 hv.1 h.2⟩
  change selected (Aspen.corrected b W F.safe).law n u +
    selected (Aspen.corrected b W F.safe).law n v ≤ _ at h₅
  rw [Aspen.evaluate b W F.safe u,Aspen.evaluate b W F.safe v] at h₅
  exact h₅

lemma Price.Pass.terms (hn : 2520 ∣ n) (hk : 12 ∣ n) (hW : Regular W)
    (hp : Axes b W A B) (hR : (bed b W).Legal) (h : F.Pass (bed b W)) :
    Aspen.Terms W (F.offer hk b W A B) := by
  have he : gain*(F.offer hk b W A B).p = F.p := mul_div_cancel₀ _ Larch.gain_pos.ne'
  constructor
  · intro u hu
    rw [F.debit,he]
    exact h.cap _ (rules hn b hW hu)
  intro u v hu hv huv r hr
  rw [he] at hr
  rw [F.debit,F.debit,he,F.score,F.score]
  exact h.test _ _ (rules hn b hW hu) (rules hn b hW hv) (couple hk hR hp hu hv huv) r hr

lemma Price.Pass.valid (hn : 2520 ∣ n) (hW : Regular W)
    (hR : (bed b W).Legal) (h : F.Pass (bed b W)) :
    ValidPrice W (amount b W / gain) := by
  obtain ⟨A,B,hp⟩ := axes b W
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  apply (h.terms hn hk hW hp hR).valid
  rw [←bed_budget hk]
  refine le_trans ?_ h.cost
  rw [OfferAt.quote]
  simp only [Price.offer,mul_add,←mul_assoc,mul_div_cancel₀ _ Larch.gain_pos.ne']
  exact le_of_eq (by ring)

def Criterion := ∀ R : Bed, R.Legal → ∃ F : Price, F.Pass R

theorem Criterion.schedule (h : Criterion) : Madrone.Schedule := by
  apply Aspen.Middle.schedule
  intro n _ hn b W hW hb
  obtain ⟨_,hf⟩ := h _ (lawful hb)
  exact hf.valid hn hW (lawful hb)

end
end Linnik2.Lotus

end

/- LupinFloor -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
variable {R : Bed} {o : Leaf}

lemma floor_mix {S J C : ℝ} (hs : 0 ≤ S) (hj : 0 ≤ J) (hr : J ≤ 4*S)
    (hc : 0 ≤ C) (hf : C ≤ 0.0966*(S+3/4*J)*√(S+3/4*J)) :
    Plum.Rule (-0.19*S) C S J := by
  have h₀ : 0 ≤ S+3/4*J := by positivity
  have h₁ : C^2 ≤ 0.0966^2*(S+3/4*J)^3 := by
    refine (pow_le_pow_left₀ hc hf 2).trans_eq ?_
    rw [mul_pow,sq_sqrt h₀]
    ring
  have h₂ : (S+3/4*J)^3 ≤ S*(S+2*J)^2 := by
    linarith only [mul_nonneg (sq_nonneg S) hj,mul_nonneg hs (sq_nonneg J),
      mul_le_mul_of_nonneg_right hr (sq_nonneg J)]
  refine ⟨⟨0.0966^2*S,by positivity,?_,?_,?_,?_,?_⟩⟩
  · rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  all_goals linarith only [hs,hj]

lemma floor_cotton {S J y : ℝ} (hs : 0 ≤ S) (hj : 0 ≤ J) (hr : J ≤ 4*S)
    (hy : y^2 ≤ 0.19084^2*J) :
    Cotton.Trade (-0.19*S) y J := by
  constructor <;> linarith only [hy,hr,hs,hj]

lemma Crown.floor (h : Crown R o) :
    Cotton.Trade (max o.B (-0.19*o.S)) o.y₀ o.J ∧
    Plum.Rule (max o.B (-0.19*o.S)) o.C o.S o.J ∧
    max o.B (-0.19*o.S) ≤ min (0.15*o.S) (0.0682*o.J) := by
  rcases le_total (-0.19*o.S) o.B with hB|hB
  · rw [max_eq_left hB]
    exact ⟨h.both,h.mix,h.second⟩
  rw [max_eq_right hB]
  have hs : 0 ≤ o.S := h.profile.range.2.1.1
  have hj := h.profile.nonneg
  exact ⟨floor_cotton hs hj h.profile.variance (le_min_iff.mp h.first).1,
    floor_mix hs hj h.profile.variance h.abs h.filtered,
    le_min (by linarith only [hs]) (by linarith only [hs,hj])⟩

end
end Linnik2.Lotus

end

/- LupinRate -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
variable {R : Bed}

def high (R : Bed) :=
  0.11238+0.012*R.l+0.018*R.x+0.111*R.delta-0.428*R.U+0.12*R.delta^2

def low (R : Bed) :=
  0.064+0.012*R.l+0.045*R.x+0.058*R.delta+0.106*R.U+0.071*R.delta^2

def rebate (R : Bed) :=
  0.00024+0.003*R.x+0.00018*R.delta+0.01*R.U+0.002*R.delta^2

def rate (R : Bed) := max (high R) (low R)
def slope (R : Bed) := (R.budget-2.2043*rate R-4.09754*rebate R)/1.27101
def Core (R : Bed) : Prop := R.U+0.073*R.x+0.08*R.delta^2-0.024*R.l ≤ 0.022

lemma base_le (h : R.Legal) : 0.8148*R.D ≤ R.budget := by
  unfold Bed.budget Aspen.budget
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg (R.l+0.042/0.53125),
    sq_nonneg (R.D-1+0.00181/1.375)]

lemma positive (h : R.Legal) : 0 < rate R := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold low
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg (R.l+0.012/0.09),
    sq_nonneg (R.delta+0.058/0.142)]

lemma floor_nn (h : R.Legal) : 0 ≤ rebate R := by
  unfold rebate
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.delta+0.045)]

lemma slope_nn (h : R.Legal) : 0 ≤ slope R := by
  unfold slope rate Bed.budget Aspen.budget
  refine div_nonneg ?_ (by norm_num)
  rcases le_total (low R) (high R) with h₁|h₁
  · rw [max_eq_left h₁]
    unfold rebate high Bed.delta
    linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
      sq_nonneg (R.l+0.05),sq_nonneg (R.D-1+0.7)]
  rw [max_eq_right h₁]
  unfold rebate low Bed.delta
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
    sq_nonneg (R.l+0.06),sq_nonneg (R.D-1+0.7)]

lemma bill (R : Bed) : 2.2043*rate R+1.27101*slope R+4.09754*rebate R = R.budget := by
  unfold slope
  ring

end Lupin

end
end Linnik2.Lotus

end

/- LupinZones -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
variable {R : Bed}

lemma core_range (h : R.Legal) (hc : Core R) :
    R.U ≤ 0.024 ∧ R.x ≤ 0.56 ∧ -0.55 ≤ R.delta ∧ R.delta ≤ 0.55 ∧ low R ≤ high R := by
  have hx := h.inner.corr
  have hu := h.inner.charge
  have hl := sq_nonneg (R.l-0.024/0.146)
  have hd := sq_nonneg R.delta
  unfold Core at hc
  have h₁ : R.U+0.08*R.delta^2 ≤ 0.024 := by
    linarith only [hc,hx,hl]
  refine ⟨by linarith only [h₁,hd],?_,?_,?_,?_⟩
  · linarith only [hc,hx,hu,hd,sq_nonneg (R.l-0.74)]
  · linarith only [h₁,hu,sq_nonneg (R.delta+0.55)]
  · linarith only [h₁,hu,sq_nonneg (R.delta-0.55)]
  unfold low high
  linarith only [hc,hx,hu,hd,sq_nonneg (R.delta+0.3),
    sq_nonneg (R.l-0.55),sq_nonneg R.l]

def intensity (R : Bed) : ℝ := by
  classical
  exact if Core R then 0.73 else 0.235

lemma intensity_core (hc : Core R) : intensity R = 0.73 := ite_eq_left hc
lemma intensity_rest (hc : ¬Core R) : intensity R = 0.235 := ite_eq_right hc

def tariff (h : R.Legal) : Price where
  p := rate R
  β := slope R
  γ := rebate R
  k := 1.1
  pos := positive h
  slope := slope_nn h
  floor := floor_nn h
  safe := by norm_num
  rho := ⟨0,0,le_rfl,le_rfl,by norm_num⟩
  tax := ⟨intensity R,0,by unfold intensity; split <;> norm_num,le_rfl,
    by unfold intensity; split <;> norm_num⟩

def duty (R : Bed) (o : Leaf) :=
  o.Y - slope R*(1.18-(o.V+intensity R*o.w₀))*(o.V+intensity R*o.w₀) - rebate R

lemma debit (h : R.Legal) (o : Leaf) : (tariff h).due R o = duty R o := by
  simp only [Price.due,Price.taxed,Mix.value,tariff,zero_mul,add_zero,duty]
  ring

lemma score (h : R.Legal) (o : Leaf) : (tariff h).z R o = o.V := by
  simp only [Price.z,Mix.value,tariff,zero_mul,add_zero]

end Lupin

end
end Linnik2.Lotus

end
