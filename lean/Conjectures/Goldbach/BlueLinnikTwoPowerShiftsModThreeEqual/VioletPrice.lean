import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletReduction
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletSchedule
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletIdentities
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletMatrices
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletEnergy
-- SPDX-License-Identifier: Apache-2.0

/- Yforms -/
section
/- LarchFormGrid -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Linnik2.Violet (gain total window firstMarginal port_eq)
open Briar (gather p1 p2 p3)
open Briar.Violet (mass value port fullGrid)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

def second (W : Grid4 n) (i j : Fin n) := gain * (𝔼 k, 𝔼 l, corner2 W i j k l)
def third (W : Grid4 n) (i j k : Fin n) := gain * ((2/3)*(𝔼 l, corner3 W i j k l))

def bin (W : Grid4 n) (f : Fin n → ℝ) :=
  𝔼 i, 𝔼 j, second W i j * f i * f j

def tri (W : Grid4 n) (f : Fin n → ℝ) :=
  𝔼 i, 𝔼 j, 𝔼 k, third W i j k * f i * f j * f k

end
end Linnik2.Larch.Violet
end
/- LarchFormQuad -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Linnik2.Violet (gain total window firstMarginal port_eq)
open Briar (gather p1 p2 p3)
open Briar.Violet (mass value port fullGrid)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

lemma bin_eq (W : Grid4 n) (f : Fin n → ℝ) :
    bin W f = gain * (avg4 (fun i j k l => f i * f j * W i j k l) +
      avg4 (fun i j k l => f k * f l * W i j k l) +
      4 * avg4 (fun i j k l => f i * f k * W i j k l)) := by
  have a := Caper.reflect_avg (fun i j k l => f k*f l*W i j k l)
  have b := swap23 (fun i j k l => f i*f k*W i j k l)
  have x := (turn (fun i j k l => f i*f k*W i j k l))
  have y : avg4 (fun i j k l => f i*f j*W j k i l) =
      avg4 (fun i j k l => f i*f k*W i j k l) := by
    rw [←x]
    simp only [mul_comm (f _) (f _)]
  have e : bin W f = gain * (avg4 (fun i j k l => f i*f j*corner2 W i j k l)) := by
    simp only [bin,avg4,second,mul_expect,expect_mul]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [e]
  refine congrArg (gain * ·) ?_
  simp only [avg4,corner2,mul_add,mul_left_comm (_*_) (2:ℝ),expect_add_distrib,←mul_expect] at *
  linarith only [a,b,y]

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma second_eq (f : Fin n → ℝ) :
    gain * (6*p2 n h b (fullGrid n h) f) = bin (window b) f := by
  rw [←Briar.Violet.second_mean]
  simp only [gather,Heron.Pack.two,Briar.Violet.value_div,Briar.Violet.value_add]
  rw [Briar.Violet.value_left n h b (fun i _ _ l => f i*f l),
    Briar.Violet.value_left n h b (fun i _ k _ => f i*f k),
    Briar.Violet.value_right n h b (fun i _ k _ => f i*f k)]
  rw [bin_eq]
  simp only [value,Linnik2.Violet.port_eq,avg4]
  ring


end
end Linnik2.Larch.Violet
end
/- LarchFormTri -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Linnik2.Violet (gain total window firstMarginal port_eq)
open Briar (gather p1 p2 p3)
open Briar.Violet (mass value port fullGrid)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

lemma tri_eq (W : Grid4 n) (f : Fin n → ℝ) :
    tri W f = gain * (2*avg4 (fun i j k l => f i*f j*f k*W i j k l)
      + 2*avg4 (fun i j k l => f i*f k*f l*W i j k l)) := by
  let P := fun i j k l => f i*f j*f k*turn3 W i j k l
  have e : tri W f = gain * ((2/3)*(avg4 P + avg4 (fun i j k l => P j k i l) +
      avg4 (fun i j k l => P k i j l))) := by
    simp only [tri,avg4,third,corner3,P,mul_expect,expect_mul,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [e,turn P,turn' P]
  have ht : avg4 P = avg4 (fun i j k l => f i*f j*f k*W i j k l) +
      avg4 (fun i j k l => f i*f k*f l*W i j k l) := by
    rw [←Caper.reflect_avg (fun i j k l => f i*f k*f l*W i j k l)]
    simp only [P,avg4,turn3,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [ht]
  ring

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
lemma third_eq (f : Fin n → ℝ) :
    gain * (4*p3 n h b (fullGrid n h) f) = tri (window b) f := by
  rw [←Briar.Violet.third_mean]
  simp only [gather,Heron.Pack.three,Briar.Violet.value_div,Briar.Violet.value_add]
  rw [Briar.Violet.value_left n h b (fun i _ k l => f i*f k*f l),
    Briar.Violet.value_right n h b (fun i j k _ => f i*f j*f k)]
  rw [tri_eq]
  simp only [value,Linnik2.Violet.port_eq,avg4]
  ring


end
end Linnik2.Larch.Violet
end
end

/- Yweights -/
section
/- MadroneAtom -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost slice)
open Heron (Pack)

def panel (c : ℝ) := (c*gain) • (priced W - priced (window b))

lemma panel_eq (c : ℝ) (A : Point n) :
    panel b W c A = c*gain*residual b W A := rfl

end
end Linnik2.Madrone.Violet
end
/- MadroneSample -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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

lemma basic : gain * cost W (probe0 n) = base W := by
  have h : probe0 n = 1 := by
    funext i j k l
    norm_num [probe0,sym,tensor]
  rw [h,plain_cost,base]

lemma keyed : Regular (window (n:=n) b) :=
  ⟨Linnik2.Violet.window_nn b,Linnik2.Violet.window_left b,Linnik2.Violet.window_right b⟩

variable {W} (hW : Regular W)
include hW

end
end Linnik2.Madrone.Violet
end
/- MadroneWall -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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

lemma wall_cost (i : Fin n) :
    4 * gain * cost W (probe1 i) = wall W i := by
  rw [probe1,mul_comm 4,mul_assoc,first_cost,sample,Caper.star_total,wall,base]
  ring

lemma level [NeZero n] (hn : 12 ∣ n) (i : Fin n) :
    wall (window b) i = root b i := by
  change gain * Caper.star (window b) i - 4 * Linnik2.Violet.total n b = _
  rw [Linnik2.Violet.star35 hn,Linnik2.Violet.total35 hn,root]
  ring


end
end Linnik2.Madrone.Violet
end
/- MadroneWeights -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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

open Balsam (dot)

def bin : Balsam.Q n := fun p => panel b W 6 (probe2 p.1 p.2)
def tri : Balsam.C n := fun p => panel b W 4 (probe3 p.1.1 p.1.2 p.2)
def gap : Row n := fun i => wall W i - root b i

lemma pair_eq (i j : Fin n) :
    Tamarack.pair σ (bin b W) (i,j) = 6*gain*residual b W (soft2 σ i j) :=
  (Locust.soft_two σ (panel b W 6) i j).symm

lemma triple_eq (i j k : Fin n) :
    Tamarack.triple σ (tri b W) ((i,j),k) = 4*gain*residual b W (soft3 σ i j k) :=
  (Locust.soft_three σ (panel b W 4) i j k).symm

variable [NeZero n]
lemma zero_eq (hn : 12 ∣ n) : base W - 1 = gain * residual b W (probe0 n) := by
  rw [residual,mul_sub,basic,basic]
  exact congrArg (base W - ·) (Linnik2.Violet.total35 hn b).symm

lemma gap_eq (hn : 12 ∣ n) (i : Fin n) :
    gap b W i = 4*gain*residual b W (probe1 i) := by
  rw [residual,mul_sub,wall_cost,wall_cost,level b hn]
  rfl


end
end Linnik2.Madrone.Violet
end
/- MadroneCharge -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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
open Balsam (dot dot_self dot_nonneg)
open Tamarack (pair triple)
variable [NeZero n]

def restCost := highCost (finRotate n) (bin b W) (tri b W)

lemma squared (hn : 12 ∣ n) :
    square b W = (352*(base W-1)^2 + 136*dot (gap b W) (gap b W))/512 + restCost b W := by
  simp only [square,scaled,restCost,highCost,dot_self,←univ_product_univ,expect_product,
    pair_eq,triple_eq,zero_eq b W hn,gap_eq b W hn,bin,tri,panel_eq,mul_pow,←mul_expect]
  ring

omit [NeZero n] in
lemma rest_nn : 0 ≤ restCost b W := by
  simp only [restCost,highCost,dot_self]
  positivity


end
end Linnik2.Madrone.Violet
end
end

/- Yrecipe -/
section
/- MadronePieces -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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

def tilt (f : Row n) := 𝔼 i, wall W i * f i
def two (f : Row n) := gain * (6 * cost W (Redwood.slice f Pack.two))
def three (f : Row n) := gain * (4 * cost W (Redwood.slice f Pack.three))

lemma two_old (f : Row n) : two (window b) f = Larch.Violet.bin (window b) f := by
  have h : Nat.Coprime 3 35 := by decide
  rw [two,Redwood.Violet.cost_eq h,←Larch.Violet.second_eq h,←Briar.Violet.second_mean]
  rfl

lemma three_old (f : Row n) : three (window b) f = Larch.Violet.tri (window b) f := by
  have h : Nat.Coprime 3 35 := by decide
  rw [three,Redwood.Violet.cost_eq h,←Larch.Violet.third_eq h,←Briar.Violet.third_mean]
  rfl

variable {W}
lemma two_eq (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    two W f = Larch.Violet.bin (window b) f + Balsam.quad (bin b W) f := by
  unfold bin
  rw [evaluate2 (panel b W 6) hf,panel_eq,residual,at_two hW,at_two (keyed b),←two_old,two,two]
  ring

lemma three_eq (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    three W f = Larch.Violet.tri (window b) f + Balsam.cube (tri b W) f := by
  unfold tri
  rw [evaluate3 (panel b W 4) hf,panel_eq,residual,at_three hW,at_three (keyed b),←three_old,three,three]
  ring


end
end Linnik2.Madrone.Violet
end
/- MadroneLinear -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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
end Linnik2.Madrone.Violet
end
/- MadroneRecipe -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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
end Linnik2.Madrone.Violet
end
end

/- Ystencils -/
section
/- MadroneSingles -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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
end Linnik2.Madrone.Violet
end
/- MadroneMenu -/
section
namespace Linnik2.Madrone.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Linnik2.Violet (gain window volume newWindow)
open Redwood (core ValidPrice)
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
  simp only [menu,item,mul_min_of_nonneg _ _ Linnik2.Violet.gain_pos.le,plain_cost,
    read3 u hW,readC u hW,readB u hW,read4 u hW,Larch.pick]
  rfl


end
end Linnik2.Madrone.Violet
end
end

/- Ylow -/
section
/- LarchPSDLink -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def base2 (r : Bool) : RealMat := fun i j => 144*(H r i j:ℝ)/5530
def base3 (r : Bool) : RealCube := fun i j k => 1728*(T r i j k:ℝ)/8295

lemma low_map (r : Bool) (ι : I → D) (hu : (𝔼 i, u i) = 0) :
    weigh ι (base2 r) u = weigh ι (norm (hh r) 5530) u := by
  rw [←drop2 ι (base2 r) (fun i => (offset r i:ℝ)/5530) hu]
  have he : norm (hh r) 5530 = fun i j => base2 r i j + (offset r i:ℝ)/5530 +
      (offset r j:ℝ)/5530 := by
    funext i j
    rw [norm,certBin,base2]
    push_cast;ring
  rw [he]

lemma high_map (r : Bool) (ι : I → D) (hu : (𝔼 i, u i) = 0) :
    toll ι (base3 r) u = toll ι (cNorm (tt r) 8295) u := by
  rw [←drop3 ι (base3 r) (fun i j => (fixer r i j:ℝ)/8295) hu]
  have he : cNorm (tt r) 8295 = fun i j k => base3 r i j k + (fixer r i j:ℝ)/8295 +
      (fixer r i k:ℝ)/8295 + (fixer r j k:ℝ)/8295 := by
    funext i j k
    rw [cNorm,certTri,base3]
    push_cast;ring
  rw [he]

lemma low_diff (r : Bool) :
    norm (hh r) 5530 = delta2 (norm (gg r) (5530*144)) := by
  funext i j
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (certRate r i j)
  simp only [diff2,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [norm,delta2,delta,Int.cast_ofNat,Int.cast_mul]
  linarith only [hz]

lemma high_diff (r : Bool) :
    cNorm (tt r) 8295 = delta3 (cNorm (kk r) (8295*1728)) := by
  funext i j k
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (certSlope r i j k)
  simp only [diff3,diff2,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [cNorm,delta3,delta2,delta,Int.cast_ofNat,Int.cast_mul]
  linarith only [hz]


end
end Linnik2.Larch.Violet
end
/- LarchPSDFinal -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

variable [Nonempty I]

lemma sharp_two (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    weigh ι (base2 r) u ≤
      min (0.7346*var u) (0.184*var (step σ u)) := by
  rw [low_map r ι hu]
  apply le_min
  · convert limit hc (certArea r) (by norm_num) (by norm_num) u using 1
    norm_num [var]
  rw [low_diff,by_two hc]
  convert limit hc (certBend r) (by norm_num) (by norm_num) (step σ u) using 1
  norm_num [var]

lemma sharp_three (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (base3 r) u| ≤ min (0.2871*var u*√(var u))
      (0.208*var (step σ u)*√(var (step σ u))) := by
  rw [high_map r ι hu]
  apply le_min
  · convert space hc (certSpace r) (by norm_num) (by norm_num) (by norm_num) u using 1
    norm_num [var]
  rw [high_diff,by_three hc]
  convert space hc (certSpeed r) (by norm_num) (by norm_num) (by norm_num) (step σ u) using 1
  norm_num [var]


end
end Linnik2.Larch.Violet
end
/- LarchPSDClass -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def baseB (z : R105) : RealMat := fun i j => 144 *
  (∑ k, ∑ l, ((Mint.Violet.four z i j k l:ℝ)+Mint.Violet.four z k l i j+2*Mint.Violet.four z i k j l+2*Mint.Violet.four z j k i l))/5530
def baseC (z : R105) : RealCube := fun i j k => 1728 *
  (∑ l, ((Mint.Violet.four z i j k l:ℝ)+Mint.Violet.four z j k i l+Mint.Violet.four z k i j l+
    Mint.Violet.four z k l i j+Mint.Violet.four z i l j k+Mint.Violet.four z j l k i))/8295

lemma see2 (r : Bool) : baseB (start r) = base2 r := by
  funext i j
  simp only [baseB,base2,H,Mint.Violet.lifted,Int.cast_mul,Int.cast_sum,Int.cast_add,
    Int.cast_natCast,Int.cast_ofNat]

lemma see3 (r : Bool) : baseC (start r) = base3 r := by
  funext i j k
  simp only [baseC,base3,T,Mint.Violet.lifted,Int.cast_sum,Int.cast_add,Int.cast_natCast]

lemma shiftB (z : R105) (r i j : D) :
    baseB (mul r*z) (i+r) (j+r) = baseB z i j := by
  unfold baseB
  refine congrArg (fun x : ℝ => 144*x/5530) ?_
  symm
  cases hf : flip r
  · refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
    simp only [Equiv.coe_addRight,Mint.Violet.turn,hf,Bool.false_eq_true,↓reduceIte]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,Mint.Violet.turn,hf,↓reduceIte]
  have hs (i j k l : D) : Mint.Violet.four z i j k l = Mint.Violet.four z i j l k :=
    congrArg (Mint.Violet.yes z) (by abel)
  have ht (i j k l : D) : Mint.Violet.four z i j k l = Mint.Violet.four z j i k l :=
    congrArg (Mint.Violet.yes z) (by abel)
  rw [hs i j k l,ht k l i j]
  ring

lemma shiftC (z : R105) (r i j k : D) :
    baseC (mul r*z) (i+r) (j+r) (k+r) = baseC z i j k := by
  unfold baseC
  refine congrArg (fun x : ℝ => 1728*x/8295) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,Mint.Violet.turn]
  split <;> ring


end
end Linnik2.Larch.Violet
end
/- LarchPSDAll -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

variable [Nonempty I] {z : R105}

theorem legal (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    weigh ι (baseB z) u ≤ min (0.7346*var u) (0.184*Tamarack.rough σ u) ∧
    |toll ι (baseC z) u| ≤ min (0.2871*var u*√(var u))
      (0.208*Tamarack.rough σ u*√(Tamarack.rough σ u)) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have hb (i j : D) : baseB z i j = base2 r (i-t) (j-t) := by
    rw [h,←see2,←shiftB _ t (i-t) (j-t),sub_add_cancel,sub_add_cancel]
  have ht (i j k : D) : baseC z i j k = base3 r (i-t) (j-t) (k-t) := by
    rw [h,←see3,←shiftC _ t (i-t) (j-t) (k-t),sub_add_cancel,sub_add_cancel,sub_add_cancel]
  simp only [weigh,toll,hb,ht]
  exact ⟨sharp_two r (hc.shift t) hu,sharp_three r (hc.shift t) hu⟩


end
end Linnik2.Larch.Violet
end
/- LarchFormCell -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Linnik2.Violet (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

open Caper (clockKey)
open Linnik2.Violet (cell window35)
variable [NeZero n] (hn : 12 ∣ n) (b : (ZMod 35)ˣ)
include hn
lemma second35 (i j : Fin n) :
    second (window b) i j = baseB (clockKey b.val) (time 12 i) (time 12 j) := by
  let z := clockKey b.val
  let s := time 12 i
  let t := time 12 j
  let F (k l : D) := (Mint.Violet.four z s t k l : ℝ)+Mint.Violet.four z k l s t+2*Mint.Violet.four z s k t l+2*Mint.Violet.four z t k s l
  have hc (k l : Fin n) :
      corner2 (window b) i j k l = 105/24 * F (time 12 k) (time 12 l) := by
    simp only [corner2,window35,cell,F,s,t,z]
    ring
  have he (k) := Cinnamon.time_mean hn (F k)
  simp only [second,hc,←mul_expect,he]
  rw [Cinnamon.time_mean hn (fun k => 𝔼 l, F k l)]
  simp only [baseB,F,z,s,t,gain,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,←sum_div]
  ring

lemma third35 (i j k : Fin n) :
    third (window b) i j k = baseC (clockKey b.val) (time 12 i) (time 12 j) (time 12 k) := by
  let z := clockKey b.val
  let s := time 12 i
  let t := time 12 j
  let w := time 12 k
  let F (l : D) := (Mint.Violet.four z s t w l:ℝ)+Mint.Violet.four z t w s l+Mint.Violet.four z w s t l+
      Mint.Violet.four z w l s t+Mint.Violet.four z s l t w+Mint.Violet.four z t l w s
  have hc (l : Fin n) :
      corner3 (window b) i j k l = 105/24 * F (time 12 l) := by
    simp only [corner3,turn3,window35,cell,F,s,t,w,z]
    ring
  simp only [third,hc,←mul_expect]
  rw [Cinnamon.time_mean hn F]
  simp only [baseC,F,z,s,t,w,gain,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring


end
end Linnik2.Larch.Violet
end
/- LarchFormBound -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Linnik2.Violet (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

variable [NeZero n]
theorem low (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    bin (window b) f ≤ min (0.7346*var f) (0.184*Tamarack.rough (tick n) f) ∧
    |tri (window b) f| ≤ min (0.2871*var f*√(var f))
      (0.208*Tamarack.rough (tick n) f*√(Tamarack.rough (tick n) f)) := by
  simp only [bin,tri,second35 hn,third35 hn]
  exact legal (Caper.valid35 b) (clock hn) hf


end
end Linnik2.Larch.Violet
end

namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {z : R105} {n : ℕ} [NeZero n] {f : Fin n → ℝ}
lemma minus_two (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    -(0.051*var u) ≤ weigh ι (base2 r) u := by
  rw [low_map r ι hu,neg_le]
  have ht := limit hc (certMinus r) (by norm_num) (by norm_num) u
  norm_num only [weigh,norm,Int.cast_neg,Int.cast_ofNat,neg_div,neg_mul,expect_neg_distrib] at ht
  convert ht using 1 <;> norm_num [var,weigh,norm]
lemma minus_legal (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    -(0.051*var u) ≤ weigh ι (baseB z) u := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have hb (i j : D) : baseB z i j = base2 r (i-t) (j-t) := by
    rw [h,←see2,←shiftB _ t (i-t) (j-t),sub_add_cancel,sub_add_cancel]
  simp only [weigh,hb]
  exact minus_two r (hc.shift t) hu
open Linnik2.Violet (window)
theorem minus (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    -(0.051*var f) ≤ bin (window b) f := by
  simp only [bin,second35 hn]
  exact minus_legal (Caper.valid35 b) (clock hn) hf
end
end Linnik2.Larch.Violet
end

/- Yosier -/
section
/- OsierEnergy -/
section
namespace Linnik2.Osier.Violet
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

open Tamarack (rough)
lemma triple_diff (r : Bool) :
    cNorm (Larch.Violet.tt r) 8295 = delta3 (cNorm (Larch.Violet.fieldE r) 972678102767826000) := by
  funext i j k
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (cert_three r i j k)
  simp only [lift3,lift2,lift1,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [cNorm,delta3,delta2,delta,Int.cast_ofNat]
  linarith only [hz]

lemma triple_rate [Nonempty I] (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (Larch.Violet.base3 r) u| ≤ 0.05756*Tamarack.energy σ u*√(Tamarack.energy σ u) := by
  rw [Larch.Violet.high_map r ι hu,triple_diff,by_three hc]
  refine (space hc (cash r) (by norm_num) (by norm_num) (by norm_num) (shift σ u)).trans_eq ?_
  rw [shifted,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by norm_num]
  push_cast; ring


end
end Linnik2.Osier.Violet
end
/- OsierFirst -/
section
namespace Linnik2.Osier.Violet
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

def fee (r : Bool) (i : D) := (Larch.Violet.firstE r i:ℝ)/(531440*2765)

lemma fee_cost (r : Bool) :
    (𝔼 i, fee r i^2) ≤ (0.08856:ℝ)^2/4 := by
  have ht : ((∑ i, (Larch.Violet.firstE r i)^2 : ℤ):ℝ) ≤ 50795377532390400 := by
    exact_mod_cast cash_first r
  simp only [fee,expect_eq_sum_div_card,card_univ,D,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,Nat.cast_ofNat]
  linarith only [ht]

lemma fee_delta (r : Bool) : Mint.Violet.core r = delta (fee r) := by
  funext i
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (cert_first r i)
  simp only [lift1,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [Mint.Violet.core,delta,fee]
  linarith only [hz]

variable [Nonempty I]
lemma first_rate (r : Bool) (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, Mint.Violet.core r (ι i)*w i)^2 ≤ 0.08856^2*Tamarack.energy σ w := by
  rw [fee_delta,parts hc]
  have ht : (𝔼 i, fee r (ι i)^2) ≤ 0.08856^2/4 :=
    (hc.mean (fun j => fee r j ^ 2)).trans_le (fee_cost r)
  refine (expect_mul_sq_le_sq_mul_sq ..).trans
    ((mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [shifted]
  ring

lemma mixed {z : R105} (hz : Legal z) (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, Mint.Violet.score z (ι i)*w i)^2 ≤ 0.08856^2*Tamarack.energy σ w := by
  obtain ⟨r,t,ht⟩ := Mint.Violet.score_exists hz.1 hz.2.1 hz.2.2
  simp only [ht]
  exact first_rate r (hc.shift t) w


end
end Linnik2.Osier.Violet
end
/- OsierResult -/
section
namespace Linnik2.Osier.Violet
open Finset Real Mint Larch
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {u : I → ℝ} {n : ℕ} {f : Fin n → ℝ}

open Linnik2.Violet (window)
variable [NeZero n] {z : R105}
theorem orbit [Nonempty I] (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (Larch.Violet.baseC z) u| ≤ 0.05756*Tamarack.energy σ u*√(Tamarack.energy σ u) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have ht (i j k : D) : Larch.Violet.baseC z i j k = Larch.Violet.base3 r (i-t) (j-t) (k-t) := by
    rw [h,←Larch.Violet.see3,←Larch.Violet.shiftC _ t (i-t) (j-t) (k-t),sub_add_cancel,sub_add_cancel,sub_add_cancel]
  simp only [toll,ht]
  exact triple_rate r (hc.shift t) hu

theorem cubic (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    |Larch.Violet.tri (window b) f| ≤
      0.05756*Tamarack.energy (finRotate n) f*√(Tamarack.energy (finRotate n) f) := by
  simp only [Larch.Violet.tri,Larch.Violet.third35 hn]
  exact orbit (Caper.valid35 b) (rotates hn) hf

theorem linear (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (f : Fin n → ℝ) :
    (𝔼 i, Madrone.Violet.root b i * f i)^2 ≤
      0.08856^2*Tamarack.energy (finRotate n) f :=
  mixed (Caper.valid35 b) (rotates hn) f


end
end Linnik2.Osier.Violet
end
end

/- Ynorm -/
section
/- MintClock -/
section
namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

lemma anti_cost (b : Bool) :
    (𝔼 i, anti b i ^ 2) ≤ (0.09038:ℝ)^2 := by
  simp only [anti,expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,square_root]
  norm_num

lemma core_cost (b : Bool) :
    (𝔼 i, core b i ^ 2) ≤ (0.17240:ℝ)^2 := by
  simp only [core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_pow,←sum_div,
    ←Int.cast_pow,←Int.cast_sum,square_stem]
  norm_num


end
end Linnik2.Mint.Violet
end
/- MintGradient -/
section
namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} (b : Bool)

omit [Nonempty I] in
theorem Clock.exchange (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i) = 𝔼 i, anti b (ι i)*(w i-w (σ i)) := by
  have hh : (𝔼 i, (anti b (ι i)-core b (ι i))*w i) =
      𝔼 i, anti b (ι i)*w (σ i) := by
    symm
    refine Fintype.expect_equiv σ _ _ fun i => ?_
    rw [hc.next,split]
    ring
  simp only [sub_mul,expect_sub_distrib] at hh
  simp only [mul_sub,expect_sub_distrib]
  linarith only [hh]

lemma Clock.gradient (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i)^2 ≤ 0.09038^2 * Tamarack.rough σ w := by
  rw [Clock.exchange b hc]
  have ht : (𝔼 i, anti b (ι i)^2) ≤ 0.09038^2 :=
    (hc.mean (fun j => anti b j ^ 2)).trans_le (anti_cost b)
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _))

lemma Clock.plain (hc : Clock σ ι) (w : I → ℝ) :
    (𝔼 i, core b (ι i)*w i)^2 ≤ 0.17240^2 * (𝔼 i, w i^2) := by
  have ht : (𝔼 i, core b (ι i)^2) ≤ 0.17240^2 :=
    (hc.mean (fun j => core b j ^ 2)).trans_le (core_cost b)
  exact (expect_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_right ht (expect_nonneg fun _ _ => sq_nonneg _))


end
end Linnik2.Mint.Violet
end
/- MintMean -/
section
namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {v : I → ℝ}
variable {p t α β m V x : ℝ}

variable {σ : Equiv.Perm I} {ι : I → Fin 12} {z : R105}

lemma Legal.cost (hz : Legal z) (hc : Clock σ ι) (f : I → ℝ) :
    (𝔼 i, score z (ι i)*f i)^2 ≤
      min (0.09038^2*Tamarack.rough σ f) (0.17240^2*(𝔼 i, f i^2)) := by
  obtain ⟨b,r,h⟩ := score_exists hz.1 hz.2.1 hz.2.2
  simp_rw [h]
  exact le_min (Clock.gradient b (hc.shift r) f) (Clock.plain b (hc.shift r) f)

lemma Legal.zero (hz : Legal z) (hc : Clock σ ι) :
    (𝔼 i, score z (ι i)) = 0 := by
  have h := (Legal.cost hz hc (fun _ => 1)).trans (min_le_left _ _)
  simp only [Tamarack.rough,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,expect_const,univ_nonempty,mul_zero,mul_one] at h
  nlinarith only [h]


end
end Linnik2.Mint.Violet
end
end

/- Youter -/
section
/- AspenFlat -/
section
namespace Linnik2.Aspen.Violet
open Finset Real Blue
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}

theorem flat (hW : Regular W) (h : 4.09754 * base W < x) :
    ValidPrice W (x / gain) := by
  have hn : 0 ≤ avg4 W := expect_nonneg fun i _ => expect_nonneg fun j _ =>
    expect_nonneg fun k _ => expect_nonneg fun l _ => hW.nn i j k l
  have hp : 0 < (x / gain - 4.09754 * avg4 W) / 2.2043 := by
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    rw [lt_div_iff₀ Linnik2.Violet.gain_pos]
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
end Linnik2.Aspen.Violet
end
/- AspenBasis -/
section
namespace Linnik2.Aspen.Violet
open Finset Real Blue
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}

def band (b : (ZMod 35)ˣ) (W : Point n) := dot (gap b W) (gap b W)

def budget (d x y _r : ℝ) := 0.82519*d + 0.6875*(d-1)^2 + 0.265625*x + y

lemma band_nn : 0 ≤ band b W := dot_nonneg _

variable [NeZero n]
lemma linear_sq (hn : 12 ∣ n) :
    Madrone.Violet.linear b W ^ 2 ≤ band b W := by
  have hq : (𝔼 i, root b i * gap b W i)^2 ≤ 0.17240^2 * (𝔼 i, gap b W i ^ 2) :=
    (Mint.Violet.Legal.cost (Caper.valid35 b) (Osier.rotates hn) (gap b W)).trans (min_le_right _ _)
  rw [Madrone.Violet.linear,div_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 0.17240^2),
    band,Balsam.dot_self,mul_comm]
  exact hq

lemma value (hn : 12 ∣ n) :
    amount b W = budget (base W) (band b W) (restCost b W) (Madrone.Violet.linear b W) := by
  rw [Madrone.Violet.amount,budget,band,Madrone.Violet.squared b W hn]
  ring

lemma wall_zero : (𝔼 i : Fin n, wall W i) = 0 := by
  rw [show wall W = (fun i => gain*Caper.star W i - 4 * base W) by rfl]
  rw [expect_sub_distrib,←mul_expect,Caper.star_total,expect_const univ_nonempty,base]
  ring

lemma root_zero (hn : 12 ∣ n) : (𝔼 i : Fin n, root b i) = 0 :=
  Mint.Violet.Legal.zero (Caper.valid35 b) (Osier.rotates hn)


end
end Linnik2.Aspen.Violet
end
/- AspenBox -/
section
namespace Linnik2.Aspen.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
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
  have hx : -0.001661 ≤ 0.265625*x := by
    linarith only [hr,sq_nonneg r]
  have h : -7.195295 ≤ -4.64735*d + 0.6875*d^2 + 0.6875 := by
    linarith only [sq_nonneg (d-4.64735/1.375)]
  exact ⟨by linarith only [hf,hy,hx,sq_nonneg (d-0.15)],
    by linarith only [hf,hy,hx,sq_nonneg (d-6.622)], hr,
    by linarith only [hf,h,hy,hr,sq_nonneg r],hy,
    by linarith only [hf,h,hx],hf⟩

def Middle := ∀ (n : ℕ) [NeZero n], 2520 ∣ n → ∀ (b : (ZMod 35)ˣ) (W : Point n),
    Regular W → Box (base W) (band b W) (restCost b W) (Madrone.Violet.linear b W) →
      ValidPrice W (amount b W / gain)

theorem Middle.schedule (H : Middle) : Madrone.Violet.Schedule := by
  intro n _ hn b W hW
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  rcases lt_or_ge (4.09754 * base W) (amount b W) with h|h
  · exact flat hW h
  rw [value hk] at h
  exact H n hn b W hW (inside (linear_sq hk) (Madrone.Violet.rest_nn b W) h)


end
end Linnik2.Aspen.Violet
end
end

/- Ydensity -/
section
/- AspenSplit -/
section
namespace Linnik2.Aspen.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

variable {p A B z w : ℝ}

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
    apply le_of_mul_le_mul_left _ Linnik2.Violet.gain_pos
    rw [←debit_eq]
    exact h.peak u hu
  intro u v hu hv huv
  have hh := twoPrices (mul_pos Linnik2.Violet.gain_pos F.pos) (h.peak u hu) (h.test u v hu hv huv)
  rw [debit_eq,debit_eq] at hh
  rcases hh with he|he|he
  · exact Or.inl (le_of_mul_le_mul_left (by linarith only [he]) Linnik2.Violet.gain_pos)
  · exact Or.inr (Or.inl (le_of_mul_le_mul_left (by linarith only [he]) Linnik2.Violet.gain_pos))
  exact Or.inr (Or.inr (le_of_mul_le_mul_left (by linarith only [he]) Linnik2.Violet.gain_pos))

theorem Terms.valid {F : OfferAt n} (h : Terms W F)
    (hc : gain * F.quote ≤ x) : ValidPrice W (x / gain) :=
  ⟨F,menu W,h.ready,fun _ _ => le_rfl,(le_div_iff₀ Linnik2.Violet.gain_pos).mpr
    (by rwa [mul_comm])⟩


end
end Linnik2.Aspen.Violet
end
/- AspenFloor -/
section
namespace Linnik2.Aspen.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Madrone.Violet (tilt)
open Larch (sqv)

lemma range_root (b : (ZMod 35)ˣ) (i : Fin n) : root b i ∈ Set.Icc (-0.225:ℝ) 0.271 := by
  obtain ⟨h₃,h₅,h₇⟩ := Caper.valid35 b
  obtain ⟨c,r,h⟩ := Mint.Violet.score_exists h₃ h₅ h₇
  rw [root,h]
  exact Mint.Violet.ranged _ _


def density (b : (ZMod 35)ˣ) (W : Point n) (k : ℝ) (i : Fin n) :=
  (k + wall W i + pad k*(gap b W i)^2)/(k+pad k*band b W)


lemma denom_pos (hk : 0.398 < x) : 0 < x+pad x*band b W := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (pad_pos hk).le band_nn)

variable [NeZero n]

lemma corrected (b : (ZMod 35)ˣ) (W : Point n) (hk : 0.398 < x) :
    PDF (density b W x) := by
  constructor
  · exact fun i => div_nonneg (corrected_nn hk (by linarith only [(range_root b i).1] : -0.398 ≤ root b i)) (denom_pos hk).le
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
end Linnik2.Aspen.Violet
end
/- AspenMass -/
section
namespace Linnik2.Aspen.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Madrone.Violet (tilt)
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
end Linnik2.Aspen.Violet
end
end

/- Ybed -/
section
/- LotusBed -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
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
def Bed.budget (R : Bed) := Aspen.Violet.budget R.D R.x R.U R.l
structure Bed.Legal (R : Bed) : Prop where
  inner : Aspen.Violet.Box R.D R.x R.U R.l
  t : 0 ≤ R.t
  b : 0 ≤ R.B
  p : 0 ≤ R.P
  c : 0 ≤ R.C
  q : 0 ≤ R.Q
  sum : 512*R.U = 36*R.B^2 + 78*R.P^2 + 5*R.C + 12*R.Q

def bed (b : (ZMod 35)ˣ) (W : Point n) : Bed where
  D := base W
  x := band b W
  l := Madrone.Violet.linear b W
  t := √(restCost b W)
  B := √(dot (Madrone.Violet.bin b W) (Madrone.Violet.bin b W))
  P := √(dot (pair (finRotate n) (Madrone.Violet.bin b W)) (pair (finRotate n) (Madrone.Violet.bin b W)))
  C := dot (Madrone.Violet.tri b W) (Madrone.Violet.tri b W)
  Q := dot (triple (finRotate n) (Madrone.Violet.tri b W)) (triple (finRotate n) (Madrone.Violet.tri b W))

lemma bed_U : (bed b W).U = restCost b W := sq_sqrt (Madrone.Violet.rest_nn b W)

lemma lawful (h : Aspen.Violet.Box (base W) (band b W) (restCost b W) (Madrone.Violet.linear b W)) :
    (bed b W).Legal := by
  refine ⟨by rw [bed_U]; exact h,sqrt_nonneg _,sqrt_nonneg _,sqrt_nonneg _,dot_nonneg _,
    dot_nonneg _,?_⟩
  rw [bed_U]
  simp only [bed,sq_sqrt (dot_nonneg _),restCost,Madrone.highCost]
  ring

lemma bed_budget [NeZero n] (hn : 12 ∣ n) :
    (bed b W).budget = amount b W := by rw [Bed.budget,bed_U,Aspen.Violet.value hn]; rfl

end
end Linnik2.Lotus.Violet
end
/- LotusLift -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Bed.cover (R : Bed) (S J : ℝ) := min (R.B*S) (R.P*(S+(3/4)*J))
def Bed.Cubes (R : Bed) (S J c : ℝ) :=
  c^2 ≤ R.C*S^3 ∧ c^2 ≤ R.Q*(S+(3/4)*J)^3

def full (W : Point n) (b : (ZMod 35)ˣ) (f : Fin n → ℝ) :=
  Larch.Violet.bin (window b) f + (bed b W).cover (var f) (rough (finRotate n) f)

lemma lift_two (b : (ZMod 35)ˣ) (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    two W f ≤ full W b f := by
  rw [Madrone.Violet.two_eq b hW hf]
  exact add_le_add le_rfl (le_min (quad_le _ _) (smooth_le _ _ _))

lemma lift_three (b : (ZMod 35)ˣ) (W : Point n) (f : Fin n → ℝ) :
    (bed b W).Cubes (var f) (rough (finRotate n) f) (cube (Madrone.Violet.tri b W) f) := by
  refine ⟨cube_sq _ _,?_⟩
  change _ ≤ dot _ _ * energy (finRotate n) f ^ 3
  rw [Balsam.dot_self,pow_succ _ 2,sq (energy _ _)]
  exact Tamarack.three_bound (finRotate n) f f f (Madrone.Violet.tri b W)

variable [NeZero n]

lemma low (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    Larch.Violet.bin (window b) f ≤ min (0.7346*var f) (0.184*rough (finRotate n) f) ∧
    |Larch.Violet.tri (window b) f| ≤ min (0.2871*var f*√(var f))
      (0.208*rough (finRotate n) f*√(rough (finRotate n) f)) := by
  rw [←tick_eq]
  exact Larch.Violet.low hn b hf


end
end Linnik2.Lotus.Violet
end
/- LotusLeaf -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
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
  B := Larch.Violet.bin (window b) (centre u)
  C := |Larch.Violet.tri (window b) (centre u)|
  L := cube (Madrone.Violet.tri b W) (centre u)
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
  simp only [centre,mul_sub,expect_sub_distrib,←expect_mul,Aspen.Violet.root_zero hn,zero_mul,
    sub_zero,leaf,Balsam.dot]

lemma leaf_three (hW : Regular W) :
    three W (centre u) ≤ (leaf b W u).total := by
  rw [Madrone.Violet.three_eq (f:=centre u) b hW (Larch.mass_zero u)]
  exact add_le_add (le_abs_self _) le_rfl


end
end Linnik2.Lotus.Violet
end
end

/- Ybounds -/
section
/- LotusCrown -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Crown (R : Bed) (o : Leaf) : Prop where
  profile : Aspen.Profile o.m o.V o.J
  extra : Aspen.Higher o.m o.V o.J o.H
  first : o.y₀^2 ≤ min (0.09038^2*o.J) (0.17240^2*o.S)
  osier : o.y₀^2 ≤ 0.08856^2*o.G
  second : o.B ≤ min (0.7346*o.S) (0.184*o.J)
  floor : -(0.051*o.S) ≤ o.B
  abs : 0 ≤ o.C
  third : o.C ≤ min (0.2871*o.S*√o.S) (0.208*o.J*√o.J)
  filtered : o.C ≤ 0.05756*o.G*√o.G
  cubes : R.Cubes o.S o.J o.L

variable [NeZero n]

lemma crown (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) (hu : fair u) :
    Crown (bed b W) (leaf b W u) := by
  have h := dvd_trans (by decide : 12 ∣ 2520) hn
  have hc : (𝔼 i, centre u i) = 0 := Larch.mass_zero u
  have hl := low h b hc
  refine ⟨Aspen.profile hn hu,Aspen.higher hu,?_,?_,?_,?_,abs_nonneg _,?_,?_,?_⟩
  · rw [leaf_y h,leaf_S,leaf_J]
    exact Mint.Violet.Legal.cost (Caper.valid35 b) (Osier.rotates h) _
  · rw [leaf_y h,leaf_G]
    exact Osier.Violet.linear h b _
  · rw [leaf_S,leaf_J]; exact hl.1
  · rw [leaf_S]; exact Larch.Violet.minus h b hc
  · rw [leaf_S,leaf_J]; exact hl.2
  · rw [leaf_G]; exact Osier.Violet.cubic h b hc
  rw [leaf_S,leaf_J]; exact lift_three _ _ _


end
end Linnik2.Lotus.Violet
end
/- LotusCut -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Larch (cut)

def Leaf.span (o : Leaf) (p : ℝ) := o.K - 2*p*o.H + p^2*o.V - (o.V-p*o.m)^2
def Leaf.motion (o : Leaf) (p : ℝ) :=
  min (4*o.span p) ((max p (2-p))^2*o.J)
def Leaf.bend (o : Leaf) (R : Bed) (p : ℝ) :=
  let S := o.span p
  let J := o.motion p
  min (0.7346*S) (0.184*J) + R.cover S J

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
end Linnik2.Lotus.Violet
end
/- LotusBounds -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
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
end Linnik2.Lotus.Violet
end
/- LotusRead -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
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
  have h := (Madrone.Violet.menu_eq u hW).le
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
end Linnik2.Lotus.Violet
end
end

/- Yrules -/
section
/- LotusRoot -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]
lemma root_norm (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    var (root b : Fin n → ℝ) ≤ 0.17240^2 := by
  have h : dot (root b) (root b : Fin n → ℝ)^2 ≤ 0.17240^2*var (root b : Fin n → ℝ) :=
    (Mint.Violet.Legal.cost (Caper.valid35 b) (Osier.rotates hn)
      (root b : Fin n → ℝ)).trans (min_le_right _ _)
  rw [Balsam.dot_self] at h
  unfold var at *
  nlinarith only [h,expect_nonneg (s:=univ) fun i _ => sq_nonneg ((root b : Fin n → ℝ) i)]

omit [NeZero n] in
lemma corr_eq : dot (root b) (gap b W) = 0.17240*(bed b W).l := by
  simp only [bed,Madrone.Violet.linear,Balsam.dot,gap]
  ring

def Bed.A (R : Bed) := 0.17240^2+2*0.17240*R.l+R.x

lemma wall_norm (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) :
    var (wall W) ≤ (bed b W).A := by
  have he (i : Fin n) : wall W i ^ 2 =
      root b i ^ 2 + 2*(root b i * gap b W i) + gap b W i ^ 2 := by unfold gap; ring
  unfold var Bed.A
  simp only [he,expect_add_distrib,←mul_expect]
  have hc : (𝔼 i, root b i * gap b W i) = 0.17240*(bed b W).l := corr_eq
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
    Aspen.Violet.root_zero hn,mul_zero,add_zero,plain,squared,Balsam.dot,sqv] using h


end
end Linnik2.Lotus.Violet
end
/- LotusGram -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Leaf.Gram (o : Leaf) (R : Bed) :=
  ∀ a b c d : ℝ, (a*o.m+b*o.V)^2 ≤
    a^2*o.V+2*a*b*o.H+b^2*o.K+c^2*0.17240^2+d^2*R.x+
      2*a*c*o.y₀+2*b*c*o.w₀+2*a*d*o.R+2*b*d*o.T+2*c*d*(0.17240*R.l)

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
    simp only [F,expect_add_distrib,←mul_expect,Aspen.Violet.root_zero hn,Aspen.Violet.gap_mean hn,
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
end Linnik2.Lotus.Violet
end
/- LotusMoments -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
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
end Linnik2.Lotus.Violet
end
/- LotusExtra -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]

lemma extra_tail (hn : 12 ∣ n) (hu : valid u) :
    dot (gap b W) u^2 ≤ (1-plain n u)*(band b W-extra b W u) := by
  have h := Arcade.jensen (fun i => sub_nonneg.mpr (hu.2 i).2) (gap b W)
  simp only [sub_mul (1:ℝ) (u _),one_mul,expect_sub_distrib,expect_const univ_nonempty,Aspen.Violet.gap_mean hn,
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
end Linnik2.Lotus.Violet
end
/- LotusRules -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Between (x y : ℝ) := -0.225*x ≤ y ∧ y ≤ 0.271*x

lemma bet (b : (ZMod 35)ˣ) (hf : ∀ i, 0 ≤ f i) : Between (𝔼 i, f i) (dot (root b) f) := by
  rw [Between,mul_expect,mul_expect]
  exact ⟨expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (Aspen.Violet.range_root b i).1 (hf i),
    expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (Aspen.Violet.range_root b i).2 (hf i)⟩

structure Rules (R : Bed) (o : Leaf) : Prop where
  crown : Crown R o
  bounds : Bounds R o
  seq : Moments o
  gram : o.Gram R
  low : Between o.m o.y₀
  sq : Between o.V o.w₀
  rest : Between (o.m-o.V) (o.y₀-o.w₀)
  plus : (0.225*o.m+o.y₀)^2 ≤ 0.225*(0.225*o.V+o.w₀)
  minus : (0.271*o.m-o.y₀)^2 ≤ 0.271*(0.271*o.V-o.w₀)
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
    bet b fun i => (hu.1.2 i).1,bet b fun _ => sq_nonneg _,?_,?_,?_,Aspen.Violet.extra_bound hu.1,
    ?_,?_,?_,?_,?_⟩
  · have hm (i) : 0 ≤ u i-u i^2 := sub_nonneg.mpr
      (by nlinarith only [(hu.1.2 i).1,(hu.1.2 i).2])
    simpa only [leaf,sqv,squared,plain,Balsam.dot,mul_sub,expect_sub_distrib] using bet b hm
  · have ha (i : Fin n) : 0 ≤ 0.225+1*root b i := by linarith only [(Aspen.Violet.range_root b i).1]
    simpa only [leaf,one_mul] using root_weighted h ha u
  · have ha (i : Fin n) : 0 ≤ 0.271+(-1)*root b i := by linarith only [(Aspen.Violet.range_root b i).2]
    simpa only [leaf,neg_one_mul,←sub_eq_add_neg] using root_weighted h ha u
  · rw [leaf_R];exact Aspen.Violet.extra_main b W u
  · rw [leaf_R];exact extra_tail h hu.1
  · rw [leaf_T];exact Aspen.Violet.extra_weight b W u
  · rw [leaf_T];exact Aspen.Violet.extra_reverse h hu.1
  rw [leaf_T,leaf_R];exact extra_mid b W u


end
end Linnik2.Lotus.Violet
end
end
