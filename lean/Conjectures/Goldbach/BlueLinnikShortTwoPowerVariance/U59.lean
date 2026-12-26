import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R10
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.B21
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U58
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R01
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger059 for the common LinnikFiveUnconditional environment.

/- BlueWeir -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

variable {x y : ℝ}

def potential (x : ℝ) := x^2+0.295*(x-x^2)

lemma weir_poly (ha : 0.707 ≤ x) (hb : x ≤ 1) :
    0 ≤ 1180*x^3-2820*x^2+2239*x-590 := by
  have hv := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x-0.84))
  have hu := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+x-1.68 by linarith only [ha])
  linarith only [hv,hu,hb]

lemma weir_price (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hh : 2*x^2-1 ≤ y) :
    (x-y)^2 ≤ 5.124*(x-x^2) - (potential x - potential y) := by
  unfold potential
  rcases le_total x 0.70712 with h|h
  · have ht := mul_nonneg (sub_nonneg.mpr hy.2) hy.1
    linarith only [mul_le_mul_of_nonneg_left h hx.1,ht,mul_nonneg hx.1 hy.1,hx.1]
  have hl : 0.707 ≤ x := by linarith only [h]
  have he := mul_nonneg (sub_nonneg.mpr hx.2) (weir_poly hl hx.2)
  have hv : 0 ≤ 2*x + 0.295*(1-y-(2*x^2-1)) := by linarith only [hh,h,hy.2]
  linarith only [he,mul_nonneg (sub_nonneg.mpr hh) hv]

lemma weir_wrap (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (x-y)^2 ≤ 5.124*(x-x^2) - (potential x - potential y) + 2 := by
  unfold potential
  linarith only [mul_nonneg hx.1 hy.1,mul_nonneg (sub_nonneg.mpr hx.2) hx.1,hx.2,
    mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]

end
end Linnik2.Blue

end

/- BlueWeirLimit -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

def roughness (v : Fin d → ℝ) := 𝔼 i, (v i-v (finRotate d i))^2

lemma weir_step {z : Fin (n+1) → ℝ} (hp : PathRule z) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (n+1)) :
    (z i-z (finRotate (n+1) i))^2 ≤
      5.124*(z i-z i^2) - (potential (z i)-potential (z (finRotate (n+1) i))) +
        if i = Fin.last n then 2 else 0 := by
  split_ifs with h
  · exact weir_wrap (hz _) (hz _)
  rw [add_zero]
  apply weir_price (hz i) (hz _) (hp i _ _)
  have h₁ : i.val < n := by
    by_contra! hh
    apply h
    exact Fin.ext (show i.val = n from by omega)
  obtain ⟨k,hk⟩ := i
  rw [finRotate_of_lt (show k < n from h₁)]

theorem PathRule.roughness_bound {z : Fin d → ℝ} (hp : PathRule z)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    roughness z ≤ 5.124*(plain d z-squared d z) + 2/d := by
  cases d with
  | zero => simp [roughness,plain,squared,expect_eq_sum_div_card]
  | succ n =>
    have hh := expect_le_expect (s:=univ) fun i _ => weir_step hp hz i
    have he := turns (fun i => potential (z i))
    rw [expect_add_distrib,last_rate,expect_sub_distrib,←mul_expect,
      expect_sub_distrib,expect_sub_distrib,he,sub_self,sub_zero] at hh
    exact hh

end
end Linnik2.Blue

end

/- ArcadeBase -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

def ev2 (f : I → ℝ) := 𝔼 x, (f x)^2

lemma ev2_nn (f : I → ℝ) : 0 ≤ ev2 f := expect_nonneg fun _ _ => sq_nonneg _

lemma cs (f g : I → ℝ) : (𝔼 i, f i*g i) ≤ √(ev2 f)*√(ev2 g) := by
  rw [←Real.sqrt_mul (ev2_nn _)]
  exact Real.le_sqrt_of_sq_le (expect_mul_sq_le_sq_mul_sq univ f g)

lemma bounded_root (ha : 0 ≤ a)
    (h : a ≤ b+c*√a) : √a ≤ √(b+c^2/4)+c/2 := by
  have he : (√a-c/2)^2 ≤ b+c^2/4 := by
    linarith only [h,Real.sq_sqrt ha]
  exact sub_le_iff_le_add.mp (Real.le_sqrt_of_sq_le he)

variable {μ : I → ℝ} {f : I → ℝ}

lemma jensen (hμ : ∀ i, 0 ≤ μ i) (f : I → ℝ) :
    (𝔼 i, μ i * f i)^2 ≤ (𝔼 i, μ i)*(𝔼 i, μ i*f i^2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun i => √(μ i)) (fun i => √(μ i)*f i)
  simpa only [←mul_assoc,mul_pow,Real.mul_self_sqrt (hμ _),Real.sq_sqrt (hμ _)] using h

lemma fourth (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, |f i| ≤ M) :
    (𝔼 i, μ i*f i^2) ≤ M*(𝔼 i, μ i*|f i|) := by
  rw [mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [mul_left_comm M,←sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)) (hμ _)

end
end Linnik2.Arcade

end

/- ArcadeStrip -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

variable {μ f : G → I → ℝ} {B : G → ℝ}

def out (μ f : G → I → ℝ) (x : G) := 𝔼 i, μ x i * f x i
def square (f : G → I → ℝ) := fun x i => f x i ^ 2
def net (μ : G → I → ℝ) := fun x => 𝔼 i, μ x i
def total (μ f : G → I → ℝ) := 𝔼 x, out μ f x

omit [Fintype G] in
lemma nn_square (hμ : ∀ x i, 0 ≤ μ x i) (f : G → I → ℝ) (x : G) :
    0 ≤ out μ (square f) x :=
  expect_nonneg fun i _ => mul_nonneg (hμ x i) (sq_nonneg _)

theorem strip (hμ : ∀ x i, 0 ≤ μ x i) (hb : ∀ x, B x ≤ K) (f : G → I → ℝ) :
    ev2 (out μ f) ≤ K*total μ (square f) +
      √(ev2 (net μ - B)) * √(ev2 (out μ (square f))) := by
  refine le_trans ?_ (add_le_add le_rfl (cs _ _))
  rw [total,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have h : out μ f x ^ 2 ≤ net μ x * out μ (square f) x := jensen (hμ x) (f x)
  refine h.trans ?_
  rw [Pi.sub_apply,sub_mul]
  linarith only [mul_le_mul_of_nonneg_right (hb x) (nn_square hμ f x)]

def absField (f : G → I → ℝ) := fun x i => |f x i|

lemma compare_ev2 (hμ : ∀ x i, 0 ≤ μ x i) (hf : ∀ x i, |f x i| ≤ M) :
    ev2 (out μ (square f)) ≤ M^2*ev2 (out μ (absField f)) := by
  rw [ev2,ev2,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (nn_square hμ f _) (fourth (hμ x) (hf x)) _

end
end Linnik2.Arcade

end

/- ArcadeQuadratic -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

variable {μ f : G → I → ℝ} {B : G → ℝ}

def cap (t e M : ℝ) := √(t+(e*M)^2/4)+ e*M/2

lemma abs_out (hμ : ∀ x i, 0 ≤ μ x i) (f : G → I → ℝ) :
    ev2 (out μ f) ≤ ev2 (out μ (absField f)) := by
  refine expect_le_expect fun x _ => ?_
  rw [←sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [out,out]
  refine (abs_expect_le _ _).trans ?_
  simp only [le_refl,absField,abs_mul,abs_of_nonneg (hμ _ _)]

theorem root (hμ : ∀ x i, 0 ≤ μ x i) (hb : ∀ x, B x ≤ K)
    (hM : 0 ≤ M) (hf : ∀ x i, |f x i| ≤ M) :
    √(ev2 (out μ f)) ≤ cap (K*total μ (square f)) (√(ev2 (net μ - B))) M := by
  refine (Real.sqrt_le_sqrt (abs_out hμ f)).trans ?_
  apply bounded_root (ev2_nn _)
  have he := strip hμ hb (absField f)
  rw [show square (absField f) = square f by funext x i;exact sq_abs _] at he
  refine he.trans ?_
  rw [mul_assoc (√(ev2 (net μ - B))) M]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hc := Real.sqrt_le_sqrt (compare_ev2 hμ hf)
  rwa [Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM] at hc

theorem iterated (hμ : ∀ x i, 0 ≤ μ x i) (hb : ∀ x, B x ≤ K)
    (hf : ∀ x i, |f x i| ≤ M) :
    ev2 (out μ f) ≤ K*total μ (square f) + √(ev2 (net μ - B)) *
      cap (K*total μ (square (square f))) (√(ev2 (net μ - B))) (M^2) := by
  refine (strip hμ hb f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (root hμ hb (sq_nonneg _) ?_) (Real.sqrt_nonneg _)))
  intro x i
  rw [square,abs_of_nonneg (sq_nonneg _),←sq_abs (f x i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) _

end
end Linnik2.Arcade

end

/- ArcadeFlip -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

variable [AddCommGroup G] {w D B : G → ℝ} {s : I → G} {f : G → I → ℝ}

def pull (s : I → G) (f : G → I → ℝ) := fun x i => f (x-s i) i
def paint (s : I → G) (w : G → ℝ) := fun x i => w (x-s i)

def mass (w : G → ℝ) (f : G → I → ℝ) := 𝔼 b, w b * 𝔼 i, f b i
def bill (w D : G → ℝ) (s : I → G) (f : G → I → ℝ) :=
  𝔼 b, w b * 𝔼 i, f b i * D (b+s i)

lemma flip (w D : G → ℝ) (s : I → G) (f : G → I → ℝ) :
    bill w D s f = 𝔼 x, D x * out (paint s w) (pull s f) x := by
  simp only [bill,out,mul_expect]
  rw [expect_comm,expect_comm (f:=fun x i => D x * (paint s w x i * pull s f x i))]
  refine expect_congr rfl fun i _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (s i)) _ _ fun b => ?_
  simp only [Equiv.coe_addRight,paint,pull,add_sub_cancel_right]
  ring

lemma total_pull (w : G → ℝ) (s : I → G) (f : G → I → ℝ) :
    total (paint s w) (pull s f) = mass w f := by
  simpa only [total,mass,bill,Pi.one_apply,one_mul,mul_one] using (flip w 1 s f).symm

lemma transfer (w D : G → ℝ) (s : I → G) (f : G → I → ℝ) :
    bill w D s f ≤ √(ev2 D)*√(ev2 (out (paint s w) (pull s f))) :=
  (flip w D s f).trans_le (cs _ _)

end
end Linnik2.Arcade

end

/- ArcadeBound -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

variable [AddCommGroup G] {w D B : G → ℝ} {s : I → G} {f : G → I → ℝ}

def loss (w B : G → ℝ) (s : I → G) := √(ev2 (net (paint s w) - B))

def fourthBill (K R M v u : ℝ) := √(K*v+R * cap (K*u) R (M^2))

theorem estimate (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, B x ≤ K)
    (hf : ∀ b i, |f b i| ≤ M) (D : G → ℝ) (s : I → G) :
    bill w D s f ≤ √(ev2 D) * fourthBill K (loss w B s) M
      (mass w (square f)) (mass w (square (square f))) := by
  apply (transfer w D s f).trans
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [←total_pull w s,←total_pull w s]
  exact iterated (fun _ _ => hw _) hb (f:=pull s f) (fun _ _ => hf _ _)

theorem estimate_simple (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, B x ≤ K)
    (hM : 0 ≤ M) (hf : ∀ b i, |f b i| ≤ M) (D : G → ℝ) (s : I → G) :
    bill w D s f ≤ √(ev2 D) * cap (K * mass w (square f)) (loss w B s) M := by
  apply (transfer w D s f).trans
  rw [←total_pull w s]
  exact mul_le_mul_of_nonneg_left (root (fun _ _ => hw _) hb hM
    (f:=pull s f) (fun _ _ => hf _ _)) (Real.sqrt_nonneg _)

end
end Linnik2.Arcade

end

/- ArcadeColor -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

open Linnik2.Blue Linnik2.Kiln
variable {n w : ℕ} [NeZero w] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

def color (h : 3 ∣ w) := ZMod.castHom h (ZMod 3)

def flag (h : 3 ∣ w) (z : ZMod 3) (x : ZMod w) :=
  if IsUnit x ∧ color h x = z then Kiln.cost w else 0

def step (p q : Slot n) : ZMod w := (amount p:ZMod w)-amount q

lemma flag_nn (h : 3 ∣ w) (z : ZMod 3) (x : ZMod w) : 0 ≤ flag h z x := by
  unfold flag Kiln.cost
  split <;> positivity

omit [NeZero w] in
lemma across (h : 3 ∣ w) (x : ZMod w) (p q : Slot n) :
    color h (point x p q) ≠ color h x ↔ fromThree (amount p) (amount q) := by
  rw [fromThree_iff,point,color,map_sub,map_add,map_natCast,map_natCast]
  rw [Ne,Ne,sub_eq_iff_eq_add,add_right_inj,ZMod.natCast_eq_natCast_iff]
  rfl

omit [NeZero w] in
lemma nz (h : 3 ∣ w) (hx : IsUnit x) : color h x ≠ 0 :=
  (hx.map (color h)).ne_zero

lemma flip_color (hz : color h x = z) (hx : IsUnit x) (p q : Slot n) :
    Kiln.cell g x p q = flag h (-z) (x+step p q) * g (x+step p q) := by
  rw [show x+step p q = point x p q by rw [step,point,add_sub_assoc],Kiln.cell,flag]
  have he : ∀ t s : ZMod 3, t ≠ 0 → s ≠ 0 → (t ≠ s ↔ t = -s) := by decide
  have hq : IsUnit (point x p q) ∧ fromThree (amount p) (amount q) ↔
      IsUnit (point x p q) ∧ color h (point x p q) = -z := by
    apply and_congr_right
    intro hu
    rw [←across h x,he _ _ (nz h hu) (nz h hx),hz]
  simp only [hq]
  split <;> simp

end
end Linnik2.Arcade

end

/- ArcadeUnits -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

open Linnik2.Blue Linnik2.Kiln
variable {n w : ℕ} [NeZero w] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

def white (x : ZMod w) := if IsUnit x then Kiln.cost w else 0

lemma restrict_units (f : ZMod w → ℝ) :
    (𝔼 b : (ZMod w)ˣ, f b) = 𝔼 x, white x*f x := by
  let c (b : (ZMod w)ˣ) (x : ZMod w) := if x = ↑b then (w:ℝ) else 0
  have h (x : ZMod w) : (𝔼 b, c b x) = white x := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient]
    unfold white
    split_ifs with e
    · obtain ⟨b,hb⟩ := e
      simp only [c,←hb,Units.val_inj]
      simp [Kiln.cost]
    · have hi (b : (ZMod w)ˣ) : x ≠ ↑b := fun h => e (h.symm ▸ b.isUnit)
      simp [c,hi]
  simp_rw [←h,expect_mul]
  rw [expect_comm (f:=fun x b => c b x * f x)]
  refine expect_congr rfl fun b _ => ?_
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp [c,ite_mul]
  have hw : (w:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  field_simp

lemma split_units (h : 3 ∣ w) (f : ZMod w → ℝ) :
    (𝔼 b : (ZMod w)ˣ, f b) = ∑ z : ZMod 3, 𝔼 x, flag h z x*f x := by
  rw [restrict_units,Finset.expect_eq_sum_div_card]
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [←Finset.sum_div,Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  rw [←sum_mul]
  by_cases hu : IsUnit x <;> simp [flag,white,hu]

end
end Linnik2.Arcade

end

/- ArcadeBoard -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

open Linnik2.Blue Linnik2.Kiln
variable {n w : ℕ} [NeZero w] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

def endpoint (h : 3 ∣ w) (g : ZMod w → ℝ) (z : ZMod 3) :=
  fun x => flag h (-z) x * g x

def measure (g : ZMod w → ℝ) (f : ZMod w → Slot n → Slot n → ℝ) :=
  𝔼 b : (ZMod w)ˣ, 𝔼 p, 𝔼 q, Kiln.cell g b p q * f b p q

theorem separate (h : 3 ∣ w) (g : ZMod w → ℝ)
    (f : ZMod w → Slot n → Slot n → ℝ) :
    measure g f = ∑ z, bill (flag h z) (endpoint h g z)
      (fun u : Slot n × Slot n => step u.1 u.2) (fun b u => f b u.1 u.2) := by
  rw [measure,split_units h (fun x => 𝔼 p, 𝔼 q, Kiln.cell g x p q * f x p q)]
  refine sum_congr rfl fun z _ => ?_
  rw [bill]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x ∧ color h x = z
  · conv_rhs => rw [←univ_product_univ,expect_product]
    simp only [flip_color hx.2 hx.1,endpoint,mul_comm (f x _ _)]
  rw [flag,ite_eq_right hx,zero_mul,zero_mul]

lemma mass_one (n : ℕ) (w : ℕ) [NeZero w] :
    measure (1 : ZMod w → ℝ) (fun _ (_ _ : Slot n) => 1) =
    board w (1 : Fin n → ℝ) 1 := by
  rw [←rows_total]
  simp only [measure,row_line,Kiln.line,fourMag,twoMag,Pi.one_apply,mul_one]

end
end Linnik2.Arcade

end

/- ArcadeFold -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {u v a b c d K e M : ℝ}

variable [AddCommGroup G] {w D B : G → ℝ} {s : I → G} {f : G → I → ℝ}

variable {L : Type} [Fintype L]
def smear (s : I → G) (D : G → ℝ) (x : G) := 𝔼 i, D (x+s i)

lemma regroup (w D : G → ℝ) (r : L → G) (s : I → G) (t : J → G) (l : L ≃ I × J)
    (hr : ∀ z, r z = s (l z).1 + t (l z).2) (f : G → I → ℝ) :
    bill w D r (fun x z => f x (l z).1) = bill w (smear t D) s f := by
  refine expect_congr rfl fun x _ => congrArg (w x * ·) ?_
  refine (Fintype.expect_equiv l _ (fun y => f x y.1 * D (x+(s y.1+t y.2)))
    (fun z => by rw [hr])).trans ?_
  rw [←univ_product_univ,expect_product]
  simp only [smear,mul_expect,add_assoc]

def label (s : I → G) (w : G → ℝ) (x : G) := 𝔼 i, w (x-s i)

theorem remainder (w D : G → ℝ) (r : L → G) (s : I → G) (t : J → G) (l : L ≃ I × J)
    (hr : ∀ z, r z = s (l z).1 + t (l z).2) (f : G → I → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ b i, |f b i| ≤ M)
    (P B : G → ℝ) (hb : ∀ x, B x ≤ K) :
    bill w D r (fun x z => f x (l z).1) ≤ bill w P s f +
      √(ev2 (smear t D - P)) * fourthBill K (√(ev2 (label s w - B))) M
        (mass w (square f)) (mass w (square (square f))) := by
  rw [regroup w D r s t l hr,←sub_le_iff_le_add']
  have ha := estimate hw hb hf (smear t D - P) s
  rw [show bill w (smear t D) s f - bill w P s f = bill w (smear t D-P) s f by
    simp only [bill,Pi.sub_apply,mul_sub,expect_sub_distrib] ]
  exact ha

end
end Linnik2.Arcade

end

/- ArcadeBand -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {n w : ℕ} [NeZero w]
open Linnik2.Spectral ZMod

lemma smear_mass (s : I → ZMod w) (F G : ZMod w → ℝ) :
    ev2 (smear s F - smear s G) = ∑ d, ‖symb s d‖^2 * ‖coeff F d - coeff G d‖^2 := by
  change Model.size (Model.shift s F - Model.shift s G) = _
  simp only [parseval_size,coeff_sub,coeff_shift,←mul_sub,norm_mul,mul_pow]

lemma label_mass (s : I → ZMod w) (F G : ZMod w → ℝ) :
    ev2 (label s F - label s G) = ∑ d, ‖symb s d‖^2 * ‖coeff F d - coeff G d‖^2 := by
  have he (U : ZMod w → ℝ) : label s U = smear (-s) U := by
    funext x
    simp only [label,smear,sub_eq_add_neg,Pi.neg_apply]
  simp only [he,smear_mass,symb_neg,RCLike.norm_conj]

def plus (s : I → ZMod w) (t : J → ZMod w) := fun v : I × J => s v.1 + t v.2

lemma symb_plus (s : I → ZMod w) (t : J → ZMod w) (d : ZMod w) :
    symb (plus s t) d = symb s d * symb t d := by
  simp only [symb,plus,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_mul_div_comm,
    sum_mul,mul_sum,mul_add,neg_add,AddChar.map_add_eq_mul]
  rw [sum_comm]

end
end Linnik2.Arcade

end

/- ArcadeShell -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

structure Shell (w Q : ℕ) : Prop where
  two : 2 ∣ w
  three : 3 ∣ w
  divide : Q ∣ w
  sq : Squarefree Q
  factors : Q.primeFactors = (w.primeFactors.erase 2).erase 3

omit [NeZero w] in
lemma shell_exists (h₂ : 2 ∣ w) (h₃ : 3 ∣ w) : ∃ Q, Shell w Q := by
  let P := (w.primeFactors.erase 2).erase 3
  have hs : P ⊆ w.primeFactors := (erase_subset ..).trans (erase_subset ..)
  have hd : (∏ p ∈ P, p) ∣ ∏ p ∈ w.primeFactors, p :=
    prod_dvd_prod_of_subset _ _ _ hs
  exact ⟨_,h₂,h₃,hd.trans (Nat.prod_primeFactors_dvd w),
    (fun _ hx => Nat.squarefree_prod_primeFactors w _ (hx.trans hd)),
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (hs hp))⟩

variable (s : Shell w Q)

include s
omit [NeZero w] [NeZero Q] in
lemma Shell.no2 : 2 ∉ Q.primeFactors := by simp [s.factors]
omit [NeZero w] [NeZero Q] in
lemma Shell.no3 : 3 ∉ Q.primeFactors := by simp [s.factors]

omit [NeZero Q] in
lemma Shell.all : w.primeFactors = insert 2 (insert 3 Q.primeFactors) := by
  have hh : 2 ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,s.two, NeZero.ne w⟩
  have hh' : 3 ∈ w.primeFactors.erase 2 := mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,s.three,NeZero.ne w⟩⟩
  rw [s.factors,insert_erase hh',insert_erase hh]

end
end Linnik2.Arcade

end

/- ArcadeRatio -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

lemma net_cost (w : ℕ) [NeZero w] :
    (Kiln.cost w)⁻¹ = ∏ p ∈ w.primeFactors, (1-(p:ℝ)⁻¹) := by
  have hn : (w:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hq := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors w)
  push_cast at hq
  rw [Kiln.cost,inv_div,div_eq_iff hn,mul_comm]
  exact hq

include s

lemma Shell.ratio : Kiln.cost w = 3 * Kiln.cost Q := by
  apply inv_injective
  have ne : 2 ∉ insert 3 Q.primeFactors := by simp [s.no2]
  rw [net_cost,mul_inv,net_cost,s.all,prod_insert ne,prod_insert s.no3]
  push_cast
  ring

lemma Shell.reduce_nat (m : ℕ) :
    m.Coprime w ↔ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ m.Coprime Q := by
  rw [←not_iff_not]
  simp only [not_and_or,not_not,Nat.Prime.not_coprime_iff_dvd]
  have hp (p : ℕ) (ht : p.Prime) : p ∣ w ↔ p=2 ∨ p=3 ∨ p ∣ Q := by
    have h (n : ℕ) [NeZero n] : p ∈ n.primeFactors ↔ p ∣ n := by
      simp [Nat.mem_primeFactors,ht,NeZero.ne n]
    rw [←h,←h Q,s.all,mem_insert,mem_insert]
  constructor
  · rintro ⟨p,hp',hm,hpw⟩
    rcases (hp _ hp').mp hpw with rfl|rfl|h
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    exact Or.inr (Or.inr ⟨p,hp',hm,h⟩)
  rintro (h|h|⟨p,hp',hm,h⟩)
  · exact ⟨_,Nat.prime_two,h,s.two⟩
  · exact ⟨_,Nat.prime_three,h,s.three⟩
  exact ⟨p,hp',hm,h.trans s.divide⟩

end
end Linnik2.Arcade

end

/- ArcadeReduce -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

def Shell.restrict := ZMod.castHom s.divide (ZMod Q)
def Shell.parity := ZMod.castHom s.two (ZMod 2)

lemma Shell.reduce (x : ZMod w) :
    IsUnit x ↔ s.parity x ≠ 0 ∧ color s.three x ≠ 0 ∧ IsUnit (s.restrict x) := by
  rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime,s.reduce_nat]
  simp only [Shell.parity,color,Shell.restrict,map_natCast,ZMod.isUnit_iff_coprime,
    Ne,ZMod.natCast_eq_zero_iff]

omit [NeZero w] [NeZero Q] in
lemma Shell.even_step (p q : Slot n) :
    s.parity (step p q) = 0 := by
  rw [Shell.parity,step,map_sub,map_natCast,map_natCast]
  have h (a : Slot n) : (amount a:ZMod 2) = 0 := by
    simp [amount,show (2:ZMod 2) = 0 by decide,pow_succ]
  simp only [h,sub_self]

omit [NeZero w] [NeZero Q] in
lemma Shell.restrict_step (p q : Slot n) : s.restrict (step p q) = step p q := by
  rw [Shell.restrict,step,map_sub,map_natCast,map_natCast]
  rfl

omit [NeZero w] in
lemma color_step (h : 3 ∣ w) (p q : Slot n) : color h (step p q) = step p q := by
  rw [color,step,map_sub,map_natCast,map_natCast]
  rfl

end
end Linnik2.Arcade

end

/- ArcadeProject -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

lemma mean_surj {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (f : A →* B) (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  have h (b : B) : (𝔼 x, g (f x*b)) = 𝔼 x, g (f x) := by
    obtain ⟨a,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.mulRight a) _ _ (fun x => by simp)
  have k (a : A) : (𝔼 b, g (f a*b)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.mulLeft (f a)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 b, 𝔼 x, g (f x*b) := by simp only [h,expect_const univ_nonempty]
    _ = _ := by rw [expect_comm]; simp only [k,expect_const univ_nonempty]

def Shell.project : (ZMod w)ˣ →* (ZMod 3)ˣ × (ZMod Q)ˣ :=
  (ZMod.unitsMap s.three).prod (ZMod.unitsMap s.divide)

include s
omit [NeZero w] in
lemma Shell.coprime : Nat.Coprime 3 Q := by
  rw [Nat.prime_three.coprime_iff_not_dvd]
  exact fun hd => s.no3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,NeZero.ne Q⟩)

end
end Linnik2.Arcade

end

/- ArcadePoint -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

def pick (z : ZMod 3) (p q : Slot n) : ℝ :=
  if (step p q : ZMod 3) = z then 1 else 0

theorem Shell.reduce_flag (hx : IsUnit x) (hz : color s.three x = z) (p q : Slot n) :
    flag s.three (-z) (x + step p q) =
      3 * pick z p q * white (s.restrict x + step p q) := by
  have hp : s.parity x ≠ 0 := ((s.reduce _).mp hx).1
  have h0 : z ≠ 0 := hz ▸ nz s.three hx
  have h : ∀ a b : ZMod 3, (a + b = -a ↔ b = a) := by decide
  simp only [flag,s.reduce,map_add,Shell.even_step,Shell.restrict_step,
    color_step,hz,h,add_zero]
  unfold pick white
  by_cases he : (step p q : ZMod 3) = z
  · have hh : z + z ≠ 0 := by
      rw [(h z z).mpr rfl]
      exact neg_ne_zero.mpr h0
    simp only [he,and_iff_right hp,and_iff_right hh,and_true,ite_true,mul_one,s.ratio]
    split <;> simp
  simp [he]

theorem Shell.reduce_cell (hx : IsUnit x) (p q : Slot n) (g : ZMod w → ℝ) :
    Kiln.cell g x p q = 3 * pick (color s.three x) p q *
      white (s.restrict x + step p q) * g (x + step p q) := by
  rw [flip_color (h:=s.three) rfl hx,s.reduce_flag hx rfl]

end
end Linnik2.Arcade

end

/- ArcadeSurj -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

lemma Shell.onto : Function.Surjective s.project := by
  rintro ⟨a,b⟩
  obtain ⟨r,ha,hb⟩ := Nat.chineseRemainder s.coprime a.val.val b.val.val
  have h₁ : (r:ZMod 3) = a.val :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ha).trans (ZMod.natCast_zmod_val _)
  have h₂ : (r:ZMod Q) = b.val :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hb).trans (ZMod.natCast_zmod_val _)
  have hu : IsUnit (r:ZMod (3*Q)) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right,←ZMod.isUnit_iff_coprime,
      ←ZMod.isUnit_iff_coprime,h₁,h₂]
    exact ⟨a.isUnit,b.isUnit⟩
  have hd : 3*Q ∣ w := s.coprime.mul_dvd_of_dvd_of_dvd s.three s.divide
  obtain ⟨u,hu'⟩ := ZMod.unitsMap_surjective hd hu.unit
  have ht : ZMod.castHom hd (ZMod (3*Q)) u.val = (r:ZMod (3*Q)) :=
    congrArg Units.val hu'
  have h : (u.val.val:ZMod (3*Q)) = r := by
    rw [←ht]
    exact (map_natCast (ZMod.castHom hd (ZMod (3*Q))) u.val.val).symm.trans
      (congrArg _ (ZMod.natCast_zmod_val u.val))
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  refine ⟨u,Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · change ZMod.castHom s.three (ZMod 3) u.val = _
    rw [← ZMod.natCast_zmod_val u.val,map_natCast]
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr (hh.of_dvd (dvd_mul_right _ _))).trans h₁
  change ZMod.castHom s.divide (ZMod Q) u.val = _
  rw [← ZMod.natCast_zmod_val u.val,map_natCast]
  exact ((ZMod.natCast_eq_natCast_iff ..).mpr (hh.of_dvd (dvd_mul_left _ _))).trans h₂

end
end Linnik2.Arcade

end

/- ArcadeCast -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

def Shell.lift (k : ZMod 3 → ZMod Q → ℝ) (x : ZMod w) :=
  k (color s.three x) (s.restrict x)

lemma Shell.average (k : ZMod 3 → ZMod Q → ℝ) :
    (𝔼 x : (ZMod w)ˣ, s.lift k x) = 𝔼 z : (ZMod 3)ˣ, 𝔼 b : (ZMod Q)ˣ, k z b := by
  have h := mean_surj s.project s.onto (fun t => k t.1 t.2)
  rw [←univ_product_univ,expect_product] at h
  exact h

def tile (z : ZMod 3) (b : ZMod Q) (D : ZMod Q → ℝ) (p q : Slot n) :=
  pick z p q * D (b + step p q)

theorem Shell.cell (hx : IsUnit x) (k : ZMod 3 → ZMod Q → ℝ) (p q : Slot n) :
    Kiln.cell (s.lift k) x p q =
      3 * tile (color s.three x) (s.restrict x) (white * k (-(color s.three x))) p q := by
  rw [s.reduce_cell hx,tile,lift,map_add,map_add,s.restrict_step,color_step,Pi.mul_apply,pick]
  split
  · rename_i he
    rw [he,show ∀ a : ZMod 3, a + a = -a by decide]
    ring
  simp

def gauge (v : Fin n → ℝ) (k : ZMod 3 → ZMod Q → ℝ) (z : ZMod 3) (b : ZMod Q) :=
  𝔼 p, 𝔼 q, tile z b (white * k (-z)) p q * fourMag v p q

theorem Shell.gauge (v : Fin n → ℝ) (k : ZMod 3 → ZMod Q → ℝ) (b : (ZMod w)ˣ) :
    degree v (fun a : (ZMod w)ˣ => s.lift k a) b =
      3 * Arcade.gauge v k (color s.three b) (s.restrict b) := by
  rw [degree_line,line,Arcade.gauge]
  simp only [s.cell b.isUnit,mul_assoc,mul_expect]

end
end Linnik2.Arcade

end

/- ArcadeOrient -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

def node (z : ZMod 3) (b : ZMod Q) := if z = 1 then b else -b

def orient (f : ZMod Q → ℝ) (z : ZMod 3) (b : ZMod Q) := f (node z b)

def fixed (v : Fin n → ℝ) (k : ZMod Q → ℝ) :=
  gauge v (orient k) 1

omit [NeZero Q] in
lemma step_swap (p q : Slot n) : (step q p : ZMod Q) = -step p q := by
  rw [step,step,neg_sub]

lemma pick_swap (p q : Slot n) : pick (-1) p q = pick 1 q p := by
  simp only [pick,step_swap q p,neg_inj]

lemma white_neg (b : ZMod Q) : white (-b) = white b := by simp [white]

lemma reverse (v : Fin n → ℝ) (k : ZMod Q → ℝ) (b : ZMod Q) :
    gauge v (orient k) (-1) b = fixed v k (-b) := by
  rw [fixed,gauge,gauge,expect_comm]
  refine expect_congr rfl fun q _ => expect_congr rfl fun p _ => ?_
  simp only [tile,Pi.mul_apply,pick_swap p q,step_swap p q,neg_neg,
    ←neg_add,white_neg,orient,node,ite_true,ite_eq_right (by decide : (-1:ZMod 3) ≠ 1),
    fourMag,mul_comm (twoMag v p)]

lemma orientation (hz : z ≠ 0) (v : Fin n → ℝ) (k : ZMod Q → ℝ) (b : ZMod Q) :
    gauge v (orient k) z b = fixed v k (node z b) := by
  have h : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1 := by decide
  rcases h z hz with rfl|rfl
  · rw [node,ite_eq_left rfl];rfl
  rw [node,ite_eq_right (by decide : (-1:ZMod 3) ≠ 1),reverse]

end
end Linnik2.Arcade

end

/- ArcadeFibre -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

def Shell.location (b : (ZMod w)ˣ) :=
  node (color s.three b) (s.restrict b)

omit [NeZero Q] [NeZero w] in
lemma Shell.loc_unit (b : (ZMod w)ˣ) : IsUnit (s.location b) := by
  have h : IsUnit (s.restrict b) := b.isUnit.map s.restrict
  rw [Shell.location,node]
  split <;> simp [h]

lemma Shell.loc_mean (k : ZMod Q → ℝ) :
    (𝔼 b : (ZMod w)ˣ, k (s.location b)) = 𝔼 b : (ZMod Q)ˣ, k b := by
  change (𝔼 b : (ZMod w)ˣ, s.lift (orient k) b) = _
  rw [s.average]
  conv_rhs => rw [←expect_const (univ_nonempty (α := (ZMod 3)ˣ)) (𝔼 b : (ZMod Q)ˣ, k b)]
  refine expect_congr rfl fun z _ => ?_
  by_cases h : (z:ZMod 3) = 1
  · simp only [orient,node,h,ite_true]
  refine Fintype.expect_equiv (Equiv.neg (ZMod Q)ˣ) _ _ fun b => ?_
  simp [orient,node,h]

theorem Shell.loc_degree (v : Fin n → ℝ) (k : ZMod Q → ℝ) (b : (ZMod w)ˣ) :
    degree v (fun a : (ZMod w)ˣ => k (s.location a)) b =
      3 * fixed v k (s.location b) := by
  change degree v (fun a : (ZMod w)ˣ => s.lift (orient k) a) b = _
  rw [s.gauge,orientation (nz _ b.isUnit)]
  rfl

end
end Linnik2.Arcade

end

/- ArcadeBudget -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

open Blue.Lathe Filter
open scoped Topology

def rows (n : ℕ) : ZMod Q → ℝ := fixed (1 : Fin n → ℝ) 1

lemma Shell.loc_row (n : ℕ) (b : (ZMod w)ˣ) :
    rowWeight n b = 3 * rows n (s.location b) := by
  rw [row_line,←degree_line,rows]
  exact s.loc_degree (1 : Fin n → ℝ) 1 b

include s in
lemma Shell.loc_all (n : ℕ) :
    board w (1 : Fin n → ℝ) 1 = 3 * (𝔼 b : (ZMod Q)ˣ, rows n (b:ZMod Q)) := by
  rw [←rows_total,←s.loc_mean (rows n),mul_expect]
  exact expect_congr rfl fun b _ => s.loc_row n b

def Invoice (n : ℕ) (Z : ZMod Q → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → tight v → PathRule v →
    ∃ k : ZMod Q → ℝ, (∀ b, IsUnit b → 0 < k b) ∧
    ∀ b, IsUnit b → fixed v k b ≤ (rows n b * demand v + Z b * tax n v) * k b

theorem Shell.settle {Z : ZMod Q → ℝ} (hv : Invoice n Z) :
    Needle.Verified n (fun b : (ZMod w)ˣ => 3 * Z (s.location b)) := by
  apply Needle.offer
  intro v h ha ht hp
  obtain ⟨k,hk,hl⟩ := hv v h ha ht hp
  refine ⟨fun b => k (s.location b),fun b => hk _ (s.loc_unit b), fun b => ?_⟩
  rw [s.loc_degree,budget,s.loc_row]
  exact (mul_le_mul_of_nonneg_left (hl _ (s.loc_unit b)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by ring)

end
end Linnik2.Arcade

end

/- ArcadeGoal -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open Linnik2.Blue Linnik2.Kiln
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}

variable (s : Shell w Q)

open Blue.Lathe Filter
open scoped Topology

def Reserve :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
  ∃ Z : ZMod Q → ℝ, (∀ b, IsUnit b → 0 ≤ Z b) ∧
    (𝔼 b : (ZMod Q)ˣ, Z b) ≤ 0.008335 * (𝔼 b : (ZMod Q)ˣ, rows q.factorial (b:ZMod Q)) + ε ∧
    Invoice q.factorial Z

lemma primary (q : ℕ) (hq : 3 ≤ q) : ∃ Q, Shell (rack q) Q := by
  apply shell_exists
  · exact Nat.dvd_of_mem_primeFactors (ground_two (by omega : 2 ≤ q))
  exact Nat.dvd_of_mem_primeFactors (ground_low (Nat.mem_primesLE.mpr ⟨hq,Nat.prime_three⟩))

theorem Reserve.goal (h : Reserve) : Needle.Obligation := by
  intro ε he
  filter_upwards [eventually_ge_atTop 3,h (ε/3) (by positivity)] with q hq hf
  obtain ⟨R,l⟩ := primary q hq
  let : NeZero R := ⟨l.sq.ne_zero⟩
  obtain ⟨Z,hz,hm,hi⟩ := hf R l
  refine ⟨_,fun b => mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (hz _ (l.loc_unit b)), ?_,l.settle hi⟩
  rw [←mul_expect,l.loc_mean,l.loc_all]
  linarith only [hm]

end
end Linnik2.Arcade

end

/- AvenueBasic -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

def spark (i : Fin n) : ZMod Q := (2:ZMod Q)^(i.val+1)

lemma slot_spark (h : r ∣ Q) (a : ℕ) (i : Fin n) :
    slotChar r a (spark (Q:=Q) i) = orbitChar n r a i ^ 2 := by
  rw [spark,pow_succ,mul_two,slotChar_add h,slotChar_two h,sq]

lemma spark_mean [NeZero n] (h : r ∣ Q) (ho : Odd r) (ht : 2^n ≡ 1 [MOD r]) (a : ℕ) :
    (𝔼 i : Fin n, slotChar r a (spark (Q:=Q) i)) = oddOrbitLimit r a := by
  simp only [slot_spark h,orbitChar_square ho ht]

lemma slot_dvd (hr : r ∣ Q) (ht : t ∣ Q) (ha : a ∈ openNumerators r)
    (he : ∀ x : ZMod Q, slotChar r a x = slotChar t b x) : r ∣ t := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  let : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) ht⟩
  have e := he t
  rw [slotChar_std hr,slotChar_std ht,map_natCast,map_natCast,ZMod.natCast_self,
    mul_zero,AddChar.map_zero_eq_one,←AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=r)),
    ZMod.injective_stdAddChar.eq_iff,←Nat.cast_mul,ZMod.natCast_eq_zero_iff] at e
  exact (mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left e

lemma slot_eq (hr : r ∣ Q) (ha : a ∈ openNumerators r) (hb : b ∈ openNumerators r)
    (he : ∀ x : ZMod Q, slotChar r a x = slotChar r b x) : a = b := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  have e := he 1
  rw [slotChar_std hr,slotChar_std hr,map_one,mul_one,mul_one,
    ZMod.injective_stdAddChar.eq_iff,ZMod.natCast_eq_natCast_iff] at e
  change a % r = b % r at e
  exact (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)).symm.trans
    (e.trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)))

end
end Linnik2.Arcade

end

/- AvenueOrth -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

def signal (h : r ∣ Q) (a : ℕ) : AddChar (ZMod Q) ℂ :=
  ⟨slotChar r a, by
    let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h⟩
    rw [slotChar_std h,map_zero,mul_zero,AddChar.map_zero_eq_one], slotChar_add h a⟩

lemma orth (hr : r ∣ Q) (ht : t ∣ Q) (ha : a ∈ openNumerators r)
    (hb : b ∈ openNumerators t) :
    (𝔼 x : ZMod Q, slotChar r a x * conj (slotChar t b x)) =
    if r = t ∧ a = b then 1 else 0 := by
  have h : signal ht b = signal hr a ↔ r = t ∧ a = b := by
    constructor
    · intro eq
      have e : ∀ x : ZMod Q, slotChar r a x = slotChar t b x := DFunLike.ext_iff.mp eq.symm
      obtain rfl := Nat.dvd_antisymm (slot_dvd hr ht ha e) (slot_dvd ht hr hb fun x => (e x).symm)
      exact ⟨rfl,slot_eq hr ha hb e⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have e := AddChar.wInner_cWeight_eq_boole (signal ht b) (signal hr a)
  simp only [RCLike.wInner_cWeight_eq_expect,RCLike.inner_apply,h] at e
  exact e

end
end Linnik2.Arcade

end

/- AvenueRecover -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

def synth (Q : ℕ) [NeZero Q] (c : ℕ → ℕ → ℂ) (x : ZMod Q) :=
  ∑ t ∈ Q.divisors, ∑ b ∈ openNumerators t, c t b * slotChar t b x

lemma recover (hr : r ∈ Q.divisors) (ha : a ∈ openNumerators r) (c : ℕ → ℕ → ℂ) :
    (𝔼 x : ZMod Q, synth Q c x * conj (slotChar r a x)) = c r a := by
  simp only [synth,sum_mul,mul_assoc,expect_sum_comm,←mul_expect]
  rw [sum_eq_single_of_mem r hr]
  · rw [sum_eq_single_of_mem a ha]
    · rw [orth (Nat.dvd_of_mem_divisors hr) (Nat.dvd_of_mem_divisors hr) ha ha,ite_eq_left (by simp),
        mul_one]
    intro b hb hn
    rw [orth (Nat.dvd_of_mem_divisors hr) (Nat.dvd_of_mem_divisors hr) hb ha,
      ite_eq_right (by simp [hn]),mul_zero]
  intro t ht hn
  refine sum_eq_zero fun b hb => ?_
  rw [orth (Nat.dvd_of_mem_divisors ht) (Nat.dvd_of_mem_divisors hr) hb ha,
    ite_eq_right (by simp [hn]),mul_zero]

lemma synth_norm (Q : ℕ) [NeZero Q] (c : ℕ → ℕ → ℂ) :
    (𝔼 x : ZMod Q, ‖synth Q c x‖^2) = ∑ t ∈ Q.divisors, ∑ b ∈ openNumerators t, ‖c t b‖^2 := by
  apply Complex.ofReal_injective
  rw [show ((𝔼 x : ZMod Q, ‖synth Q c x‖^2 : ℝ):ℂ) =
    𝔼 x : ZMod Q, ((‖synth Q c x‖^2:ℝ):ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
  simp only [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,Complex.ofReal_sum]
  have decomp (x : ZMod Q) : conj (synth Q c x) =
      ∑ t ∈ Q.divisors, ∑ b ∈ openNumerators t, conj (c t b) * conj (slotChar t b x) := by
    simp only [synth,map_sum,map_mul]
  simp only [decomp,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun t ht => sum_congr rfl fun b hb => ?_
  rw [←recover ht hb c,expect_mul]
  exact expect_congr rfl fun x _ => by ring

end
end Linnik2.Arcade

end

/- AvenueEnergy -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

def charge (r : ℕ) := ((ArithmeticFunction.moebius r:ℂ)/(r.totient:ℂ))

lemma charge_norm (hs : Squarefree r) : ‖charge r‖ = 1/(r.totient:ℝ) := by
  rw [charge,ArithmeticFunction.moebius_apply_of_squarefree hs,Int.cast_pow,Int.cast_neg,
    Int.cast_one,norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]

def compose (Q : ℕ) [NeZero Q] (S : Finset ℕ) (u : ℕ → ℕ → ℂ) :=
  synth Q (fun r a => if r ∈ S then charge r * u r a else 0)

def energy (u : ℕ → ℕ → ℂ) (r : ℕ) : ℝ :=
  (∑ a ∈ openNumerators r, ‖u r a‖^2) / (r.totient:ℝ)^2

lemma exact_energy (hs : Squarefree Q) {S : Finset ℕ} (hd : S ⊆ Q.divisors)
    (u : ℕ → ℕ → ℂ) :
    (𝔼 x : ZMod Q, ‖compose Q S u x‖^2) = ∑ r ∈ S, energy u r := by
  rw [compose,synth_norm]
  have eq : Q.divisors.filter (· ∈ S) = S := by
    ext z
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hz => hd hz
  rw [←eq, sum_filter,eq]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : r ∈ S
  · rw [ite_eq_left h,energy,Finset.sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [ite_eq_left h,norm_mul,charge_norm (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)),
      mul_pow,div_pow,one_pow,div_mul_eq_mul_div,one_mul]
  simp [h]

def tone (j k r a : ℕ) := oddOrbitLimit r a ^ j * conj (oddOrbitLimit r a) ^ k

lemma tone_energy (j k r : ℕ) : energy (tone j k) r = tailMoment r (j+k) := by
  simp only [energy,tailMoment,AliasPack.prim,tone,norm_mul,norm_pow,Complex.norm_conj,← pow_add,
    ← pow_mul,mul_comm 2]

end
end Linnik2.Arcade

end

/- AvenueTwist -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

variable {I : Type} [Fintype I]

def weight (s : I → ZMod Q) (r a : ℕ) := 𝔼 i, slotChar r a (s i)

lemma compose_twist (S : Finset ℕ) (u : ℕ → ℕ → ℂ) (s : I → ZMod Q) (x : ZMod Q) :
    (𝔼 i, compose Q S u (x+s i)) = compose Q S (u * weight s) x := by
  simp only [compose,synth,expect_sum_comm]
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  by_cases h : r ∈ S
  · simp only [ite_eq_left h,slotChar_add (Nat.dvd_of_mem_divisors hr),←mul_expect,Pi.mul_apply,weight]
    ring
  simp [h]

lemma weight_neg (s : I → ZMod Q) (hr : r ∣ Q) (a : ℕ) :
    weight (-s) r a = conj (weight s r a) := by
  have e (x : ZMod Q) : slotChar r a (-x) = conj (slotChar r a x) := by
    let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
    rw [slotChar_std hr,map_neg,mul_neg,AddChar.map_neg_eq_conj,slotChar_std hr]
  simp only [weight,Pi.neg_apply,e,expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

lemma compose_congr (S : Finset ℕ) {u v : ℕ → ℕ → ℂ}
    (h : ∀ r ∈ Q.divisors, ∀ a ∈ openNumerators r, u r a = v r a) :
    compose Q S u = compose Q S v := by
  funext x
  unfold compose synth
  refine sum_congr rfl fun r hr => sum_congr rfl fun a ha => ?_
  simp only [h r hr a ha]

lemma complete (hs : Squarefree Q) (x : ZMod Q) :
    compose Q Q.divisors (tone 0 0) x = (baseWeight Q x:ℂ) := by
  rw [baseWeight_fourier hs]
  unfold compose synth
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  simp only [ite_eq_left hr,tone,pow_zero,mul_one,charge]

end
end Linnik2.Arcade

end

/- AvenueCrop -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

lemma crop (hs : S ⊆ Q.divisors) (u : ℕ → ℕ → ℂ) (x : ZMod Q) :
    compose Q S u x =
    ∑ r ∈ S, ∑ a ∈ openNumerators r, charge r * u r a * slotChar r a x := by
  have he : Q.divisors.filter (· ∈ S) = S := by
    ext y
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => hs h
  rw [←he,sum_filter,he]
  unfold compose synth
  refine sum_congr rfl fun r _ => ?_
  by_cases h : r ∈ S <;> simp [h]

lemma crop_sub (hs : S ⊆ Q.divisors) (u : ℕ → ℕ → ℂ) (x : ZMod Q) :
    compose Q (Q.divisors \ S) u x =
      compose Q Q.divisors u x - compose Q S u x := by
  rw [crop sdiff_subset,crop (Subset.refl _),crop hs,eq_sub_iff_add_eq,sum_sdiff hs]

variable {s : ℕ}

lemma slot_cast [NeZero s] (h : s ∣ Q) (hr : r ∣ s) (a : ℕ) (x : ZMod Q) :
    slotChar r a (ZMod.castHom h (ZMod s) x) = slotChar r a x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,slotChar_natCast hr,slotChar_natCast (hr.trans h)]

lemma crop_base [NeZero s] (h : s ∣ Q) (hs : Squarefree s) (x : ZMod Q) :
    compose Q s.divisors (tone 0 0) x =
      (baseWeight s (ZMod.castHom h (ZMod s) x):ℂ) := by
  rw [crop (Nat.divisors_subset_of_dvd (NeZero.ne Q) h),baseWeight_fourier hs]
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  simp only [tone,pow_zero,mul_one,slot_cast h (Nat.dvd_of_mem_divisors hr),charge]

end
end Linnik2.Arcade

end

/- AvenueWalk -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

variable [NeZero n] {s : ℕ} {l : ℕ}

structure Wide (Q n : ℕ) : Prop where
  sq : Squarefree Q
  odd : Odd Q
  cycle : 2^n ≡ 1 [MOD Q]

variable (w : Wide Q n)
include w

lemma Wide.fwd (S : Finset ℕ) (j k : ℕ) (x : ZMod Q) :
    (𝔼 i : Fin n, compose Q S (tone j k) (x+spark i)) =
    compose Q S (tone (j+1) k) x := by
  rw [compose_twist]
  refine congrFun (compose_congr S ?_) _
  intro r hr a _
  have hd := Nat.dvd_of_mem_divisors hr
  change tone j k r a * weight spark r a = tone (j+1) k r a
  rw [weight,spark_mean hd (Odd.of_dvd_nat w.odd hd) (w.cycle.of_dvd hd),tone,tone,pow_succ]
  ring

lemma Wide.rev (S : Finset ℕ) (j k : ℕ) (x : ZMod Q) :
    (𝔼 i : Fin n, compose Q S (tone j k) (x-spark i)) =
    compose Q S (tone j (k+1)) x := by
  have e := compose_twist S (tone j k) (-(spark (Q:=Q) (n:=n))) x
  simp only [Pi.neg_apply,←sub_eq_add_neg] at e
  rw [e]
  refine congrFun (compose_congr S ?_) _
  intro r hr a _
  have hd := Nat.dvd_of_mem_divisors hr
  simp only [Pi.mul_apply]
  rw [weight_neg spark hd,weight,
    spark_mean hd (Odd.of_dvd_nat w.odd hd) (w.cycle.of_dvd hd),tone,tone,pow_succ]
  ring

end
end Linnik2.Arcade

end

/- AvenueDrift -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

variable [NeZero n] {s : ℕ} {l : ℕ}

def push (n : ℕ) (D : ZMod Q → ℝ) (x : ZMod Q) := 𝔼 i : Fin n, D (x+spark i)
def pullback (n : ℕ) (D : ZMod Q → ℝ) (x : ZMod Q) := 𝔼 i : Fin n, D (x-spark i)
def drift (n j k : ℕ) (D : ZMod Q → ℝ) := (push n)^[j] ((pullback n)^[k] D)

omit [NeZero Q] in
lemma drift_fwd (n j k : ℕ) (D : ZMod Q → ℝ) :
    drift n (j+1) k D = push n (drift n j k D) := Function.iterate_succ_apply' _ _ _

omit [NeZero Q] in
lemma drift_rev (n k : ℕ) (D : ZMod Q → ℝ) :
    drift n 0 (k+1) D = pullback n (drift n 0 k D) := Function.iterate_succ_apply' _ _ _

variable (w : Wide Q n)
include w
lemma Wide.develop (S : Finset ℕ) (D : ZMod Q → ℝ)
    (hd : ∀ x : ZMod Q, (D x:ℂ) = compose Q S (tone 0 0) x)
    (j k : ℕ) (x : ZMod Q) :
    (drift n j k D x:ℂ) = compose Q S (tone j k) x := by
  induction j generalizing x with
  | zero =>
    induction k generalizing x with
    | zero => exact hd _
    | succ k ih =>
      rw [drift_rev,←w.rev]
      exact (show ((pullback n (drift n 0 k D) x:ℝ):ℂ) =
        𝔼 i : Fin n, (drift n 0 k D (x-spark i):ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _).trans
          (expect_congr rfl fun _ _ => ih _)
  | succ j ih =>
    rw [drift_fwd,←w.fwd]
    exact (show ((push n (drift n j k D) x:ℝ):ℂ) =
      𝔼 i : Fin n, (drift n j k D (x+spark i):ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _).trans
        (expect_congr rfl fun _ _ => ih _)

end
end Linnik2.Arcade

end

/- AvenueMass -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

variable [NeZero n] {s : ℕ} {l : ℕ}

variable (w : Wide Q n)
include w

theorem Wide.mass (hs : S ⊆ Q.divisors) (D : ZMod Q → ℝ)
    (hd : ∀ x : ZMod Q, (D x:ℂ) = compose Q S (tone 0 0) x) (j k : ℕ) :
    (𝔼 x : ZMod Q, (drift n j k D x)^2) = ∑ r ∈ S, tailMoment r (j+k) := by
  have e := exact_energy w.sq hs (tone j k)
  simp only [tone_energy,←w.develop S D hd,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  exact e

def residual [NeZero s] (h : s ∣ Q) (x : ZMod Q) :=
  baseWeight Q x - baseWeight s (ZMod.castHom h (ZMod s) x)

theorem Wide.residual_mass [NeZero s] (h : s ∣ Q) (j k : ℕ) :
    (𝔼 x : ZMod Q, (drift n j k (residual h) x)^2) =
      ∑ r ∈ Q.divisors \ s.divisors, tailMoment r (j+k) := by
  have hd := Nat.divisors_subset_of_dvd (NeZero.ne Q) h
  refine w.mass sdiff_subset _ (fun x => ?_) _ _
  rw [residual,Complex.ofReal_sub,crop_sub hd,complete w.sq,crop_base h (w.sq.squarefree_of_dvd h)]

end
end Linnik2.Arcade

end

/- AvenueRange -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k : ℕ} [NeZero Q]

variable {S : Finset ℕ} {u : ℕ → ℕ → ℂ}

variable [NeZero n] {s : ℕ} {l : ℕ}

variable (w : Wide Q n)
include w

omit [NeZero n] [NeZero Q] in
theorem Wide.prime_to_two (hd : S ⊆ Q.divisors) :
    ∀ r ∈ S, Odd r ∧ Squarefree r := fun _ hr =>
  ⟨Odd.of_dvd_nat w.odd (Nat.dvd_of_mem_divisors (hd hr)),
   w.sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (hd hr))⟩

omit [NeZero n] [NeZero Q] in
theorem Wide.total (hd : S ⊆ Q.divisors) {v : ℕ} (hv : 1 ≤ v) :
    (∑ r ∈ S, tailMoment r v) ≤ 1.27915 :=
  (sum_le_sum (fun r _ => tailMoment_mono r hv)).trans (k11 S (w.prime_to_two hd))

omit [NeZero n] [NeZero Q] in
theorem Wide.rest (h : s ∣ Q) {v : ℕ} (hv : 1 ≤ v) :
    (∑ r ∈ Q.divisors \ s.divisors, tailMoment r v) ≤
      1.27915 - ∑ r ∈ s.divisors, tailMoment r 1 := by
  apply (sum_le_sum (fun r _ => tailMoment_mono r hv)).trans
  rw [le_sub_iff_add_le,sum_sdiff (Nat.divisors_subset_of_dvd w.sq.ne_zero h)]
  exact w.total (Subset.refl _) le_rfl

theorem Wide.difference [NeZero s] (h : s ∣ Q) {j k : ℕ} (hv : 1 ≤ j+k) :
    (𝔼 x : ZMod Q, (drift n j k (residual h) x)^2) ≤
      1.27915 - ∑ r ∈ s.divisors, tailMoment r 1 := by
  rw [w.residual_mass h]
  exact w.rest h hv

end
end Linnik2.Arcade

end

/- AvenueDigits -/
section
/- A separate table for the primitive second moment. Each digit is the orbit
length times the sum over reduced numerators. The only facts used about
these candidate digits are obtained by exact divisor sums below. -/

namespace Linnik2.Avenue
open Finset GBLin.AliasPack
open scoped BigOperators Classical

def replay (q : ℕ) : Bool := !good q ||
  (((divs q).map fun d => ord q / ord d * digit d).sum == q)

def row (q : ℕ) : ℕ := digit q * 100000000000000 / (ord q * tot q ^ 2)

def tile (j : ℕ) : Bool := (List.range 128).all fun i => replay (2 * (128 * j + i) + 1)

theorem sound : (List.range 64).all tile = true := by decide +kernel

def invoice (q : ℕ) : ℕ := if good q then row q else 0

theorem total : run (fun i => run (fun j => invoice (128 * i + j)) 128) 128 = 127724975373251 := by
  decide +kernel

end Linnik2.Avenue

end

/- AvenueOrder -/
section
namespace Linnik2.Avenue
open Finset GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {q d n : ℕ}

lemma checked (hg : good q = true) :
    ((divs q).map fun d => ord q / ord d * digit d).sum = q := by
  have hq := (good_iff q).mp hg
  let i := q / 2
  have h := List.all_eq_true.mp sound (i/128) (List.mem_range.mpr (by unfold i; omega))
  have e := List.all_eq_true.mp h (i % 128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 2 * (128 * (i/128) + i % 128) + 1 = q := by
    have ho := Nat.odd_iff.mp hq.2.1
    unfold i
    omega
  simpa only [eq,replay,hg,Bool.not_true,Bool.false_or,beq_iff_eq] using e

lemma sum_equation (hg : good q = true) :
    (∑ d ∈ q.divisors, prim d 1 * (ord q:ℝ)) =
      ∑ d ∈ q.divisors, ((ord q / ord d : ℕ):ℝ) * (digit d:ℝ) := by
  have ho := ((good_iff q).mp hg).2.1
  have h := checked hg
  rw [← List.sum_toFinset _ (divs_nodup hg),divs_eq hg] at h
  rw [←sum_mul,←raw_eq_sum ho,raw_one ho (ord_eq hg),div_mul_cancel₀ _ (by
    exact_mod_cast (ord_positive hg).ne')]
  exact_mod_cast h.symm

lemma raw_digit (hg : good q = true) : prim q 1 * (ord q:ℝ) = digit q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hq := ((good_iff q).mp hg).2.1.pos
    have h := sum_equation hg
    have hm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hq.ne'⟩
    have e : (∑ d ∈ q.divisors.erase q, prim d 1 * (ord q:ℝ)) =
        ∑ d ∈ q.divisors.erase q, ((ord q / ord d : ℕ):ℝ) * (digit d:ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨ne,hd⟩ := mem_erase.mp hd
      have dv := Nat.dvd_of_mem_divisors hd
      obtain ⟨hdg,hdv⟩ := good_dvd hg dv
      rw [←ih d ((Nat.le_of_dvd hq dv).lt_of_ne ne) hdg,mul_left_comm,
        ←Nat.cast_mul,Nat.div_mul_cancel hdv]
    rw [←add_sum_erase _ _ hm,←add_sum_erase _ _ hm,e,Nat.div_self (ord_positive hg),
      Nat.cast_one,one_mul] at h
    exact add_right_cancel h

open GoldbachLiLiuFourier

lemma partition (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range 128, f (128*i+j)) = ∑ q ∈ range (128*m), f q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

lemma sum_floor : (∑ q ∈ oddSquarefreeDenominators 16383, row q) = 127724975373251 := by
  rw [←total,head_eq,sum_filter]
  simp only [run_sum]
  exact (partition invoice 128).symm

end
end Linnik2.Avenue

end

/- AvenueFloor -/
section
namespace Linnik2.Avenue
open Finset GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {q d n : ℕ}

open GoldbachLiLiuFourier GBLin.Alias

lemma lower_row (hg : good q = true) :
    (row q:ℝ) ≤ tailMoment q 1 * 100000000000000 := by
  have ho := ord_positive hg
  have hp : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr ((good_iff q).mp hg).2.1.pos
  have he := Nat.div_mul_le_self (digit q * 100000000000000) (ord q * tot q^2)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ord q * (tot q:ℝ)^2 from by positivity)
  calc
    _ ≤ (digit q:ℝ) * 100000000000000 := by unfold row; exact_mod_cast he
    _ = _ := by rw [←raw_digit hg,tailMoment,tot_eq hg]; field_simp

theorem head_lower :
    (1.27724975373251:ℝ) ≤ ∑ q ∈ oddSquarefreeDenominators 16383, tailMoment q 1 := by
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 100000000000000)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum (fun q h => lower_row (mem_filter.mp (show q ∈ (range 16384).filter (fun q => good q) by rw [←head_eq]; exact h)).2))
  rw [←Nat.cast_sum,sum_floor]
  norm_num

end
end Linnik2.Avenue

end

/- AvenueTail -/
section
namespace Linnik2.Avenue
open Finset GBLin.AliasPack
open scoped BigOperators Classical
noncomputable section
variable {q d n : ℕ}

open GoldbachLiLiuFourier GBLin.Alias

variable {S : Finset ℕ}
theorem tail (h : ∀ r ∈ S, Odd r ∧ Squarefree r)
    (ht : ∀ r ∈ S, 16384 ≤ r) :
    (∑ r ∈ S, tailMoment r 1) ≤ 0.00190024626749 := by
  let F := oddSquarefreeDenominators 16383
  have hd : Disjoint S F := by
    refine disjoint_left.mpr fun r hr hf => ?_
    have hs := (mem_Icc.mp (mem_filter.mp hf).1).2
    have hl := ht r hr
    omega
  have hu := k11 (S ∪ F) (by
    intro r hr
    rcases mem_union.mp hr with hs|hf
    · exact h r hs
    exact (mem_filter.mp hf).2.symm)
  rw [sum_union hd] at hu
  linarith only [hu, head_lower]

theorem remaining (h : ∀ r ∈ S, Odd r ∧ Squarefree r)
    (ht : ∀ r ∈ S, 16384 ≤ r) {j : ℕ} (hj : 1 ≤ j) :
    (∑ r ∈ S, tailMoment r j) ≤ 0.00190024626749 :=
  (sum_le_sum (fun r _ => tailMoment_mono r hj)).trans (tail h ht)

end
end Linnik2.Avenue

end

/- AzaleaCone -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

def shell (v : I → ℂ) : I → I → ℂ := fun i j => conj (v i) * v j

inductive Good : (I → I → ℂ) → Prop
 | zero : Good 0
 | shell (v : I → ℂ) : Good (Azalea.shell v)
 | add {A B : I → I → ℂ} (hA : Good A) (hB : Good B) : Good (A+B)

omit [Fintype I] in
lemma Good.times (h : Good K) (q : Good D) : Good (K*D) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ x y => rw [add_mul];exact .add x y
  | shell w =>
    induction q with
    | zero => rw [mul_zero];exact .zero
    | add _ _ x y => rw [mul_add];exact .add x y
    | shell v =>
      convert Good.shell (w*v) using 1
      funext i j
      simp only [Azalea.shell,Pi.mul_apply,map_mul]
      ring

omit [Fintype I] in
lemma Good.one : Good (1 : I → I → ℂ) := by
  convert Good.shell (1 : I → ℂ) using 1
  ext i j; simp [Azalea.shell]

omit [Fintype I] in
lemma Good.power (h : Good K) (n : ℕ) : Good (K^n) := by
  induction n with
  | zero => rw [pow_zero];exact .one
  | succ n ih => rw [pow_succ]; exact ih.times h

omit [Fintype I] in
lemma Good.scale (h : Good K) (ha : 0 ≤ a) : Good (a • K) := by
  induction h with
  | zero => rw [smul_zero];exact .zero
  | add _ _ x y => rw [smul_add];exact .add x y
  | shell v =>
    convert Good.shell (fun i => (↑(Real.sqrt a) : ℂ)*v i) using 1
    funext i j
    simp only [Azalea.shell,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    have hx : (↑(Real.sqrt a) : ℂ)^2 = ↑a := by exact_mod_cast Real.sq_sqrt ha
    linear_combination -(conj (v i) * v j) * hx

omit [Fintype I] [Fintype J] in
lemma Good.sum (s : Finset J) (A : J → I → I → ℂ) (h : ∀ j ∈ s, Good (A j)) :
    Good (∑ j ∈ s, A j) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact .zero
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih (fun k hk => h k (mem_insert_of_mem hk)))

omit [Fintype I] in
lemma Good.mid (h₁ : Good (D+K)) (h₂ : Good (D-K)) : Good D := by
  have h := (h₁.add h₂).scale (show (0:ℝ) ≤ 1/2 by norm_num)
  convert h using 1
  funext i j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Complex.real_smul]
  push_cast
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaOrder -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

omit [Fintype I] in
lemma Good.increase (h : Good D) (q : Good (K-D)) (n : ℕ) : Good (K^n-D^n) := by
  induction n with
  | zero => simp only [pow_zero,sub_self];exact .zero
  | succ n ih =>
    have hk : Good K := by simpa only [sub_add_cancel] using q.add h
    rw [pow_succ,pow_succ,show K^n*K-D^n*D = (K^n-D^n)*K+D^n*(K-D) by ring]
    exact (ih.times hk).add ((h.power _).times q)

omit [Fintype I] in
lemma Good.pair (h : Good (D+K)) (q : Good (D-K)) (n : ℕ) :
    Good (D^n+K^n) ∧ Good (D^n-K^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self];exact ⟨Good.one.add .one,.zero⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have halve (P R : I → I → ℂ) (hp : Good P)
        (he : P = R+R) : Good R := by
      have hh := hp.scale (show (0:ℝ) ≤ 1/2 by norm_num)
      rw [he,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh
      exact hh
    exact ⟨halve _ _ ((ih.1.times h).add (ih.2.times q)) (by ring),
      halve _ _ ((ih.1.times q).add (ih.2.times h)) (by ring)⟩

def form (K : I → I → ℂ) (u : I → ℂ) :=
  ∑ i, ∑ j, (K i j * conj (u i) * u j).re

lemma form_add (K D : I → I → ℂ) (u : I → ℂ) :
    form (K+D) u = form K u+form D u := by
  simp only [form,Pi.add_apply,add_mul,Complex.add_re,sum_add_distrib]

lemma form_sub (K D : I → I → ℂ) (u : I → ℂ) :
    form (K-D) u = form K u-form D u := by
  simp only [form,Pi.sub_apply,sub_mul,Complex.sub_re,sum_sub_distrib]

lemma form_shell (u f : I → ℂ) :
    form (shell u) f = ‖∑ i, u i * f i‖^2 := by
  have ha (z : ℂ) : ‖z‖^2 = (conj z*z).re := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [ha]
  simp only [map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum,form,shell]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

lemma Good.nonneg (h : Good K) (u : I → ℂ) : 0 ≤ form K u := by
  induction h with
  | zero => simp [form]
  | shell v => rw [form_shell]; exact sq_nonneg _
  | add _ _ i j => rw [form_add];exact add_nonneg i j

lemma form_le (h : Good (D-K)) (u : I → ℂ) : form K u ≤ form D u := by
  simpa only [form_sub,sub_nonneg] using h.nonneg u

end
end Linnik2.Finch.Azalea

end

/- AzaleaNorm -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

def act (K : I → I → ℂ) (u : I → ℂ) (i : I) := ∑ j, K i j * u j

lemma act_pair (K : I → I → ℂ) (u f : I → ℂ) :
    hit K u f = ∑ i, u i * act K f i := by
  simp only [hit,act,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma self_hit (K : I → I → ℂ) (f : I → ℂ) :
    ‖hit K (fun i => conj (act K f i)) f‖ = energy (act K f) := by
  rw [act_pair]
  have h (x : ℂ) : conj x*x = ↑(‖x‖^2) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [h,←Complex.ofReal_sum]
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg (energy_nn _))

lemma bound_energy (hK : Bound Set.univ Set.univ K 1) (f : I → ℂ) :
    energy (act K f) ≤ energy f := by
  have h := hK (fun i => conj (act K f i)) f (fun _ _ => trivial) (fun _ _ => trivial)
  rw [self_hit,one_mul] at h
  have he : ell (fun i => conj (act K f i)) = ell (act K f) := by
    simp [ell,energy]
  rw [he] at h
  rw [←ell_sq] at h
  rw [←ell_sq,←ell_sq f]
  exact pow_le_pow_left₀ (ell_nn _) (by
    by_cases ht : ell (act K f) = 0
    · rw [ht];exact ell_nn _
    · rw [sq] at h
      exact le_of_mul_le_mul_left h ((ell_nn _).lt_of_ne (Ne.symm ht))) 2

lemma make_bound {S T : Set I} (hr : 0 ≤ r)
    (h : ∀ f, On T f → energy (act K f) ≤ r^2 * energy f) : Bound S T K r := by
  intro w f _ hf
  rw [act_pair,mul_right_comm r]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hr (ell_nn _)) (ell_nn _))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖w i‖) (fun i => ‖act K f i‖)).trans ?_
  rw [mul_pow,mul_pow,ell_sq,ell_sq]
  exact (mul_le_mul_of_nonneg_left (h f hf) (energy_nn w)).trans_eq (by ring)

end
end Linnik2.Finch.Azalea

end

/- AzaleaTwist -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def turn (U : ZMod N → ZMod N → ZMod N → ℂ) (x y t : ZMod N) :=
  U (y+t-x) y t

def flipH (h : ZMod N → ℂ) (u : ZMod N) := conj (h (-u))

def pad (v h : ZMod N → ℂ) (x y : ZMod N) := v y * h (x-y)

def fee (U : ZMod N → ZMod N → ZMod N → ℂ) (v h : ZMod N → ℂ) :=
  ∑ x, form (U x) (pad v h x)

omit [NeZero N] in
lemma turn_pow (U : ZMod N → ZMod N → ZMod N → ℂ) (n : ℕ) :
    turn (U^n) = turn U^n := by
  funext x y t
  simp only [turn,Pi.pow_apply]

lemma fee_le (hU : ∀ x, Good (V x - U x)) (v h : ZMod N → ℂ) :
    fee U v h ≤ fee V v h :=
  sum_le_sum fun x _ => form_le (hU x) _

lemma fee_turn (U : ZMod N → ZMod N → ZMod N → ℂ) (v h : ZMod N → ℂ) :
    fee U v h = fee (turn U) v (flipH h) := by
  simp only [fee,form]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.subLeft (y+t)) _ _ fun x => ?_
  simp only [pad,turn,flipH,Equiv.subLeft_apply,sub_sub_cancel,
    show -(y+t-x-y)=x-t by abel,show -(y+t-x-t)=x-y by abel,
    map_mul,starRingEnd_self_apply]
  congr 1
  ring

lemma tone_flipH (h : ZMod N → ℂ) : flipH (tone h) = tone (fun x => conj (h x)) := by
  have hav (u : ZMod N → ℂ) : conj (𝔼 i, u i) = 𝔼 i, conj (u i) := by
    simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  have he (i : ZMod N) : conj (stdAddChar (-i)) = stdAddChar i := by
    rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,
      starRingEnd_self_apply]
  funext i
  unfold flipH tone
  rw [hav]
  exact expect_congr rfl fun x _ => by rw [map_mul,neg_mul,he]

end
end Linnik2.Finch.Azalea

end

/- AzaleaFees -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def site (P : ZMod N → ZMod N → ℂ) : ZMod N → ZMod N → ZMod N → ℂ :=
  fun x => shell (P x)

omit [NeZero N] in
lemma site_pow (P : ZMod N → ZMod N → ℂ) (n : ℕ) : site (P^n) = site P ^ n := by
  funext x y t
  simp only [site,shell,Pi.pow_apply,map_pow,mul_pow]

lemma fee_shell (P : ZMod N → ZMod N → ℂ) (v h : ZMod N → ℂ) :
    fee (site P) v h = energy (act (fun x y => P x y * h (x-y)) v) := by
  simp only [fee,site,form_shell,energy,act,pad]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  refine sum_congr rfl fun y _ => ?_
  ring

lemma fee_flat (hd : Good D₀) (v : ZMod N → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) :
    fee (fun _ => D₀) v (tone h) ≤ ∑ y, (D₀ y y).re * ‖v y‖^2 := by
  induction hd with
  | zero => simp [fee,form]
  | add _ _ ha hb =>
    simp only [fee,form_add,Pi.add_apply,Complex.add_re,add_mul,sum_add_distrib]
    exact add_le_add ha hb
  | shell w =>
    rw [show (fun _ : ZMod N => shell w) = site (fun _ => w) by rfl,fee_shell]
    have hb := bound_energy (Admits.bound (Finch.init Set.univ Set.univ) hh) (w*v)
    have ha : act (fun x y => w y * tone h (x-y)) v =
        act (fun x y => (1 : ZMod N → ZMod N → ℂ) x y * tone h (x-y)) (w*v) := by
      funext x
      simp only [act,Pi.mul_apply,Pi.one_apply,one_mul]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [ha]
    apply hb.trans_eq
    simp only [energy,Pi.mul_apply,norm_mul,mul_pow,shell]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end
end Linnik2.Finch.Azalea

end

/- AzaleaPass -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

structure Cert (T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ)
    (U : ZMod N → ZMod N → ZMod N → ℂ) (D : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop where
  cost : 0 ≤ r
  first : ∀ x, Good (U x - site Q x)
  plus : ∀ x, Good (D + turn U x)
  minus : ∀ x, Good (D - turn U x)
  diag : ∀ y ∈ T, ‖D y y‖ ≤ r^2

theorem Cert.charge (c : Cert T Q U D₀ r) (hh : ∀ x, ‖h x‖ ≤ 1) (n : ℕ)
    (hv : On T v) :
    energy (act (fun x y => Q x y ^ n * tone h (x-y)) v) ≤ (r^n)^2 * energy v := by
  have hu (x : ZMod N) : Good (U x ^ n - site Q x ^ n) :=
    Good.increase (Good.shell (Q x)) (c.first x) _
  have hd : Good D₀ := Good.mid (c.plus 0) (c.minus 0)
  have hk (x : ZMod N) : Good (D₀ ^ n - turn U x ^ n) :=
    (Good.pair (c.plus x) (c.minus x) _).2
  have he : energy (act (fun x y => Q x y ^ n * tone h (x-y)) v) =
      fee (site Q ^ n) v (tone h) := by
    rw [←site_pow,fee_shell]
    simp only [Pi.pow_apply]
  rw [he]
  refine (fee_le (U:=site Q^n) (V:=U^n) (by simpa only [Pi.pow_apply] using hu) v _).trans ?_
  rw [fee_turn,turn_pow,tone_flipH]
  refine (fee_le (V:=fun _ => D₀^n) (by simpa only [Pi.pow_apply] using hk) v _).trans ?_
  refine (fee_flat (hd.power _) v (h:=fun x => conj (h x)) (by simpa using hh)).trans ?_
  rw [energy,mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : v y = 0
  · simp [hy]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Pi.pow_apply,Pi.pow_apply,←pow_mul,Nat.mul_comm,pow_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (c.diag y (hv y hy)) _

theorem Cert.bound (c : Cert T Q U D₀ r) (hh : ∀ x, ‖h x‖ ≤ 1) (n : ℕ) :
    Bound S T (fun x y => Q x y ^ n * tone h (x-y)) (r^n) :=
  make_bound (pow_nonneg c.cost n) (fun _ hv => c.charge hh n hv)

end
end Linnik2.Finch.Azalea

end

/- AzaleaCross -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

def mix (K : I → I → ℂ) (f g : I → ℂ) :=
  ∑ i, ∑ j, (K i j * conj (f i) * g j).re

lemma mix_add (K : I → I → ℂ) (f g : I → ℂ) :
    form K (f+g) = form K f + form K g + mix K f g + mix K g f := by
  unfold form mix
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,map_add,add_mul,mul_add,Complex.add_re]
  ring

lemma mix_sub (K : I → I → ℂ) (f g : I → ℂ) :
    form K (f-g) = form K f + form K g - mix K f g - mix K g f := by
  unfold form mix
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,map_sub,sub_mul,mul_sub,Complex.sub_re]
  ring

lemma Good.cross (hp : Good (D+K)) (hm : Good (D-K)) (f g : I → ℂ) :
    mix K f g + mix K g f ≤ form D f + form D g := by
  have ha := hp.nonneg (f-g)
  have hb := hm.nonneg (f+g)
  rw [form_add,mix_sub,mix_sub] at ha
  rw [form_sub,mix_add,mix_add] at hb
  linarith only [ha,hb]

lemma Good.twist (hp : Good (D+K)) (hm : Good (D-K)) (F : J → J → I → ℂ) :
    (∑ j, ∑ k, mix K (F j k) (F k j)) ≤ ∑ j, ∑ k, form D (F j k) := by
  have hh := sum_le_sum (s:=univ) fun (j : J) _ =>
    sum_le_sum (s:=univ) fun (k : J) _ => Good.cross hp hm (F j k) (F k j)
  simp only [sum_add_distrib] at hh
  have he (H : J → J → ℝ) : (∑ j, ∑ k, H k j) = ∑ j, ∑ k, H j k := sum_comm
  rw [he (fun j k => mix K (F j k) (F k j)),he (fun j k => form D (F j k))] at hh
  linarith only [hh]

lemma commute_four (F : I → I → J → J → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (I × I))) (t := (univ : Finset (J × J)))
      (f := fun x y => F x.1 x.2 y.1 y.2))

lemma form_aggregate (K : I → I → ℂ) (F : J → I → ℂ) :
    form K (fun i => ∑ j, F j i) = ∑ j, ∑ k, mix K (F j) (F k) := by
  simp only [form,mix,map_sum,mul_sum,sum_mul,Complex.re_sum]
  rw [commute_four]
  rw [sum_comm]

end
end Linnik2.Finch.Azalea

end

/- AzaleaFold -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable {F H₁ : J → ZMod N → ℂ} {Z : I → J → ZMod N → ℂ}

def joint (F H₁ : J → ZMod N → ℂ) (x y : ZMod N) := ∑ j, pad (F j) (H₁ j) x y

def mass (U : ZMod N → ZMod N → ZMod N → ℂ) (F H₁ : J → ZMod N → ℂ) :=
  ∑ x, form (U x) (joint F H₁ x)

lemma cross_turn (U : ZMod N → ZMod N → ZMod N → ℂ) (f g h u : ZMod N → ℂ) :
    (∑ x, mix (U x) (pad f h x) (pad g u x)) =
      ∑ x, mix (turn U x) (pad f (flipH u) x) (pad g (flipH h) x) := by
  unfold mix
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.subLeft (y+t)) _ _ fun x => ?_
  simp only [pad,turn,flipH,Equiv.subLeft_apply,sub_sub_cancel,
    show -(y+t-x-y)=x-t by abel,show -(y+t-x-t)=x-y by abel,
    map_mul,starRingEnd_self_apply]
  congr 1
  ring

lemma shift_three {A B : Type} [Fintype A] [Fintype B] (g : A → B → B → ℝ) :
    (∑ a, ∑ b, ∑ c, g a b c) = ∑ b, ∑ c, ∑ a, g a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma mass_turn (U : ZMod N → ZMod N → ZMod N → ℂ) (F H₁ : J → ZMod N → ℂ) :
    mass U F H₁ = ∑ x, ∑ j, ∑ k,
      mix (turn U x) (pad (F j) (flipH (H₁ k)) x) (pad (F k) (flipH (H₁ j)) x) := by
  have he (x) : form (U x) (joint F H₁ x) =
      ∑ j, ∑ k, mix (U x) (pad (F j) (H₁ j) x) (pad (F k) (H₁ k) x) :=
    form_aggregate (U x) (fun j => pad (F j) (H₁ j) x)
  simp only [mass,he]
  conv_lhs => rw [shift_three]
  conv_rhs => rw [shift_three]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => cross_turn U _ _ _ _

lemma mass_le (h₁ : ∀ x, Good (V x - U x)) (h₂ : ∀ x, Good (D₀ + turn V x))
    (h₃ : ∀ x, Good (D₀ - turn V x)) (F H₁ : J → ZMod N → ℂ) :
    mass U F H₁ ≤ ∑ j, ∑ k, fee (fun _ => D₀) (F j) (flipH (H₁ k)) := by
  have hh : mass U F H₁ ≤ mass V F H₁ := sum_le_sum fun x _ => form_le (h₁ x) _
  apply hh.trans
  rw [mass_turn]
  simp only [fee]
  rw [←shift_three]
  refine sum_le_sum fun x _ => ?_
  exact Good.twist (h₂ x) (h₃ x) (fun j k => pad (F j) (flipH (H₁ k)) x)

end
end Linnik2.Finch.Azalea

end

/- AzaleaRad -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable {F H₁ : J → ZMod N → ℂ} {Z : I → J → ZMod N → ℂ}

def rad (F : J → ZMod N → ℂ) := √(∑ j, energy (F j))

lemma rad_nonneg (F : J → ZMod N → ℂ) : 0 ≤ rad F := sqrt_nonneg _

lemma rad_sq (F : J → ZMod N → ℂ) : rad F ^ 2 = ∑ j, energy (F j) :=
  sq_sqrt (sum_nonneg fun _ _ => energy_nn _)

lemma rad_field (F : J → ZMod N → ℂ) : rad F = √↑N * field F := by
  simp only [rad,←vol_scale,←mul_sum,field,sqrt_mul (Nat.cast_nonneg _)]

lemma rad_cost (W : I → ZMod N → ℂ) (F : J → ZMod N → ℂ) (r q : ℝ) :
    rad W * rad F * (r*q) = field W * field F * ((N:ℝ)*r*q) := by
  rw [rad_field,rad_field,mul_mul_mul_comm (√↑N) (field W),mul_self_sqrt (Nat.cast_nonneg _)]
  ring

lemma rad_hit (W G : J → ZMod N → ℂ) :
    ‖∑ j, ∑ i, W j i * G j i‖ ≤ rad W * rad G := by
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nonneg _) (rad_nonneg _))
  rw [← Fintype.sum_prod_type' (f:=fun j i => W j i * G j i),mul_pow,rad_sq,rad_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  simpa only [Fintype.sum_prod_type,energy] using
    sum_mul_sq_le_sq_mul_sq univ (fun ij : J × ZMod N => ‖W ij.1 ij.2‖)
      (fun ij => ‖G ij.1 ij.2‖)

lemma rad_dual (G : I → ZMod N → ℂ) (ha : 0 ≤ a)
    (h : ∀ W, ‖∑ j, ∑ i, W j i * G j i‖ ≤ rad W * a) : rad G ≤ a := by
  have hx := h (fun j i => conj (G j i))
  have hr (z : ℂ) : conj z * z = ↑(‖z‖^2) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hc : rad (fun j i => conj (G j i)) = rad G := by simp [rad,energy]
  rw [hc] at hx
  simp only [hr,←Complex.ofReal_sum,←show rad G ^ 2 =
    ∑ j, ∑ i, ‖G j i‖^2 from rad_sq _,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hx
  by_cases hu : rad G = 0
  · rw [hu];exact ha
  rw [sq] at hx
  exact le_of_mul_le_mul_left hx ((rad_nonneg G).lt_of_ne (Ne.symm hu))

end
end Linnik2.Finch.Azalea

end

/- AzaleaPlain -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable {F H₁ : J → ZMod N → ℂ} {Z : I → J → ZMod N → ℂ}

lemma rad_base (H : I → ZMod N → ℂ) (hq : 0 ≤ a)
    (hh : ∀ x, ∑ i, ‖H i x‖ ^ 2 ≤ a^2) (v : ZMod N → ℂ) :
    (∑ i, energy (act (fun x y => tone (H i) (x-y)) v)) ≤ energy v * a ^ 2 := by
  let G i := act (fun x y => tone (H i) (x-y)) v
  let U : Unit → ZMod N → ℂ := fun _ => v
  have ha : rad G ≤ rad U * a := by
    refine rad_dual _ (mul_nonneg (rad_nonneg _) hq) fun W => ?_
    have hc := Finch.init Set.univ Set.univ W U (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun i _ => H i) a hq (by simpa using hh)
    rw [←rad_cost] at hc
    simpa [pairOp,act_pair,G,U,mul_assoc] using hc
  have h := pow_le_pow_left₀ (rad_nonneg _) ha 2
  rw [mul_pow,rad_sq,rad_sq] at h
  simpa [U,G] using h

lemma fee_list (hd : Good D₀) (v : ZMod N → ℂ)
    (H : I → ZMod N → ℂ) (hq : 0 ≤ a) (hh : ∀ x, ∑ i, ‖H i x‖ ^ 2 ≤ a^2) :
    (∑ i, fee (fun _ => D₀) v (tone (H i))) ≤ (∑ y, (D₀ y y).re * ‖v y‖^2)*a^2 := by
  induction hd with
  | zero => simp [fee,form]
  | add _ _ ha hb =>
    simp only [fee,form_add,Pi.add_apply,Complex.add_re,add_mul,sum_add_distrib]
    exact add_le_add ha hb
  | shell w =>
    have he (h : ZMod N → ℂ) : fee (fun _ => shell w) v h =
        energy (act (fun x y => h (x-y)) (w*v)) := by
      rw [show (fun _ : ZMod N => shell w) = site (fun _ => w) by rfl,fee_shell]
      congr 1
      funext x
      simp only [act,Pi.mul_apply]
      refine sum_congr rfl fun y _ => ?_
      ring
    simp only [he]
    apply (rad_base H hq hh (w*v)).trans_eq
    congr 1
    simp only [energy,Pi.mul_apply,norm_mul,mul_pow,shell]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end
end Linnik2.Finch.Azalea

end

/- AzaleaAudit -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable {F H₁ : J → ZMod N → ℂ} {Z : I → J → ZMod N → ℂ}

def VectorCap (Z : I → J → ZMod N → ℂ) (a : ℝ) :=
  ∀ x, ∑ i, ∑ j, ‖Z i j x‖^2 ≤ a^2

lemma fee_double (hd : Good D₀) (v : ZMod N → ℂ)
    (hq : 0 ≤ a) (hh : VectorCap Z a) :
    (∑ i, ∑ j, fee (fun _ => D₀) v (flipH (tone (Z i j)))) ≤
      (∑ y, (D₀ y y).re * ‖v y‖^2)*a^2 := by
  have he := fee_list hd v (fun ij : I × J => fun x => conj (Z ij.1 ij.2 x)) hq
    (by intro x;simpa only [Fintype.sum_prod_type,RCLike.norm_conj,Complex.norm_conj] using hh x)
  simpa only [tone_flipH,Fintype.sum_prod_type] using he

lemma Cert.diag_charge (c : Cert T Q U D₀ r) (n : ℕ) (hv : On T v) :
    (∑ y, ((D₀ ^ n) y y).re * ‖v y‖^2) ≤ (r^n)^2 * energy v := by
  rw [energy,mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : v y = 0
  · simp [hy]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Pi.pow_apply,Pi.pow_apply,←pow_mul,Nat.mul_comm,pow_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (c.diag y (hv y hy)) _

lemma Cert.vector_charge (c : Cert T Q U D₀ r) (n : ℕ)
    (hf : ∀ j, On T (F j)) (hq : 0 ≤ a) (hh : VectorCap Z a) :
    (∑ i, mass (site (Q^n)) F (fun j => tone (Z i j))) ≤ (rad F * (r^n*a))^2 := by
  have hu (x : ZMod N) : Good (U x ^ n - site Q x ^ n) :=
    Good.increase (Good.shell (Q x)) (c.first x) _
  have hd : Good D₀ := Good.mid (c.plus 0) (c.minus 0)
  have hk (x : ZMod N) : Good (D₀ ^ n + turn U x ^ n) ∧ Good (D₀ ^ n - turn U x ^ n) :=
    Good.pair (c.plus x) (c.minus x) _
  refine (sum_le_sum fun i _ => mass_le (V:=U^n) (U:=site (Q^n)) (D₀:=D₀^n)
    (by simpa only [site_pow,Pi.pow_apply] using hu)
    (by intro x;simpa only [turn_pow,Pi.pow_apply] using (hk x).1)
    (by intro x;simpa only [turn_pow,Pi.pow_apply] using (hk x).2)
    F (fun j => tone (Z i j))).trans ?_
  rw [sum_comm,mul_pow,mul_pow,rad_sq,sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (fee_double (hd.power _) (F j) hq hh).trans ?_
  exact (mul_le_mul_of_nonneg_right (c.diag_charge n (hf j)) (sq_nonneg _)).trans_eq (by ring)

end
end Linnik2.Finch.Azalea

end

/- AzaleaSafe -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable {F H₁ : J → ZMod N → ℂ} {Z : I → J → ZMod N → ℂ}

def result (Q : ZMod N → ZMod N → ℂ) (F H₁ : J → ZMod N → ℂ)
    (x : ZMod N) := ∑ y, Q x y * joint F (fun j => tone (H₁ j)) x y

lemma sum_result (Q : ZMod N → ZMod N → ℂ) (w : ZMod N → ℂ)
    (F H₁ : J → ZMod N → ℂ) :
    (∑ j, pairOp Q w (F j) (H₁ j)) = ∑ x, w x * result Q F H₁ x := by
  simp only [pairOp,hit,result,joint,pad,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  ring

lemma mass_result (Q : ZMod N → ZMod N → ℂ) (F H₁ : J → ZMod N → ℂ) :
    energy (result Q F H₁) = mass (site Q) F (fun j => tone (H₁ j)) := by
  simp only [energy,result,mass,site,form_shell]

def Safe (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ n : ℕ, Admits S T (Q^n) (r^n)

theorem Cert.safe (c : Cert T Q U D₀ r) : Safe S T Q r := by
  refine ⟨c.cost,fun n => ?_⟩
  intro I J _ _ W F _ hf Z a ha hz
  simp_rw [sum_result]
  rw [←rad_cost]
  have hr := pow_nonneg c.cost n
  refine (rad_hit W _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (rad_nonneg W)
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nonneg F) (mul_nonneg hr ha))
  rw [rad_sq]
  simp only [mass_result]
  exact c.vector_charge n hf ha hz

theorem seal_safe (h : Seal S T Q r) : Safe S T Q r := by
  refine ⟨h.1,fun m => ?_⟩
  rw [←mul_one (Q^m),←mul_one (r^m)]
  exact (h.pow m).2 zero_le_one (Finch.init _ _)

theorem Safe.bound (hq : Safe S T Q r) (hh : ∀ x, ‖h x‖ ≤ 1) (n : ℕ) :
    Bound S T (fun x y => Q x y ^ n * tone h (x-y)) (r^n) := by
  simpa only [Pi.pow_apply] using Admits.bound (hq.2 n) hh

end
end Linnik2.Finch.Azalea

end

/- AzaleaMultiply -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

omit [Fintype I] in
lemma Good.twine (h : Good (D+K)) (q : Good (D-K)) (s : Good (G+H)) (t : Good (G-H)) :
    Good (D*G+K*H) ∧ Good (D*G-K*H) := by
  have halve (P R : I → I → ℂ) (hp : Good P)
      (he : P = R+R) : Good R := by
    have hh := hp.scale (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [he,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh
    exact hh
  exact ⟨halve _ _ ((h.times s).add (q.times t)) (by ring),
    halve _ _ ((h.times t).add (q.times s)) (by ring)⟩

omit [Fintype I] in
lemma Good.ascend (h : Good (D-K)) (q : Good (G-H)) (s : Good K) (t : Good H) :
    Good (D*G-K*H) := by
  have hh : Good G := by simpa only [sub_add_cancel] using q.add t
  rw [show D*G-K*H = (D-K)*G + K*(G-H) by ring]
  exact (h.times hh).add (s.times q)

omit [NeZero N] in
lemma site_mul (P Q : ZMod N → ZMod N → ℂ) : site (P*Q) = site P * site Q := by
  funext x y z
  simp only [site,shell,Pi.mul_apply,map_mul]
  ring

omit [NeZero N] in
theorem Cert.times {D₁ : ZMod N → ZMod N → ℂ} (h : Cert T P U D₀ a)
    (q : Cert T Q V D₁ b) : Cert T (P*Q) (U*V) (D₀*D₁) (a*b) := by
  refine ⟨mul_nonneg h.cost q.cost,fun x => ?_,fun x => ?_,fun x => ?_,fun y hy => ?_⟩
  · rw [site_mul,Pi.mul_apply,Pi.mul_apply]
    exact (h.first x).ascend (q.first x) (Good.shell _) (Good.shell _)
  · exact (Good.twine (h.plus x) (h.minus x) (q.plus x) (q.minus x)).1
  · exact (Good.twine (h.plus x) (h.minus x) (q.plus x) (q.minus x)).2
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul (h.diag y hy) (q.diag y hy) (norm_nonneg _) (sq_nonneg _)

end
end Linnik2.Finch.Azalea

end

/- AzaleaStrong -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def Base (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop :=
  ∀ {P U D₀ a}, Cert T P U D₀ a → Admits S T (P*Q) (a*r)

def Strong (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ {P a}, 0 ≤ a → Base S T P a → Base S T (Q*P) (r*a)

omit [NeZero N] in
lemma Cert.one (T : Set (ZMod N)) : Cert T 1 1 1 1 := by
  have he : site (1:ZMod N → ZMod N → ℂ) = 1 := by
    funext x y t
    simp [site,shell]
  refine ⟨zero_le_one,fun x => ?_,fun x => Good.one.add .one,fun x => ?_,fun y _ => by simp⟩
  · rw [he,sub_self];exact .zero
  have ht : turn (1:ZMod N → ZMod N → ZMod N → ℂ) x = 1 := rfl
  rw [ht,sub_self];exact .zero

lemma Base.one (S T : Set (ZMod N)) : Base S T 1 1 := by
  intro P U D a c
  rw [mul_one,mul_one,←pow_one P,←pow_one a]
  exact (Cert.safe (S:=S) c).2 1

lemma Base.admits (h : Base S T Q r) : Admits S T Q r := by
  have hd : Admits S T (1*Q) (1*r) := h (Cert.one T)
  rw [one_mul,one_mul] at hd
  exact @hd

lemma Cert.strong (h : Cert T Q U D₀ r) : Strong S T Q r := by
  refine ⟨h.cost,?_⟩
  intro P t _ hP K H E s hK
  rw [←mul_assoc,←mul_assoc]
  exact hP (hK.times h)

lemma strong_seal (h : Seal S T Q r) : Strong S T Q r := by
  refine ⟨h.1,?_⟩
  intro P t ht hP K H E s hK
  rw [mul_left_comm K Q,mul_left_comm s r]
  exact h.2 (mul_nonneg hK.cost ht) (hP hK)

lemma Strong.admits (h : Strong S T Q r) : Admits S T Q r := by
  have hb : Base S T (Q*1) (r*1) := h.2 zero_le_one (Base.one S T)
  rw [mul_one,mul_one] at hb
  intro I J _ _ f g hf hg h q hq hh
  exact Base.admits hb f g hf hg h q hq hh

lemma Strong.times (h : Strong S T Q r) (q : Strong S T P a) : Strong S T (Q*P) (r*a) := by
  refine ⟨mul_nonneg h.1 q.1,?_⟩
  intro K t ht hK
  rw [mul_assoc,mul_assoc]
  exact h.2 (mul_nonneg q.1 ht) (q.2 ht hK)

lemma Strong.add (h : Strong S T Q r) (q : Strong S T P a) : Strong S T (Q+P) (r+a) := by
  refine ⟨add_nonneg h.1 q.1,?_⟩
  intro K t ht hK D M E s hD
  rw [add_mul,add_mul,mul_add,mul_add]
  exact Admits.add (h.2 ht hK hD) (q.2 ht hK hD)

end
end Linnik2.Finch.Azalea

end

/- AzaleaRule -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

lemma Strong.scale (h : Strong S T Q r) (c : ℂ) : Strong S T (c • Q) (‖c‖*r) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,?_⟩
  intro K t ht hK D M E s hD
  rw [smul_mul_assoc,mul_smul_comm,mul_assoc ‖c‖,mul_left_comm s ‖c‖]
  exact Admits.scale (h.2 ht hK hD) _

lemma Strong.le (h : Strong S T Q a) (hab : a ≤ b) : Strong S T Q b := by
  refine ⟨h.1.trans hab,?_⟩
  intro K t ht hK D M E s hD I J _ _ f g hf hg z q hq hh
  exact (h.2 ht hK hD f g hf hg z q hq hh).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab ht) hD.cost)
      (Nat.cast_nonneg _)) hq) (mul_nonneg (field_nn _) (field_nn _)))

lemma Strong.pow (h : Strong S T Q a) (n : ℕ) : Strong S T (Q^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact strong_seal (Finch.unit ..)
  | succ n ih => rw [pow_succ,pow_succ];exact ih.times h

lemma Strong.safe (h : Strong S T Q a) : Safe S T Q a := by
  refine ⟨h.1,fun n => ?_⟩
  intro I J _ _ f g hf hg z q hq hh
  exact (h.pow n).admits f g hf hg z q hq hh

theorem Strong.bound (hQ : Strong S T Q a) (hh : ∀ x, ‖h x‖ ≤ 1) (m : ℕ) :
    Bound S T (fun x y => Q x y^m * tone h (x-y)) (a^m) := hQ.safe.bound hh m

def Curve (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r a : ℝ) :=
  0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → t*a ≤ 1 →
    Strong S T (1 + (t:ℂ) • Q) (1+t*r+t^2*a)

theorem upgrade (h : Oar.Mark S T Q r a) : Curve S T Q r a :=
  ⟨h.1,fun t ht hu => strong_seal (h.2 t ht hu)⟩

end
end Linnik2.Finch.Azalea

end

/- AzaleaCurve -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}
lemma Curve.add {s : ℝ} (h : Curve S T Q r a) (g : Curve S T P s b) :
    Curve S T (Q+P) (r+s) (2*(a+b)) := by
  have ha := h.1
  have hb := g.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have h₁ := h.2 (2*t) (by positivity) (by nlinarith)
  have h₂ := g.2 (2*t) (by positivity) (by nlinarith)
  have h₃ := ((h₁.add h₂).scale ((2:ℂ)⁻¹))
  rw [norm_inv,Complex.norm_ofNat] at h₃
  convert h₃ using 1
  · ext x y
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  ring

lemma Curve.relax {s : ℝ} (h : Curve S T Q r a) (hrs : r ≤ s) (hab : a ≤ b) :
    Curve S T Q s b := by
  refine ⟨h.1.trans hab,fun t ht hu => (h.2 t ht ?_).le ?_⟩
  · exact (mul_le_mul_of_nonneg_left hab ht).trans hu
  gcongr

lemma Curve.scale (h : Curve S T Q r a) (hc : 0 ≤ b) :
    Curve S T ((b:ℂ) • Q) (b*r) ((b+b^2)*a) := by
  have ha := h.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have hl : t*b*a ≤ 1 := by
    refine le_trans ?_ hu
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) ha) ht
  have hh := h.2 (t*b) (by positivity) hl
  rw [Complex.ofReal_mul,←smul_smul] at hh
  apply hh.le
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg t) hc) ha]

end
end Linnik2.Finch.Azalea

end

/- DahliaVote -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

def aim (P : Note) := P.1 * P.2

lemma length (h : OK P) : ‖aim P‖ = P.2 := by
  rw [aim,norm_mul,h.1,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.2.1]

lemma toll (h : OK P) (z : ℂ) :
    vote P z = (conj (aim P) * z).re + (1 - ‖aim P‖^2)/2 := by
  rw [length h]
  simp only [vote,tip,aim,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma expansion (B C : ℂ) (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) :
    (conj B * U).re + (1 - ‖B‖^2)/2 + ((conj C * (V * conj U)).re + (1 - ‖C‖^2)/2) =
      -‖B + V * conj C - U‖^2/2 + (B*C*conj V).re + 1.5 := by
  have h₁ : ‖U‖^2 = 1 := by rw [hu,one_pow]
  have h₂ : ‖V * conj C‖^2 = ‖C‖^2 := by rw [norm_mul,hv,one_mul,Complex.norm_conj]
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im] at h₁ h₂ ⊢
  linear_combination h₁ / 2 + h₂ / 2

def flick (d x : ZMod N) := stdAddChar (x*d)

lemma flick_norm (d x : ZMod N) : ‖flick d x‖ = 1 := by
  simp [flick,stdAddChar_apply]

lemma flick_sub (d x y : ZMod N) : flick d (x-y) = flick d x * conj (flick d y) := by
  rw [flick,flick,flick,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,char_neg]

omit [NeZero D] in
lemma fire (x : ZMod N) (i : Fin D) :
    pulse N D x i = 𝔼 j, flick (ray N D (1*2^i.val) j) x := by
  simp only [pulse,symb,expect_eq_sum_div_card,card_univ,map_div₀,map_sum,map_natCast,
    char_neg,starRingEnd_self_apply,flick]

lemma price_point (hp : OK P) (hr : OK R) (d x y : ZMod N) :
    vote P (flick d y) + vote R (flick d (x-y)) =
      -‖aim P + flick d x * conj (aim R) - flick d y‖^2/2 +
        (aim P*aim R*conj (flick d x)).re + 1.5 := by
  rw [toll hp,toll hr,flick_sub,expansion _ _ (flick_norm ..) (flick_norm ..)]

lemma vote_mean [Nonempty I] (P : Note) (f : I → ℂ) :
    vote P (𝔼 i, f i) = 𝔼 i, vote P (f i) := by
  simp only [vote,tip,←expect_div,expect_add_distrib,←mul_expect,expect_const univ_nonempty,
    ←real_avg]

end
end Linnik2.Finch.Dahlia

end

/- DahliaSolo -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

lemma solo (hp : OK P) (hr : OK R) (d : ZMod N) :
    Mark S T (fun x y => Complex.ofReal
      (vote P (flick d y) + vote R (flick d (x-y)) -
        (aim P*aim R*conj (flick d x)).re)) 1.5 200 := by
  have h : Mark S T (fun x y => Complex.ofReal
      (-‖aim P + flick d x * conj (aim R) - flick d y‖^2)) 0 (8*2^4) := by
    apply Oar.square
    · intro x _
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,flick_norm,Complex.norm_conj,one_mul,length hp,length hr]
      linarith [hp.2.2,hr.2.2]
    intro y _
    rw [flick_norm]
    norm_num
  convert (((h.scale (by norm_num : (0:ℝ) ≤ 1/2)).shift 1.5).relax
    (by norm_num : 1/2*(0:ℝ)+1.5 ≤ 1.5) (by norm_num : _ ≤ (200:ℝ))) using 1
  funext x y
  simp only [price_point hp hr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

omit [NeZero D] in
lemma reward (i : Fin D) (P R : Note) (x : ZMod N) :
    (𝔼 j, (aim P*aim R*conj (flick (ray N D (1*2^i.val) j) x)).re) =
      (aim P*aim R*symb (ray N D (1*2^i.val)) x).re := by
  rw [←real_avg,←mul_expect]
  simp only [flick,←char_neg,symb,expect_eq_sum_div_card, card_univ]

omit [NeZero D] in
lemma rebate (hp : OK P) (hr : OK R) (hδ : 0 ≤ δ)
    (h : ∀ x ∈ S, Quiet D (1 * 2^D) δ x) (i : Fin D) :
    Mark S T (fun x _ => Complex.ofReal
      (aim P*aim R*symb (ray N D (1*2^i.val)) x).re) δ 0 := by
  apply Mark.base
  refine left_seal _ _ hδ ?_
  intro x hx
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,length hp,length hr]
  have hb : 1*2^i.val ∈ Icc 1 (1*2^D) := by
    simp only [mem_Icc,one_mul]
    exact ⟨one_le_pow₀ (by decide),pow_le_pow_right₀ (by decide) i.isLt.le⟩
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left hr.2.1 hp.2.2).trans hr.2.2)).trans (h x hx _ hb)

end
end Linnik2.Finch.Dahlia

end

/- DahliaScale -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

lemma blend (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (f : I → ZMod N → ZMod N → ℂ) (g : I → ℝ) (ha : 0 ≤ a)
    (h : ∀ i, Mark S T (f i) (g i) a) :
    Mark S T (fun x y => ∑ i, (w i : ℂ) * f i x y) (∑ i, w i * g i) a := by
  refine ⟨ha,fun t h₁ h₂ => ?_⟩
  have h' (i : I) (_ : i ∈ univ) :
      Seal S T ((w i:ℂ) • (1 + (t:ℂ) • f i)) (w i * (1+t*g i+t^2*a)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)] using
      ((h i).2 t h₁ h₂).scale (w i:ℂ)
  convert seal_sum univ _ _ h' using 1
  · funext x y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul,
      mul_add, mul_one, mul_left_comm (↑(w _) : ℂ) (t:ℂ), sum_add_distrib, ←mul_sum,
      ←Complex.ofReal_sum, ht, Complex.ofReal_one]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul,mul_left_comm (w _) t,←mul_sum,ht,one_mul]

end
end Linnik2.Finch.Dahlia

end

/- DahliaAtom -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

omit [NeZero D] in
lemma pair [NeZero (span D N)] (hp : OK P) (hr : OK R) (hδ : 0 ≤ δ)
    (h : ∀ x ∈ S, Quiet D (1 * 2^D) δ x) (i : Fin D) :
    Mark S T (fun x y => Complex.ofReal
      (vote P (pulse N D y i) + vote R (pulse N D (x-y) i))) (1.5+δ) 400 := by
  let d := ray N D (1*2^i.val)
  have h₁ := Mark.mean (fun j => solo (S:=S) (T:=T) hp hr (d j))
  rw [expect_const univ_nonempty] at h₁
  convert h₁.add (rebate hp hr hδ h i) using 1
  · funext x y
    simp only [Pi.add_apply, ←Complex.ofReal_expect, ←Complex.ofReal_add, expect_sub_distrib,
      expect_add_distrib, d, reward, fire, vote_mean, sub_add_cancel]
  norm_num

def select (ρ : Pine.Law) (p : Fin D → Note) (x : ZMod N) :=
  ∑ i, ρ.p D i * vote (p i) (pulse N D x i)

theorem weighted [NeZero (span D N)] (ρ : Pine.Law) (hp : ∀ i, OK (p i))
    (hr : ∀ i, OK (q' i)) (hδ : 0 ≤ δ) (h : ∀ x ∈ S, Quiet D (1 * 2^D) δ x) :
    Mark S T (fun x y => Complex.ofReal
      (select ρ p y + select ρ q' (x-y))) (1.5+δ) 400 := by
  have h₁ := blend (ρ.p D) (ρ.nn D) (ρ.total D) _ _ (by norm_num : (0:ℝ) ≤ 400)
    (fun i => pair (T:=T) (hp i) (hr i) hδ h i)
  rw [←sum_mul,ρ.total D,one_mul] at h₁
  convert h₁ using 1
  funext x y
  simp only [select,←sum_add_distrib,←mul_add,Complex.ofReal_sum,Complex.ofReal_mul]

end
end Linnik2.Finch.Dahlia

end

/- OliveMean -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)

lemma law_sup [NeZero D] (y : ZMod N) : |wave ρ D N y| ≤ 1 := by
  rw [abs_of_nonneg (wave_unit ρ y).1]
  exact (wave_unit ρ y).2

lemma law_path [NeZero D] [NeZero (span D N)] (hp : Path D r i p) :
    Path D r i (fun j => wave ρ D N*p j) :=
  hp.mul (law_level ρ D N).even (law_fare ρ) (law_sup ρ)

lemma law_const [NeZero D] (r : ℝ) : (∑ j, ρ.p D j * r) = r := by
  rw [←sum_mul,ρ.total,one_mul]

lemma law_square [NeZero D] (a : Fin D → ℝ) :
    (∑ j, ρ.p D j * a j)^2 ≤ ∑ j, ρ.p D j * (a j)^2 := by
  let m := ∑ j, ρ.p D j * a j
  have he : 0 ≤ ∑ j, ρ.p D j * (a j-m)^2 :=
    sum_nonneg fun j _ => mul_nonneg (ρ.nn D j) (sq_nonneg _)
  simp only [Linnik2.square_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,law_const ρ] at he
  have hm : (∑ j, ρ.p D j * (2*a j*m)) = 2*m*m := by
    conv_rhs => lhs; rhs; unfold m
    conv_rhs => lhs; rw [mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hm] at he
  change m^2 ≤ _
  linarith only [he]

end
end Linnik2.Finch.Pecan

end

/- OliveFuse -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
def lBlend (D : ℕ) (F G : ZMod N → ℝ) := F + wave ρ D N * (G-F)

lemma Level.lBlend (hf : Level D F) (hg : Level D G) : Level D (Pecan.lBlend ρ D F G) :=
  hf.plus ((law_level ρ D N).times (hg.sub hf))

lemma lBlend_val [NeZero D] (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) (x : ZMod N) :
    lBlend ρ D F G x ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ wave ρ D N x ∧ wave ρ D N x ≤ 1 := wave_unit ρ x
  simp only [lBlend,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.2) (hf x).1,mul_nonneg h.1 (hg x).1]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (hf x).2),
    mul_nonneg h.1 (sub_nonneg.mpr (hg x).2)]

lemma lBlend_pay [NeZero D] [NeZero (span D N)] (hf : Fare F b) (hg : Fare G b) :
    Fare (lBlend ρ D F G) (b+1*(b+b)) :=
  (Fare.rule N).add hf ((Fare.rule N).mul (law_fare ρ) ((Fare.rule N).sub hg hf))

lemma lBlend_eq (hf : Level D F) (hg : Level D G) (f : ZMod N → ℝ) :
    act (lBlend ρ D F G) f = act F f + act (wave ρ D N) (act G f - act F f) := by
  rw [lBlend,act_plus hf ((law_level ρ D N).times (hg.sub hf)),
    act_mul ((law_level ρ D N).even) (hg.sub hf).even,act_sub hg.even hf.even]

def lJoint (D : ℕ) (F G : ZMod N → ℝ) (x : ZMod N) :=
  (1-wave ρ D N x)*(2*F x-F x^2) + wave ρ D N x*(2*G x-G x^2)

lemma lJoint_eq (hf : Level D F) (hg : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f (lJoint ρ D F G) =
      2*pair W (f * act (lBlend ρ D F G) f) -
        defect W (act F f) (act G f - act F f)
          (act (wave ρ D N) (act G f - act F f)) := by
  let hV := law_level ρ D N
  have hU := hV.times (hg.sub hf)
  rw [←trace_eq (hf.lBlend ρ hg) hp hw,defect,←act_sub hg.even hf.even,
    ←act_mul hV.even (hg.sub hf).even,spectral hf hf hp hw,
    spectral hf hU hp hw,spectral (hg.sub hf) hU hp hw]
  simp only [trace,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [lJoint,lBlend,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Pecan

end

/- OliveJensen -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
variable [NeZero D]
lemma law_jensen (hY : ∀ x, 0 ≤ Y x) (G : ZMod N → ℝ) :
    pair Y (act (wave ρ D N) G * act (wave ρ D N) G) ≤
      ∑ j, ρ.p D j * pair (shift (-(drum N D j)) Y)
        (shift (-(drum N D j)) G * shift (-(drum N D j)) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  rw [wave_act]
  refine le_trans (b:=pair Y (fun x => ∑ j, ρ.p D j * shift (a j) (g j*g j) x)) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hY x)
    rw [Pi.mul_apply,←sq]
    apply (law_square ρ (fun j => shift (a j) (g j) x)).trans
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ρ.nn D j)
    simpa only [shift_at,Pi.mul_apply,sq] using sq_avg (fun i => g j (x+a j i))
  rw [pair_mix ρ Y (fun j => shift (a j) (g j*g j))]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm]

omit [NeZero D] in
lemma law_back [NeZero (span D N)] (hv : Invariant (wheel D) W) (G : ZMod N → ℝ) :
    (∑ j, ρ.p D j * pair (shift (-(drum N D j)) W)
      (shift (-(drum N D j)) G * shift (-(drum N D j)) G)) =
      pair W (G*act (wave ρ D N) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  have he : pair W (G*act (wave ρ D N) G) = pair (W*G) (act (wave ρ D N) G) := by
    simp only [pair,Pi.mul_apply,mul_assoc]
  rw [he,wave_act,pair_mix ρ (W*G) (fun j => shift (a j) (g j))]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm (g j)]
  simp only [g,a,drum,inv_product hv,pair,Pi.mul_apply,mul_assoc]

end
end Linnik2.Finch.Pecan

end

/- OliveExchange -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
lemma Budget.law_cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f - act (p i) f))| ≤ 2*ε := by
  have h := ht.control hf hp (law_path ρ hq) hz
  have h' := ht.control hf hp (law_path ρ (path_le hp hu)) hz
  rw [act_mul ((law_level ρ D N).even) (hq.shape _ le_rfl).symm] at h
  rw [act_mul ((law_level ρ D N).even) (hp.shape _ le_rfl).symm] at h'
  have hd : act (wave ρ D N) (act (q' i) f - act (p i) f) =
      act (wave ρ D N) (act (q' i) f) - act (wave ρ D N) (act (p i) f) :=
    map_sub (linear ((law_level ρ D N).even)) _ _
  rw [hd,mul_sub,pair_symm,pair_sub,pair_symm _ z,pair_symm _ z,two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

lemma Budget.law_twin (ht : Budget i R a b δ ε)
    (hg : Near d₀ k b₀ (total i R) (total i δ) G)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    pair Y (act (wave ρ D N) G * act (wave ρ D N) G) ≤
      pair W (G*act (wave ρ D N) G) + 2*ε := by
  have hY (x) : 0 ≤ Y x := by linarith only [hr.nn x,hr.upper x]
  refine (law_jensen ρ hY G).trans ?_
  rw [←law_back ρ hr.period]
  conv_rhs => rhs; rw [←law_const ρ (D:=D) (2*ε)]
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nn D j)
  have h := hg.shift (-drum N D j)
  have h₁ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.read.cost) (hr.read.outer j))
  have h₂ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.live)
    (hr.wheel.shifted (drum N D j)))
  rw [map_sub,pair_sub] at h₁ h₂
  linarith only [h₁,h₂]

end
end Linnik2.Finch.Pecan

end

/- OliveReceipt -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

theorem Budget.law_report (ht : Budget i R a b δ ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    Report P Ω W (act (p i) f) (act (q' i) f - act (p i) f)
      (act (wave ρ D N) (act (q' i) f - act (p i) f)) f ε := by
  have hP := hp.shape i le_rfl
  have hQ := hq.shape i le_rfl
  have h := hf.act hP.symm hP.price (charge_pos i) ht.rad
  have j := hf.act hQ.symm hQ.price (charge_pos i) ht.rad
  have g := j.plus h.negative
  have c := g.act ((law_level ρ D N).even) (law_fare ρ) zero_lt_one
    (add_pos (mul_pos (charge_pos _) ht.rad) (mul_pos (charge_pos _) ht.rad))
  rw [one_mul,one_mul] at c
  have hx (x : ℝ) (h : 0 ≤ x) : Elm.charge i*x ≤ total i x ∧
      Elm.charge i*x+Elm.charge i*x ≤ total i x ∧
      Elm.charge i*x+(Elm.charge i*x+Elm.charge i*x) ≤ total i x := by
    have hh := mul_nonneg (charge_pos i).le h
    unfold total
    constructor
    · linarith only [hh]
    exact ⟨by linarith only [hh],by linarith only [hh]⟩
  have hr' := zero_le_one.trans ht.big
  obtain ⟨l,m,n⟩ := hx _ hr'
  obtain ⟨l',m',n'⟩ := hx _ ht.rad.le
  have one := unit_near (N:=N) (k:=k) (d₀:=d₀) hb₀
    (ht.big.trans (total_le i hr')) (ht.rad.le.trans (total_le i ht.rad.le))
  have endp := (h.plus c).weaken n n'
  have hh := h.weaken l l'
  have hc := c.weaken m m'
  have he := ht.base one one hr.live hr.wheel
  rw [one_mul] at he
  exact ⟨combine_price hr.nn hr.upper
    (le_of_abs_le (ht.single one hr.read)) (le_of_abs_le (ht.single endp hr.read))
    (le_of_abs_le (ht.control hf hp (path_le hp hu) hr.read))
    (le_of_abs_le (ht.law_cross ρ hf hp hq hu hr.read)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Pecan

end

/- OliveBound -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
theorem law_charge_trace [NeZero D] (p : Level D F) (q' : Level D G)
    (hp : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (hq : ∀ x, G x ∈ Set.Icc (0:ℝ) 1)
    (hW : Invariant (wheel D) W) (hw : ∀ x, 0 ≤ W x)
    (h : Report P Ω W (act F f) (act G f - act F f)
      (act (wave ρ D N) (act G f - act F f)) f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hP : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (act (lBlend ρ D F G) f)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W f ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    trace W f (lJoint ρ D F G) ≤ 2.2043*R + 21*ε := by
  have ht := ((p.lBlend ρ q').contract hW hw (lBlend_val ρ hp hq) f).trans hs
  rw [lJoint_eq ρ p q' hW hw]
  rw [lBlend_eq ρ p q'] at hr ht ⊢
  exact h.bound hn hP hΩ hr hc ht he hd

lemma Level.lJoint (h : Level D F) (j : Level D G) :
    Level D (Pecan.lJoint ρ D F G) := by
  have k := law_level ρ D N
  exact ⟨fun x => by simp only [Pecan.lJoint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Pecan.lJoint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

variable [NeZero M₀]

theorem law_settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (hu : u ≤ s) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Path D s i p) (hq : Path D u i q')
    (hF : Level D (p i)) (hG : Level D (q' i))
    (hp' : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1) (hq' : ∀ x, q' i x ∈ Set.Icc (0:ℝ) 1)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : ∀ χ : ZMod N → ℝ, χ ∈ Cube (ZMod N) 1 → Invariant (wheel D) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ k b₀ D i (χ*P) (χ*Y) (χ*Ω) (χ*W) s u a b)
    (hl : Listens M₀ P Ω z (act (lBlend ρ D (p i) (q' i)) f) ε) :
    Enough M₀ W f (lJoint ρ D (p i) (q' i)) 2.2043 (21*ε) := by
  refine partial_trace (hF.lJoint ρ hG) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := hb.law_report ρ hb₀ hf hp hq hu (hr _ hc hv (array_nn S))
  exact law_charge_trace ρ hF hG hp' hq' (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Pecan

end

/- OliveArmed -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
def lawSelect (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => lBlend ρ D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

def lawScoreAt (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => lJoint ρ D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

theorem stable_lBlend [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : Ready p₀ i) (hq : Ready q₀ i) :
    StableBound 𝒱 k (fun x => act (lawSelect ρ p₀ q₀ i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Elm.charge i + 1*(Elm.charge i + Elm.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    exact ⟨((Level.lens p₀ i).lBlend ρ (Level.lens q₀ i)).even,
      lBlend_pay ρ ((hp D x.modulus).shape i le_rfl).price ((hq D x.modulus).shape i le_rfl).price⟩
  linarith only [charge_min i]

theorem law_armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : Ready p₀ i) (hq : Ready q₀ i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (lawSelect ρ p₀ q₀ i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable_lBlend ρ h hv hp hq) hη

end
end Linnik2.Finch.Pecan

end
