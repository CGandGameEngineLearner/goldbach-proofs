import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U23
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger024 for the common LinnikFiveUnconditional environment.

/- InkSplit -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

/-- A single partition testing two whole families, including families indexed by
all subsets of the ambient space. The tolerance does not depend on their sizes. -/
theorem partition (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω I J : Type} [Fintype Ω] (P : Ω → ℝ)
      (f : I → Ω → ℝ) (g : J → Ω → ℝ),
      (∀ x, 0 ≤ P x) → (𝔼 x, P x) ≤ B →
      (∀ j, (𝔼 x, P x * g j x ^ 2) ≤ C) →
      (∀ i j, (𝔼 x, P x * |f i x| * |g j x|) ≤ η) →
      ∃ A : Set Ω, (∀ i, test P A (f i) ≤ ε) ∧ ∀ j, test P Aᶜ (g j) ≤ ε := by
  let δ := ε / (2 * (B+C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ht : δ * (B+C) ≤ ε/2 := by
    have h := div_mul_cancel₀ ε (by positivity : (2*(B+C+1)) ≠ 0)
    change δ * (2*(B+C+1)) = ε at h
    linarith only [h,hd]
  obtain ⟨K,hK⟩ := exists_nat_gt (B / (δ * (ε/2)))
  have hk := (div_lt_iff₀ (by positivity : 0 < δ * (ε/2))).mp hK
  let η := δ * ε / ((K:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hm : K * η ≤ δ * ε := by
    have ha := div_mul_cancel₀ (δ*ε) (by positivity : (K:ℝ)+1 ≠ 0)
    change η * ((K:ℝ)+1) = δ * ε at ha
    linarith only [ha,hη]
  refine ⟨η,hη,?_⟩
  intro Ω I J _ P f g hP hB hC hcr
  by_contra! hn
  obtain ⟨A,hA,-⟩ := walk hP hd ht hB hC hcr hn hη.le hm
  exact hk.not_ge (hA.trans ((mass_le A hP).trans hB))


end
end Linnik2.Ink

end

/- InkKernel -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

abbrev Kernel (Ω : Type*) := Ω → Ω → ℝ

def trace (P : Ω → ℝ) (B : Set Ω) (F : Kernel Ω) (x : Ω) :=
  𝔼 y, P y * mask B y * F x y

def box (P : Ω → ℝ) (A B : Set Ω) (F : Kernel Ω) :=
  𝔼 x, P x * mask A x * trace P B F x

variable {S D : Set Ω} {F : Kernel Ω}

theorem box_swap (P : Ω → ℝ) (A S : Set Ω) (h : ∀ x y, F x y = F y x) :
    box P A S F = box P S A F := by
  simp only [box,trace,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  rw [h y x]
  ring

lemma box_sum (P : Ω → ℝ) (A S : Set Ω) (F : Kernel Ω) :
    box P A S F + box P Aᶜ S F = box P Set.univ S F := by
  simp only [box,←expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [mask,h]

lemma box_capture (hP : ∀ x, 0 ≤ P x) (h : D ⊆ A)
    (hA : test P A (trace P S F) ≤ ε) : |box P D S F| ≤ ε := by
  refine le_trans ?_ hA
  rw [box]
  apply le_trans (abs_expect_le _ _)
  refine expect_le_expect fun x _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hP x)]
  by_cases hd : x ∈ D
  · simp [mask,hd,h hd]
  simp only [mask,hd,ite_false,abs_zero,mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (hP x) (abs_nonneg _)) (by split <;> norm_num)


end
end Linnik2.Ink

end

/- InkFrame -/
section
namespace Linnik2.Ink
open Finset Filter
open scoped BigOperators Classical
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] {P u v : Ω → ℝ}
variable {A : Set Ω} {δ ε B C η : ℝ} {K : ℕ}
variable {f : I → Ω → ℝ} {g : J → Ω → ℝ}

variable {S D : Set Ω} {F : Kernel Ω}

lemma box_wash (hP : ∀ x, 0 ≤ P x)
    (hA : ∀ S, test P Aᶜ (trace P S F) ≤ ε)
    (h : ∀ x y, F x y = F y x) (hS : A ⊆ S) (hD : A ⊆ D) :
    |box P Set.univ Set.univ F - box P S D F| ≤ 2 * ε := by
  have ha (T : Set Ω) (ht : A ⊆ T) (R : Set Ω) : |box P Tᶜ R F| ≤ ε :=
    box_capture hP (Set.compl_subset_compl.mpr ht) (hA R)
  rw [←box_sum P S Set.univ,box_swap P S Set.univ h,←box_sum P D S,box_swap P D S h]
  rw [show ∀ a b c : ℝ, a+b+c-a = b+c by intros; ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha _ hD _) (ha _ hS _))

/-- On one side all incoming correlations have negligible total variation
on the chosen color. Every symmetric opposite correlation can be restricted
to this color in either variable, simultaneously for the entire family. -/
theorem kernels (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω I J : Type} [Fintype Ω] (P : Ω → ℝ)
      (U : I → Kernel Ω) (V : J → Kernel Ω),
      (∀ x, 0 ≤ P x) → (𝔼 x, P x) ≤ B →
      (∀ j x y, V j x y = V j y x) →
      (∀ j T, (𝔼 x, P x * trace P T (V j) x ^ 2) ≤ C) →
      (∀ i j S T, (𝔼 x, P x * |trace P S (U i) x| * |trace P T (V j) x|) ≤ η) →
      ∃ A : Set Ω,
        (∀ i S D, D ⊆ A → |box P D S (U i)| ≤ ε) ∧
        (∀ j S D, A ⊆ S → A ⊆ D →
          |box P Set.univ Set.univ (V j) - box P S D (V j)| ≤ 2 * ε) := by
  obtain ⟨η,hη,hr⟩ := partition hB₀ hC₀ he
  refine ⟨η,hη,?_⟩
  intro Ω I J _ P U V hP hB hv hC hcr
  obtain ⟨A,hA,hA'⟩ := hr P (fun u : I × Set Ω => trace P u.2 (U u.1))
    (fun v : J × Set Ω => trace P v.2 (V v.1)) hP hB
    (fun j => hC _ _) fun i j => hcr _ _ _ _
  exact ⟨A,fun i S _ h => box_capture hP h (hA (i,S)),
    fun j _ _ => box_wash hP (fun T => hA' (j,T)) (hv j)⟩


end
end Linnik2.Ink

end

/- InkLayer -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

/-- Finite sums of masked products. Each factor has its own displacement list. -/
inductive Palette (I : Type) [Fintype I] (d k n : ℕ) : (ZMod X → ℝ) → ℝ → Prop
  | mono {u : ZMod X → ℝ} (hu : Layered I d k n 1 u) : Palette I d k n u 1
  | plus {u v : ZMod X → ℝ} {a b : ℝ}
    (hu : Palette I d k n u a) (hv : Palette I d k n v b) :
      Palette I d k n (u+v) (a+b)
  | scale {u : ZMod X → ℝ} {a : ℝ} (s : ℝ) (hu : Palette I d k n u a) :
      Palette I d k n (s • u) (|s| * a)

lemma Palette.nn (hf : Palette I d k n f A) : 0 ≤ A := by
  induction hf <;> positivity

lemma Layered.double (hf : Layered I d k n 1 f) (hg : Layered I d k n 1 g) :
    Layered (Bool × I) d k n 1 (f*g) := by
  obtain ⟨a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨b,hb,hb',v,hv,ψ,hψ,hψ',rfl⟩ := hg
  let w (p : Bool × I) := if p.1 then u p.2 else v p.2
  let c (p : Bool × I) := if p.1 then a p.2 else b p.2
  refine ⟨c, (fun p i => by unfold c;split;exact ha _ _;exact hb _ _),
    (fun p i => by unfold c;split;exact ha' _ _;exact hb' _ _),w,
    (fun p x => by unfold w;split;exact hu _ _;exact hv _ _),χ*ψ,
    (by simpa only [one_mul] using cube_mult hχ hψ),inv_times hχ' hψ',?_⟩
  rw [mul_mul_mul_comm]
  congr 1
  funext x
  simp only [Pi.mul_apply,weave,Fintype.prod_prod_type,Fintype.prod_bool,w,c,
    Bool.false_eq_true,↓reduceIte]

lemma Palette.product (hf : Palette I d k n f A) (hg : Palette I d k n g B) :
    Palette (Bool × I) d k n (f*g) (A*B) := by
  induction hf with
  | plus _ _ a b => rw [add_mul,add_mul];exact a.plus b
  | scale s _ h => rw [smul_mul_assoc,mul_assoc (|s|)];exact h.scale _
  | mono hu =>
    rw [one_mul]
    induction hg with
    | mono hv => exact .mono (hu.double hv)
    | plus _ _ a b => rw [mul_add];exact a.plus b
    | scale s _ h => rw [mul_smul_comm];exact h.scale _


end
end Linnik2.Cubes.Full.Half

end

/- InkDeck -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable [NeZero X]
def Deck (I : Type) [Fintype I] (d k n : ℕ) (z : ZMod X → ℝ) (ε : ℝ) :=
  ∀ f g : ZMod X → ℝ, Layered I d k n 1 f → Layered I d k n 1 g →
    |pair z (f*g)| ≤ ε

lemma Deck.product (hv : Deck I d k n z ε)
    (hf : Palette I d k n f A) (hg : Palette I d k n g B) :
    |pair z (f*g)| ≤ A*B*ε := by
  have aux {a b c : ZMod X → ℝ} : pair z ((a+b)*c) = pair z (a*c) + pair z (b*c) := by
    simp only [Model.pair,add_mul,Pi.add_apply,mul_add,expect_add_distrib]
  induction hf with
  | plus _ _ h₁ h₂ =>
    rw [aux,add_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  | scale s _ ih =>
    rw [smul_mul_assoc,pair_right,abs_mul,mul_assoc (|s|),mul_assoc (|s|)]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hu =>
    rw [one_mul]
    induction hg with
    | mono hv' => rw [one_mul];exact hv _ _ hu hv'
    | plus _ _ h₁ h₂ =>
      have hs {a b c : ZMod X → ℝ} : pair z (a*(b+c)) = pair z (a*b) + pair z (a*c) := by
        simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
      rw [hs,add_mul]
      exact (abs_add_le ..).trans (add_le_add h₁ h₂)
    | scale s _ ih =>
      rw [mul_smul_comm,pair_right,abs_mul,mul_assoc (|s|)]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

variable [DecidableEq I]

lemma Serves.deck [Nonempty I] (hY : Serves (Bool × I) Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex (Bool × I)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Deck I d k n (Y n N-omegaW n.factorial) ε := by
  filter_upwards [hY.mixed hd hk he zero_lt_one] with n hn
  filter_upwards [hn] with N hN
  intro _ f g hf hg
  have hh := hN f g hf hg 0 0 1 zero_lt_one (fun _ => 1)
    (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [Model.pair,Pi.mul_apply,one_mul,add_zero] using hh


end
end Linnik2.Cubes.Full.Half

end

/- InkSquare -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable [NeZero X]

def weighs (d k n : ℕ) (I : Type) [Fintype I] (P ω : ZMod X → ℝ) (C ε : ℝ) :=
  ∀ f A, Palette I d k n f A →
    (𝔼 x, P x * f x ^ 2) ≤ C * ((𝔼 x, ω x * f x ^ 2) + A*A*ε)

lemma Deck.weighs {w : ZMod X → ℝ} (h : Deck I d k n (z-w) ε)
    (hc : 0 ≤ C) (hP : ∀ x, P X x ≤ C * z x) : weighs d k n I (P X) w C ε := by
  intro f A hf
  refine le_trans (b:= C * (𝔼 x, z x * f x ^ 2)) ?_ (mul_le_mul_of_nonneg_left ?_ hc)
  · exact (expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hP x)
      (sq_nonneg (f x))).trans_eq (by simp only [mul_assoc,←mul_expect])
  have hi := (abs_le.mp (h.product hf hf)).2
  simp only [Model.pair,Pi.mul_apply,Pi.sub_apply,sub_mul,expect_sub_distrib,←sq] at hi
  rw [sq A] at hi
  exact (sub_le_iff_le_add'.mp hi)

variable [DecidableEq I] [Nonempty I]

theorem Setting.price_palette (p : Setting) (hj : p.first ≤ j)
    (hy : Serves (Bool × I) (p.narrow j)) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    weighs d k n I (P (wheel n.factorial*N)) (omegaW n.factorial)
      (4.001 * Setting.fee j) ε := by
  filter_upwards [hy.deck hd hk he] with n hn
  filter_upwards [hn,p.wide_le hj n,p.prime_dom n] with N hN hm hp
  intro _
  have h := Setting.fee_pos j
  refine (hN).weighs (by positivity) fun x => (hp x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm x) (by norm_num)


end
end Linnik2.Cubes.Full.Half

end

/- InkRate -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable [NeZero X]

lemma ink_abs (he : 0 < ε) (hP : (𝔼 x, P X x) ≤ 2)
    (h : (𝔼 x, P X x * (f*g) x ^ 2) ≤ (ε/2)^2) :
    (𝔼 x, P X x * |f x| * |g x|) ≤ ε := by
  have h₁ : ε * (𝔼 x, P X x * |f x| * |g x|) ≤
      (ε/2)^2 * (𝔼 x, P X x) + 𝔼 x, P X x * (f*g) x ^ 2 := by
    simp only [mul_expect,←expect_add_distrib,Pi.mul_apply]
    refine expect_le_expect fun x _ => ?_
    have hh := sq_nonneg (ε/2 - |f x| * |g x|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
    linarith only [mul_nonneg (P_range x).1 hh]
  apply le_of_mul_le_mul_left _ he
  linarith only [h₁,h,sq_nonneg ε,mul_le_mul_of_nonneg_left hP (sq_nonneg (ε/2))]

def colorable (I : Type) [Fintype I] (d k n : ℕ) (R : ℝ) (f : ZMod X → ℝ) :=
  ∃ A, Palette I d k n f A ∧ A ≤ R

lemma colorable.fits {w : ZMod X → ℝ}
    (hw : weighs d k n I (P X) w D η) (hf : colorable I d k n R f)
    (h : (𝔼 x, w x * f x ^ 2) ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η) :
    (𝔼 x, P X x * f x ^ 2) ≤ D * (L+R*R*η) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine (hw f A hA).trans (mul_le_mul_of_nonneg_left (add_le_add h ?_) hD)
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self hA.nn ha) hη

omit [NeZero X] in
lemma colorable.mix (hf : colorable I d k n R f) (hg : colorable I d k n R g) :
    colorable (Bool × I) d k n (R*R) (f*g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,hA.product hB, mul_le_mul ha hb hB.nn (hA.nn.trans ha)⟩


end
end Linnik2.Cubes.Full.Half

end

/- InkPlan -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {Ω α β : Type} [Fintype Ω]

def Sep (P : Ω → ℝ) (U : α → Ink.Kernel Ω) (V : β → Ink.Kernel Ω) (ε : ℝ) :=
  ∃ A : Set Ω, (∀ i S D, D ⊆ A → |Ink.box P D S (U i)| ≤ ε) ∧
    (∀ j S D, A ⊆ S → A ⊆ D →
      |Ink.box P Set.univ Set.univ (V j) - Ink.box P S D (V j)| ≤ 2 * ε)

variable [NeZero X]

def Tinted (I : Type) [Fintype I] (d k n : ℕ) (R : ℝ) (P : ZMod X → ℝ)
    (U : α → Ink.Kernel (ZMod X)) :=
  ∀ i S, colorable I d k n R (Ink.trace P S (U i))

def Condition (I : Type) [Fintype I] (d k n : ℕ) (R L δ ε : ℝ) (P w : ZMod X → ℝ) :=
  ∀ {α β : Type} (U : α → Ink.Kernel (ZMod X)) (V : β → Ink.Kernel (ZMod X)),
    Tinted I d k n R P U → Tinted I d k n R P V →
    (∀ j x y, V j x y = V j y x) →
    (∀ j T, (𝔼 x, w x * Ink.trace P T (V j) x ^ 2) ≤ L) →
    (∀ i j S T, (𝔼 x, w x *
      (Ink.trace P S (U i) * Ink.trace P T (V j)) x ^ 2) ≤ δ) →
    Sep P U V ε

theorem distribution (hD : 0 < D) (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, ∃ η : ℝ, 0 < η ∧
      ∀ {X : ℕ} [NeZero X] {w : ZMod X → ℝ} {I : Type} [Fintype I] {d k n},
      (𝔼 x, P X x) ≤ 2 →
      weighs d k n I (P X) w D η →
      weighs d k n (Bool × I) (P X) w D η →
      Condition I d k n R L δ ε (P X) w := by
  obtain ⟨t,ht,h⟩ := Ink.kernels (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ D * (L+1)) he
  let δ := (t/2)^2 / (2*D)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun R => ?_⟩
  obtain ⟨η,hη,hr,hr'⟩ : ∃ η, 0 < η ∧ R*R*η ≤ 1 ∧ R*R*(R*R)*η ≤ δ := by
    have h₁ : 0 ≤ R*R := mul_self_nonneg _
    have h₂ : 0 ≤ R*R*(R*R) := mul_self_nonneg _
    let η := min (1 / (R*R+1)) (δ / (R*R*(R*R)+1))
    have hη : 0 < η := by unfold η; positivity
    refine ⟨η,hη,?_,?_⟩
    · linarith only [hη,(le_div_iff₀ (by positivity : 0 < R*R+1)).mp
        (show η ≤ 1/(R*R+1) from min_le_left ..)]
    · linarith only [hη,(le_div_iff₀ (by positivity : 0 < R*R*(R*R)+1)).mp
        (show η ≤ δ/(R*R*(R*R)+1) from min_le_right ..)]
  refine ⟨η,hη,?_⟩
  intro X _ w I _ d k n hm h₁ h₂ α β U V hu hv hsym hl hx
  refine h _ U V (fun x => (P_range x).1) hm hsym (fun j T => ?_) (fun i j S T => ?_)
  · exact ((hv j T).fits h₁ (hl j T) hD.le hη.le).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hr _) hD.le)
  · apply ink_abs ht hm
    refine (((hu i S).mix (hv j T)).fits h₂ (hx i j S T) hD.le hη.le).trans ?_
    have ha := div_mul_cancel₀ ((t/2)^2) (by positivity : 2*D ≠ 0)
    change δ * (2*D) = (t/2)^2 at ha
    linarith only [ha,mul_le_mul_of_nonneg_left hr' hD.le]


end
end Linnik2.Cubes.Full.Half

end

/- InkBridge -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

/-- For every fixed target accuracy, the tolerance for the fourth moment is
chosen before the depth and the size of the representing sums. There is no
restriction on the number of rows in either collection of kernels. -/
theorem prime_partition (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ, 0 < d → ∀ k : ℕ,
    2*exponent (Vertex (Bool × I)) < k →
    2*exponent (Vertex (Bool × (Bool × I))) < k → ∀ R : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Condition I d k n R L δ ε (P (wheel n.factorial*N)) (omegaW n.factorial) := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨j,⟨hj,h⟩,_,h'⟩ := ((p.arbitrary (Bool × I)).and
    (p.arbitrary (Bool × (Bool × I)))).exists
  have hc := Setting.fee_pos j
  obtain ⟨δ,hδ,hd⟩ := distribution (by positivity : 0 < 4.001 * Setting.fee j) hL he
  refine ⟨δ,hδ,?_⟩
  intro d h₀ k h₁ h₂ R
  obtain ⟨η,hη,hb⟩ := hd R
  filter_upwards [p.price_palette hj h h₀ h₁ hη, p.price_palette hj h' h₀ h₂ hη]
    with n hn hn'
  filter_upwards [hn,hn',(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    (PNT zero_lt_one)] with N hN hN' hP
  intro _
  refine hb ?_ hN hN'
  linarith only [(abs_le.mp hP).2]


end
end Linnik2.Cubes.Full.Half

end

/- AnchorUnit -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

lemma local_nn (hp : p.Prime) (x : ℤ) : 0 ≤ localUnit p x := by
  unfold localUnit
  split
  · exact le_rfl
  exact zero_le_one.trans (factor_bounds hp.two_le).1

lemma local_avg (hp : p.Prime) : Ram.avg p (localUnit p) = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : localUnit p = block (fun _ : Unit => 0) p := by funext x; simp [block]
  rw [he,block_eq]
  simpa [distinct,rate,ZMod.card,←one_div] using (factor_bounds hp.two_le).2.2

lemma local_save (hp : p.Prime) (hc : Ram.Cycle p F) (hf : ∀ x, F x ≤ F 0) :
    Ram.avg p (fun x => localUnit p x * F x) ≤ Ram.avg p F := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ht (x : ℤ) :
      localUnit p x * F x + F 0 ≤ F x + localUnit p x * F 0 := by
    by_cases hx : (x : ZMod p) = 0
    · rw [hc (x:=x) (y:=0) (by simpa using hx)]
      exact (add_comm ..).le
    rw [localUnit,ite_eq_right hx]
    linarith only [mul_nonneg (sub_nonneg.mpr (factor_bounds hp.two_le).1)
      (sub_nonneg.mpr (hf x))]
  have ha := Ram.avg_mono p ht
  have hv := local_avg hp
  have he := Ram.avg_one p
  simp only [Ram.avg,sum_add_distrib,←sum_mul,div_eq_mul_inv,add_mul,sum_const,card_range,nsmul_eq_mul] at ha hv he ⊢
  linarith only [ha,congrArg (· * F 0) hv,congrArg (· * F 0) he]

end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorGate -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

def gate (W p : ℕ) (x : ℤ) := if p ∣ W then localUnit p x else 1
def steps (V : ℕ) (s : I → ℤ) (p : ℕ) (x : ℤ) :=
  ∏ i, gate V p (x+s i)
def cost (H p : ℕ) := if p ∣ H then Sieve.Shell.factor p else 1

lemma gate_nn (W : ℕ) (hp : p.Prime) (x : ℤ) : 0 ≤ gate W p x := by
  unfold gate
  split
  · exact local_nn hp x
  · exact zero_le_one

lemma gate_cycle (W p : ℕ) : Ram.Cycle p (gate W p) := by
  intro x y h
  simp only [gate,localUnit,h]

lemma steps_cycle (V : ℕ) (s : I → ℤ) (p : ℕ) : Ram.Cycle p (steps V s p) := by
  intro x y h
  refine prod_congr rfl fun i _ => gate_cycle V p ?_
  rw [Int.cast_add,Int.cast_add,h]

lemma steps_nn (V : ℕ) (s : I → ℤ) (hp : p.Prime) (x : ℤ) : 0 ≤ steps V s p x :=
  prod_nonneg fun _ _ => gate_nn _ hp _

lemma gate_peak (V : ℕ) (hp : p.Prime) {b : ℤ} (hb : (b:ZMod p) ≠ 0) (x : ℤ) :
    gate V p (x+b) ≤ gate V p (0+b) := by
  rw [zero_add]
  unfold gate
  split
  · simp only [localUnit,ite_eq_right hb]
    split
    · exact zero_le_one.trans (factor_bounds hp.two_le).1
    · exact le_rfl
  · exact le_rfl

lemma steps_peak (V : ℕ) (hp : p.Prime) (ha : ∀ i, (s i:ZMod p) ≠ 0)
    (x : ℤ) : steps V s p x ≤ steps V s p 0 :=
  prod_le_prod₀ (fun _ _ => gate_nn _ hp _) fun i _ => gate_peak V hp (ha i) _

lemma local_pair (W V : ℕ) (hp : p.Prime)
    (ha : ¬p ∣ H → ∀ i, (s i:ZMod p) ≠ 0) :
    Ram.avg p (fun x => gate W p x * steps V s p x) ≤
      cost H p * Ram.avg p (steps V s p) := by
  by_cases hd : p ∣ H
  · rw [cost,ite_eq_left hd]
    have he : ∀ x, gate W p x ≤ Sieve.Shell.factor p := by
      intro x
      simp only [gate,localUnit]
      split_ifs <;> first | exact le_rfl | exact (factor_bounds hp.two_le).1 |
        exact zero_le_one.trans (factor_bounds hp.two_le).1
    apply (Ram.avg_mono p fun x =>
      mul_le_mul_of_nonneg_right (he x) (steps_nn V s hp x)).trans_eq
    simp only [Ram.avg,←mul_sum,mul_div_assoc]
  rw [cost,ite_eq_right hd,one_mul]
  by_cases hk : p ∣ W
  · simp only [gate,ite_eq_left hk]
    exact local_save hp (steps_cycle V s p) (steps_peak V hp (ha hd))
  simp only [gate,ite_eq_right hk,one_mul,le_refl]


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorEuler -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

lemma cost_upper (X : ℕ) (hH : 0 < H) :
    ∏ p ∈ X.primeFactors, cost H p ≤ euler H.primeFactors := by
  have h : X.primeFactors.filter (· ∣ H) ⊆ H.primeFactors := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h,hH.ne'⟩
  have hu := euler_mono_on (fun _ hp => Nat.prime_of_mem_primeFactors hp) h
  simpa only [euler,prod_filter,cost] using hu

variable [NeZero X]

lemma gate_prod (hw : W ∣ X) (hW : 0 < W) (x : ℤ) :
    ∏ p ∈ X.primeFactors, gate W p x = stamp W x := by
  have h : X.primeFactors.filter (· ∣ W) = W.primeFactors := by
    ext p
    rw [mem_filter,Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨t,h⟩ => ⟨t.1,h,hW.ne'⟩,
      fun ⟨hp,hp',_⟩ => ⟨⟨hp,hp'.trans hw,NeZero.ne _⟩,hp'⟩⟩
  rw [stamp,←h,prod_filter]
  rfl

lemma steps_prod (hv : V ∣ X) (hV : 0 < V) (s : I → ℤ) (x : ℤ) :
    ∏ p ∈ X.primeFactors, steps V s p x = ∏ i, stamp V (x+s i) := by
  unfold steps
  rw [Finset.prod_comm]
  exact prod_congr rfl fun _ _ => gate_prod hv hV _

lemma mean_factor (F : ℕ → ℤ → ℝ) (h : ∀ p, Ram.Cycle p (F p)) :
    Ram.avg X (fun x => ∏ p ∈ X.primeFactors, F p x) =
      ∏ p ∈ X.primeFactors, Ram.avg p (F p) := by
  have hu : Ram.Good X.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have ht : ∀ p ∈ X.primeFactors, Ram.Cycle p (F p) := fun p _ => h p
  rw [Ram.avg_dvd hu.pos (Ram.prod_cycle ht) (Nat.prod_primeFactors_dvd X),
    Ram.product_mean F hu ht]


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorPair -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

variable [NeZero X]

theorem pair_avg (hw : W ∣ X) (hW : 0 < W) (hv : V ∣ X) (hV : 0 < V)
    (hH : 0 < H) (ha : ∀ p, Nat.Prime p → ¬p ∣ H → ∀ i, (s i:ZMod p) ≠ 0) :
    Ram.avg X (fun x => stamp W x * ∏ i, stamp V (x+s i)) ≤
      euler H.primeFactors * Ram.avg X (fun x => ∏ i, stamp V (x+s i)) := by
  let A (p : ℕ) (x : ℤ) := gate W p x * steps V s p x
  have hc (p : ℕ) : Ram.Cycle p (A p) := by
    intro x y h
    exact congrArg₂ (· * ·) (gate_cycle W p h) (steps_cycle V s p h)
  have he (x : ℤ) : stamp W x * ∏ i, stamp V (x+s i) = ∏ p ∈ X.primeFactors, A p x := by
    unfold A
    rw [prod_mul_distrib,gate_prod hw hW,steps_prod hv hV]
  simp only [he]
  simp only [←steps_prod hv hV s]
  rw [mean_factor _ hc,mean_factor _ (steps_cycle V s)]
  have ht : ∀ p ∈ X.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_upper X hH)
    (prod_nonneg fun p hp => Ram.avg_nonneg p (steps_nn V s (ht _ hp))))
  rw [←prod_mul_distrib]
  refine prod_le_prod₀ ?_ fun p hp => local_pair W V (ht p hp) (ha p (ht p hp))
  intro p hp
  exact Ram.avg_nonneg p fun x => mul_nonneg (gate_nn W (ht p hp) x) (steps_nn V s (ht p hp) x)


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorExpect -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

variable [NeZero X]

lemma raw_stamp (hw : wheel n.factorial ∣ X) (z : ℤ) :
    wheelRaw n X z = stamp (wheel n.factorial) z := by
  have h := wheel_pos (Nat.factorial_pos n)
  rw [←(stamp_cycle (wheel n.factorial)).extend hw
    (x:=((z:ZMod X).val:ℤ)) (y:=z) (by simp),stamp_natural h]
  rfl

lemma reduce_stamp (hw : wheel n.factorial ∣ X) (x : ZMod X) (z : ℤ) :
    wheelRaw n X (x+z) = stamp (wheel n.factorial) (x.val+z) := by
  rw [←raw_stamp hw,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma to_expect (F : ℤ → ℝ) :
    Ram.avg X F = 𝔼 x : ZMod X, F x.val := by
  rw [Ram.avg_residue,expect_eq_sum_div_card,card_univ,ZMod.card]

theorem pair_expect (hw : wheel n.factorial ∣ X) (hv : wheel m.factorial ∣ X)
    (hH : 0 < H) (ha : ∀ p, Nat.Prime p → ¬p ∣ H → ∀ i, (s i:ZMod p) ≠ 0) :
    (𝔼 x, wheelRaw n X x * ∏ i, wheelRaw m X (x+s i)) ≤
      euler H.primeFactors * 𝔼 x : ZMod X, ∏ i, wheelRaw m X (x+s i) := by
  have h := pair_avg hw (wheel_pos (Nat.factorial_pos _)) hv
    (wheel_pos (Nat.factorial_pos _)) hH ha
  rw [to_expect,to_expect] at h
  have he (x : ZMod X) : wheelRaw n X x = stamp (wheel n.factorial) x.val := by
    rw [←raw_stamp hw,Int.cast_natCast,ZMod.natCast_zmod_val]
  simp only [he,reduce_stamp hv]
  exact h


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorPower -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

open Linnik2.Skew.Band.Mean
variable [NeZero X]

omit [NeZero X] in
lemma step_power (z : J → ℤ) (v : ZMod X → ℝ) (r : ℕ) (x : ZMod X) :
    shift (fun j => (z j : ZMod X)) v x ^ r =
      𝔼 t : Fin r → J, ∏ i, v (x+z (t i)) := by
  have h := prod_average (I:=Fin r) (J:=J) (fun _ i => v (x+z i))
  simpa only [shift_at,prod_const,card_univ,Fintype.card_fin] using h

lemma moment (hw : wheel n.factorial ∣ X) (hv : wheel m.factorial ∣ X)
    (hH : 0 < H) {z : J → ℤ} (ha : ∀ p, Nat.Prime p → ¬p ∣ H → ∀ i, (z i:ZMod p) ≠ 0)
    (r : ℕ) :
    (𝔼 x, wheelRaw n X x * shift (fun j => (z j : ZMod X)) (wheelRaw m X) x ^ r) ≤
      euler H.primeFactors *
        𝔼 x, shift (fun j => (z j : ZMod X)) (wheelRaw m X) x ^ r := by
  simp only [step_power,mul_expect]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_le_expect fun t _ => ?_
  rw [←mul_expect]
  exact pair_expect (s:=z ∘ t) hw hv hH fun p hp u i => ha p hp u (t i)

lemma ray_free (hp : Nat.Prime p) (hu : ¬p ∣ 2*h) (t : ℕ) :
    ((-((h*2^t : ℕ):ℤ) : ℤ):ZMod p) ≠ 0 := by
  have h₂ : ¬ p ∣ 2 := fun hd => hu (dvd_mul_of_dvd_left hd _)
  have hh : ¬ p ∣ h := fun hd => hu (dvd_mul_of_dvd_right hd _)
  rw [Int.cast_neg,Int.cast_natCast,neg_ne_zero,ne_eq,ZMod.natCast_eq_zero_iff]
  intro hd
  exact (hp.dvd_mul.mp hd).elim hh (fun hq => h₂ (hp.dvd_of_dvd_pow hq))

lemma terrain_cost (hw : wheel n.factorial ∣ X) (hv : wheel m.factorial ∣ X)
    (d : ℕ) (hh : 0 < h) (r : ℕ) :
    (𝔼 x, wheelRaw n X x * terrain m X d h x ^ r) ≤
      euler (2*h).primeFactors * 𝔼 x, terrain m X d h x ^ r := by
  let z (j : Fin (span d X)) := -((h*2^(d*j.val+1) : ℕ):ℤ)
  have hz : -ray X d h = (fun j => (z j:ZMod X)) := by
    funext j
    simp only [ray,Pi.neg_apply,z,Int.cast_neg,Int.cast_natCast]
  unfold terrain
  rw [hz]
  exact moment hw hv (by positivity) (fun _ hp u _ => ray_free hp u _) r


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorFlat -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Linnik2.Skew.Band.Mean
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

lemma flat_moment (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel m.factorial ∣ X → (𝔼 x, terrain m X d h x ^ r) ≤ C := by
  obtain ⟨q,hq⟩ := amp_window hd (2*h)
  let D := (d:ℝ)^r * marginalBound q.factorial r ampPrice
  refine ⟨|D|+1,by positivity,?_⟩
  intro m
  suffices H : ∀ᶠ X : ℕ in atTop, wheel m.factorial ∣ X →
      ∀ [NeZero X], (𝔼 x, terrain m X d h x ^ r) ≤ (|D|+1) from
    H.mono fun _ hx _ hw => hx hw
  apply eventually_quotient
  have hw := wheel_pos (Nat.factorial_pos m)
  filter_upwards [hq m,eventually_ge_atTop 1,
    (dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp he
  intro _
  let : NeZero N := ⟨by omega⟩
  let : NeZero (span d (wheel m.factorial*N)) := ⟨by omega⟩
  let : NeZero (d*span d (wheel m.factorial*N)) := ⟨(Nat.mul_pos hd (NeZero.pos _)).ne'⟩
  have h₀ := hN.moment (Nat.mul_pos (by decide : 0 < 2) hh) le_rfl hr false
  have h₁ : wheelRaw m (wheel m.factorial*N) = source false m.factorial (smallCut Unit N) :=
    funext wheelRaw_eq
  apply le_trans (b:=D) _ ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (d:ℝ)^r))
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  apply pow_le_pow_left₀ (terrain_nn ..)
  rw [terrain,h₁]
  exact sparse_major hd (fun z => source_nn _ _ _ z) h x


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorUniform -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Linnik2.Skew.Band.Mean
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

theorem anchored_moment (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel m.factorial ∣ X → ∀ n, wheel n.factorial ∣ X →
      (𝔼 x, wheelRaw n X x * terrain m X d h x ^ r) ≤ C := by
  obtain ⟨C,hC,hb⟩ := flat_moment hd hh hr
  have ht := euler_nn_on (S:=(2*h).primeFactors) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine ⟨euler (2*h).primeFactors * C + 1,by positivity,fun m => ?_⟩
  filter_upwards [hb m] with X hX
  intro _ hw n hn
  exact (terrain_cost hn hw d hh r).trans
    ((mul_le_mul_of_nonneg_left (hX hw) ht).trans (le_add_of_nonneg_right zero_le_one))

variable [NeZero X]

lemma raw_neg (hw : wheel n.factorial ∣ X) (x : ZMod X) :
    wheelRaw n X (-x) = wheelRaw n X x := by
  have hu (z : ℤ) : stamp (wheel n.factorial) (-z) = stamp (wheel n.factorial) z := by
    unfold stamp
    refine prod_congr rfl fun p _ => ?_
    simp only [localUnit,Int.cast_neg,neg_eq_zero]
  have hz := raw_stamp hw (-(x.val:ℤ))
  rw [hu,←raw_stamp hw (x.val:ℤ),Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] at hz
  exact hz

lemma terrain_rev (hw : wheel m.factorial ∣ X) (d h : ℕ) (x : ZMod X) :
    shift (ray X d h) (wheelRaw m X) x = terrain m X d h (-x) := by
  rw [terrain,shift_at,shift_at]
  refine expect_congr rfl fun i _ => ?_
  rw [Pi.neg_apply,←neg_add,raw_neg hw]

lemma moment_rev (hw : wheel n.factorial ∣ X) (hv : wheel m.factorial ∣ X)
    (d h r : ℕ) :
    (𝔼 x, wheelRaw n X x * shift (ray X d h) (wheelRaw m X) x ^ r) =
      𝔼 x, wheelRaw n X x * terrain m X d h x ^ r := by
  refine Fintype.expect_equiv (Equiv.neg _) _ _ fun x => ?_
  simp only [Equiv.neg_apply,raw_neg hw,terrain_rev hv]


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- AnchorPrime -/
section
namespace Linnik2.Cubes.Full.Strong.Origin
open Linnik2.Skew.Band.Mean
open Finset Real AP Sieve Sieve.Shell Filter Model Half
open Wheel hiding euler
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d h p q n m N W V a b H k r : ℕ} {s : I → ℤ} {F : ℤ → ℝ} {C : ℝ}

lemma raw_eq_weight (m X : ℕ) : wheelRaw m X = wheelWeight (wheel m.factorial) X := by
  funext x
  rw [wheelRaw,scale,wheelWeight,ordinary]
  have ht : 0 < (wheel m.factorial).totient :=
    Nat.totient_pos.mpr (wheel_pos (Nat.factorial_pos m))
  have hu : residueMass m.factorial = (wheel m.factorial : ℝ)/(wheel m.factorial).totient := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr ht.ne'),mul_comm]
    exact totient_euler _
  rw [hu]

theorem prime_moment (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel m.factorial ∣ X →
      (𝔼 x, Half.P X x * terrain m X d h x ^ r) ≤ C := by
  obtain ⟨C,hC,hb⟩ := anchored_moment hd hh hr
  refine ⟨C+1,by positivity,fun m => ?_⟩
  have ht := zero_le_one.trans (residue_ge m.factorial)
  let : NeZero (wheel m.factorial) := ⟨(wheel_pos (Nat.factorial_pos m)).ne'⟩
  filter_upwards [hb m,uniform_inv (T:=wheel m.factorial) (residueMass m.factorial ^ r)
    (pow_nonneg ht _) zero_lt_one,(span_grows hd).eventually_ge_atTop 1] with X ha hw hs
  intro _ hm
  let : NeZero (span d X) := ⟨by omega⟩
  have hv := hw hm (fun x => terrain m X d h x ^ r)
    (fun x y => congrArg (·^r) (terrain_inv hm d h x y))
    (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (cube.mp (cube_shift (-(ray X d h)) (raw_cap m X)) x) _)
  rw [←raw_eq_weight] at hv
  simp only [sub_mul,expect_sub_distrib] at hv
  linarith only [(abs_le.mp hv).2,ha hm m hm]


end
end Linnik2.Cubes.Full.Strong.Origin

end

/- SailBound -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

lemma four_part (ht : 0 ≤ t) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    t*q*r^2 ≤ t^4 + q^4 + r^4 := by
  let b := max t (max q r)
  have h₁ : t ≤ b := le_max_left ..
  have h₂ : q ≤ b := (le_max_left ..).trans (le_max_right ..)
  have h₃ : r ≤ b := (le_max_right ..).trans (le_max_right ..)
  have hb := ht.trans h₁
  calc
    _ ≤ b*b*b^2 := by gcongr
    _ = b^4 := by ring
    _ ≤ _ := by
      unfold b
      simp only [max_def]
      split_ifs <;> linarith only [pow_nonneg ht 4,pow_nonneg hq 4,pow_nonneg hr 4]

lemma five_part (ht : 0 ≤ t) (hq : 0 ≤ q) :
    t^4*q ≤ t^5 + q^5 := by
  rcases le_total q t with h|h
  · rw [pow_succ t 4]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg ht _)).trans
      (le_add_of_nonneg_right (pow_nonneg hq _))
  rw [pow_succ q 4]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h _) hq).trans
    (le_add_of_nonneg_left (pow_nonneg ht _))

def toll (a : ι → G) (w b y : G → ℝ) :=
  (shift a b)^5 + shift a (b*((shift (-a) w)^4 + y^4))

lemma toll_nn (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (y : G → ℝ)
    (a : ι → G) (x : G) : 0 ≤ toll a w b y x := by
  rw [toll,Pi.add_apply,Pi.pow_apply]
  apply add_nonneg (pow_nonneg (shift_positive a hb x) _)
  apply shift_positive
  intro z
  rw [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.pow_apply]
  exact mul_nonneg (hb z) (add_nonneg (pow_nonneg (shift_positive _ hw _) _)
    (by positivity))

end
end Linnik2.Sail

end

/- SailCost -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

lemma price (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x)
    (hy : ∀ x, 0 ≤ y x) (hm : 0 ≤ M) (a : ι → G) (x : G) :
    M * shift a (b*y^2*shift (-a) w) x ≤ M^5 + toll a w b y x := by
  have hu : M * shift a (b*y^2*shift (-a) w) x ≤
      M^4 * shift a b x + shift a (b*((shift (-a) w)^4 + y^4)) x := by
    rw [shift_at,shift_at,shift_at,mul_expect,mul_expect,←expect_add_distrib]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
    refine expect_le_expect fun i _ => ?_
    have he := mul_le_mul_of_nonneg_left
      (four_part hm (shift_positive (-a) hw (x+a i)) (hy (x+a i))) (hb (x+a i))
    linarith only [he]
  refine hu.trans ?_
  rw [toll,Pi.add_apply,Pi.pow_apply,←add_assoc]
  exact add_le_add_left (five_part hm (shift_positive a hb x)) _

variable [Fintype G]

theorem point (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x)
    (hy : ∀ x, 0 ≤ y x) (hm : 0 ≤ M) (a : ι → G) (f : G → ℝ) :
    M * wsize (b*y^2) (shift (-a) (w*f)) ≤
      M^5 * wsize w f + wsize (w*toll a w b y) f := by
  have he : wsize (b*y^2) (shift (-a) (w*f)) ≤
      pair (b*y^2*shift (-a) w) (shift (-a) (w*f^2)) := by
    refine expect_le_expect fun x _ => ?_
    rw [Pi.mul_apply _ (shift _ w),mul_assoc]
    apply mul_le_mul_of_nonneg_left (shift_cost _ hw _ _)
    rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_nonneg (hb x) (sq_nonneg _)
  rw [pair_adj,neg_neg] at he
  apply le_trans (mul_le_mul_of_nonneg_left he hm)
  simp only [Model.pair,wsize,mul_expect,←expect_add_distrib,Pi.mul_apply,Pi.pow_apply]
  refine expect_le_expect fun x _ => ?_
  have hc := mul_le_mul_of_nonneg_left (price hw hb hy hm a x)
    (mul_nonneg (hw x) (sq_nonneg (f x)))
  linarith only [hc]


end
end Linnik2.Sail

end

/- SailMean -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable [Fintype G]

lemma toll_mean (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (a : ι → G) :
    pair w (toll a w b y) ≤ pair w ((shift a b)^5) +
      2 * pair b ((shift (-a) w)^5) + pair b (y^5) := by
  have he (u v : G → ℝ) : pair w (u+v) = pair w u + pair w v := by
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [toll,he,pair_adj a w,add_assoc]
  apply add_le_add_right
  simp only [Model.pair,mul_expect,←expect_add_distrib,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  refine expect_le_expect fun x _ => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (five_part (hy x) (shift_positive (-a) hw x)) (hb x)]

theorem stable (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (hd : 0 ≤ D) (hm : 0 < M) (hc : D*C ≤ M*ε/2)
    (ht : pair w (toll a w b y) ≤ C)
    (hl : wsize (w*toll a w b y) f ≤ D * pair w (toll a w b y))
    (hf : wsize w f ≤ ε / (2*M^4)) :
    wsize (b*y^2) (shift (-a) (w*f)) ≤ ε := by
  apply le_of_mul_le_mul_left _ hm
  have ht' := hl.trans ((mul_le_mul_of_nonneg_left ht hd).trans hc)
  have hs := (le_div_iff₀ (by positivity : 0 < 2*M^4)).mp hf
  linarith only [point hw hb hy hm.le a f,ht',mul_le_mul_of_nonneg_left hs hm.le]


end
end Linnik2.Sail

end

/- SailWheel -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

abbrev meter (n m q X d h t j : ℕ) :=
  toll (ray X d h) (wheelRaw n X) (wheelRaw m X) (terrain q X t j)

lemma meter_nn (n m q X d h t j : ℕ) (x : ZMod X) :
    0 ≤ meter n m q X d h t j x :=
  toll_nn (raw_nn n X) (raw_nn m X) _ _ _

theorem meter_limit (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m q : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel n.factorial ∣ X → wheel m.factorial ∣ X → wheel q.factorial ∣ X →
    pair (wheelRaw n X) (meter n m q X d h t j) ≤ C := by
  obtain ⟨B,hB,hb⟩ := anchored_moment hd hh (by decide : 5 ≤ 8)
  obtain ⟨D,hD,he⟩ := anchored_moment ht hj (by decide : 5 ≤ 8)
  refine ⟨B+2*B+D,by positivity,fun n m q => ?_⟩
  filter_upwards [hb m,hb n,he q] with X h₁ h₂ h₃
  intro _ hn hm hq
  apply le_trans (toll_mean (raw_nn n X) (raw_nn m X) (terrain_nn q X t j) (ray X d h))
  simp only [Model.pair,Pi.pow_apply]
  rw [moment_rev hn hm]
  exact add_le_add (add_le_add (h₁ hm n hn)
    (mul_le_mul_of_nonneg_left (h₂ hn m hm) (by norm_num))) (h₃ hq m hm)


end
end Linnik2.Sail

end

/- KeelSplit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

def refineTag (d b : ℕ) (a : J → Fin k → ℕ) (u : J × WordSpace b k) (i : Fin k) :=
  a u.1 i * 2^(d*(u.2 i).val)

def share (b k : ℕ) (u : J → ZMod X → ℝ) (t : J × WordSpace b k) (x : ZMod X) :=
  u t.1 x / (Fintype.card (WordSpace b k) : ℝ)

omit [Fintype J] in
lemma refineTag_positive (d b : ℕ) (ha : ∀ i j, 0 < a i j) :
    ∀ u i, 0 < refineTag d b a u i :=
  fun u i => Nat.mul_pos (ha u.1 i) (by positivity)

omit [Fintype J] in
lemma share_bound [NeZero b] {u : J → ZMod X → ℝ}
    (hu : ∀ i x, |u i x| ≤ R) (t : J × WordSpace b k) (x : ZMod X) :
    |share b k u t x| ≤ R := by
  rw [share,abs_div,Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr Fintype.card_pos)).trans (hu _ _)

lemma refineTag_expand (d b : ℕ) (a : J → Fin k → ℕ) (u : J → ZMod X → ℝ) (x : ZMod X) :
    rowSum (d*b) (refineTag d b a) (share b k u) x =
      ∑ i, probeList (span (d*b) X*b) d (a i) (u i) x := by
  rw [rowSum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [refined_probe,expect_eq_sum_div_card,card_univ]
  simp only [fullTest,probeList,share,refineTag,←expect_div,sum_div]


end
end Linnik2.Cubes.Full.Half

end

/- KeelRead -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

lemma split_close (a : J → Fin k → ℕ) (hd : 0 < d) (hb : 0 < b)
    (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ u : J → ZMod X → ℝ, (∀ i x, |u i x| ≤ D) → ∀ x,
    |rowSum d a u x - rowSum (d*b) (refineTag d b a) (share b k u) x| ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [round_multi k hd hb hD hδ] with X hX
  intro u hu x
  rw [refineTag_expand,rowSum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hX.2.2 _ _ (hu i) x).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (Fintype.card J:ℝ) ≤ Fintype.card J+1 by simp)
    hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

lemma Reads.read_shade [NeZero X] {V : ZMod X → ℝ}
    {c : ℕ} (he : 0 < ε) (hw : w ∣ wheel r.factorial) (hx : w ∣ X)
    (H : Reads r k c ((w.totient:ℝ)*D) (ε/((Fintype.card J:ℝ)+1)) V)
    (ha : ∀ i j, 0 < a i j ∧ a i j ≤ c)
    (u : J → ZMod X → ℝ) (hu : ∀ i x, |u i x| ≤ D) :
    |pair V (color l * rowSum r.factorial a u)| ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have hh (i : J) : |pair V (color l * fullTest X r.factorial (a i) (u i))| ≤ δ := by
    rw [show color l * fullTest X r.factorial (a i) (u i) =
        fullTest X r.factorial (a i) (colorInput (color l) (a i) (u i)) from
        funext fun x => (multicolor hw (color_inv l hx) _ _ x).symm]
    refine H _ (ha i) _ (cube.mpr fun x => ?_)
    rw [colorInput,abs_mul,abs_of_nonneg (color_nn ..)]
    exact mul_le_mul (color_le ..) (hu i x) (abs_nonneg _) (Nat.cast_nonneg _)
  simp only [Model.pair,Pi.mul_apply,rowSum,mul_sum,expect_sum_comm] at hh ⊢
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hh i).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (Fintype.card J:ℝ) ≤ Fintype.card J+1 by simp)
    hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- KeelCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

lemma gray (n N : ℕ) : localWheel n N neutral = omegaW n.factorial := by
  change color neutral * omegaW n.factorial = _
  rw [color_trivial,one_mul]

lemma shade_cost [NeZero N] (l : (ZMod w)ˣ) (F Z : Dom n N → ℝ)
    (hp : 2 * pair (localPrime n N l) F ≤ C + wsize (localWheel n N l) F + ε)
    (he : |pair (errorSignal n N neutral Z) (color l * F)| ≤ η)
    (hz : wsize (localWheel n N neutral) (Z-F) ≤ δ) :
    wsize (localWheel n N l) Z ≤ C + ε + 2 * η + (w.totient:ℝ)*δ := by
  have e : wsize (localWheel n N l) Z =
      2*pair (localPrime n N l) F - wsize (localWheel n N l) F -
        2*pair (errorSignal n N neutral Z) (color l * F) + wsize (localWheel n N l) (Z-F) := by
    simp only [wsize,Model.pair,errorSignal,localPrime,localWheel,color_trivial,
      Pi.sub_apply,Pi.mul_apply,Pi.one_apply,mul_expect,←expect_sub_distrib,←expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    ring
  have h : wsize (localWheel n N l) (Z-F) ≤ (w.totient:ℝ)*δ := by
    rw [gray] at hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
    rw [wsize,wsize,mul_expect]
    refine expect_le_expect fun x _ => ?_
    rw [localWheel,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (color_le l x) (scale_nn ..)) (sq_nonneg _)
  linarith only [e,h,hp,(abs_le.mp he).1]

lemma gap_close [NeZero N] {U : Dom n N → ℝ} (hz : wsize (localWheel n N neutral) (Z-F) ≤ δ)
    (hf : ∀ x, |F x - U x| ≤ R) :
    wsize (localWheel n N neutral) (Z-U) ≤ 2*δ + 2*R^2 := by
  rw [gray,wsize] at hz ⊢
  have h := wheel_mean (N:=N) (Nat.factorial_pos n)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hz zero_le_two)
    (le_of_eq (show 2*R^2*(𝔼 x : Dom n N, omegaW n.factorial x) = 2*R^2 by rw [h,mul_one])))
  rw [mul_expect,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.sub_apply]
  have hw : 0 ≤ omegaW n.factorial x := scale_nn ..
  have hu : (Z x - U x)^2 ≤ 2*(Z x - F x)^2 + 2*R^2 := by
    nlinarith only [sq_le_sq.mpr ((hf x).trans (le_abs_self _)),sq_nonneg (Z x - 2*F x + U x)]
  linarith only [mul_le_mul_of_nonneg_left hu hw]


end
end Linnik2.Cubes.Full.Half

end

/- KeelOffer -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

def LowCost (l : (ZMod w)ˣ) (ε : ℝ) (_ : Unit) : Demand :=
  fun n N Z => ∀ [NeZero N], wsize (localWheel n N l) Z ≤ 4.287 + ε

lemma offer_low [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (hm : 16384 < m) (he : 0 < ε) : Offers s m neutral (LowCost l ε) := by
  have hw' : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  let δ := ε/(8*w.totient)
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨δ,hδ,fun V => ?_⟩
  let r := max V.stage q
  let d := V.stage.factorial
  have hd : 0 < d := Nat.factorial_pos _
  have hr : w ∣ wheel r.factorial := hw.trans (wheel_chain (le_max_right ..))
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial (show V.stage ≤ r from le_max_left ..)
  change r.factorial = d*b at hb
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  let a : Table m V.count → Fin m → ℕ := label
  let c := V.count*2^(d*b)
  let J := Table m V.count × WordSpace b m
  have ha (i : J) (j : Fin m) : 0 < refineTag d b a i j ∧ refineTag d b a i j ≤ c := by
    have h := tags_ok hd (label_positive i.1 j) i.2 j
    exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ (i.1 j).isLt)⟩
  have hD := V.pos
  have hR : 0 < (w.totient:ℝ) * V.radius := by positivity
  have hE : 0 < ε/8/((Fintype.card J:ℝ)+1) := by positivity
  have hs := split_close a hd hb' hD (Real.sqrt_pos.mpr hδ)
  have hp := wide_list l (Nat.factorial_pos r) hr hm (fun i j => (ha i j).1)
    V.radius (show 0 < ε/4 by positivity)
  refine ⟨(),_,block_reads 1 r m c hR hE,?_⟩
  filter_upwards [hp,eventually_ge_atTop r] with n hn high
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually hs] with N hN hf
  intro _ ht F Z hF _ hz hv _
  obtain ⟨u,hu,rfl⟩ := hF
  have hx := hr.trans ((wheel_chain high).trans (dvd_mul_right _ N))
  have hu' := share_bound (b:=b) (k:=m) hu
  have hh := hN ht _ hu'
  have hy := Reads.read_shade (l:=l) (show 0 < ε/8 by positivity) hr hx hv ha _ hu'
  have hg := gap_close hz (hf u hu)
  rw [←hb] at hg
  have hi := shade_cost l _ _ hh hy hg
  rw [Real.sq_sqrt hδ.le] at hi
  have hj : (w.totient:ℝ)*δ = ε/8 := by
    unfold δ
    field_simp
  linarith only [hi,hj]


end
end Linnik2.Cubes.Full.Half

end

/- KeelTwist -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

lemma Run.local_energy [NeZero w] (o : Run s m neutral η) (l : (ZMod w)ˣ)
    (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ x in o.models, wsize (localWheel x.level x.period l) x.signal ≤ 4.287 + ε := by
  obtain ⟨_,h⟩ := o.select (offer_low l hw o.depth he)
  exact h.mono fun x hx => hx

lemma cast_mul_val [NeZero X] (hw : w ∣ X) (t : ℤ) (x : ZMod X) :
    (((t*x : ZMod X).val:ℕ) : ZMod w) = t * (x.val : ZMod w) := by
  rw [←map_natCast (ZMod.castHom hw (ZMod w)),ZMod.natCast_zmod_val,map_mul,map_intCast,
    ←map_natCast (ZMod.castHom hw (ZMod w)) x.val,ZMod.natCast_zmod_val]

lemma twist_mass [NeZero N] (l u : (ZMod w)ˣ) (hw : w ∣ wheel n.factorial) :
    (𝔼 x : Dom n N, localWheel n N l x) = (𝔼 x, localWheel n N u x) := by
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have h := hw.trans hx
  obtain ⟨t,ht,he⟩ := paint_twist h u l
  refine Fintype.expect_equiv ht.unit.mulLeft _ _ fun x => ?_
  change _ = localWheel n N u ((t:Dom n N)*x)
  have ep : paint u (((t:Dom n N)*x).val:ℤ) = paint l x.val := by
    rw [←he]
    simp only [paint,Int.cast_natCast,Int.cast_mul,cast_mul_val h]
  have ec : (wheel n.factorial).Coprime ((t:Dom n N)*x).val ↔
      (wheel n.factorial).Coprime x.val := by
    conv_lhs => rw [Nat.coprime_comm]
    conv_rhs => rw [Nat.coprime_comm]
    rw [←ZMod.isUnit_iff_coprime,
      ←ZMod.isUnit_iff_coprime,cast_mul_val hx,(unit_reduce hx ht).mul_left_iff]
  simp only [localWheel,color,ep,←wheelRaw_eq,wheelRaw,scale,ec]


end
end Linnik2.Cubes.Full.Half

end

/- KeelAverage -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

lemma mean_colors [NeZero w] [NeZero N] (hw : w ∣ wheel n.factorial)
    (hF : Invariant w F) (x : Dom n N) :
    (𝔼 l : (ZMod w)ˣ, localWheel n N l x * F (↑l.val.val)) = omegaW n.factorial x * F x := by
  by_cases hh : (wheel n.factorial).Coprime x.val
  · have hu : IsUnit (x.val : ZMod w) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hh.symm.of_dvd_right hw)
    have he (l : (ZMod w)ˣ) : (x.val : ZMod w) = l.val ↔ l = hu.unit :=
      ⟨fun e => Units.ext e.symm,by rintro rfl;rfl⟩
    rw [expect_eq_sum_div_card,card_univ,ZMod.card_units_eq_totient]
    have ht : (w.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
    have hy : F (↑hu.unit.val.val) = F x := by
      rw [IsUnit.unit_spec,ZMod.val_natCast]
      exact (inv_at hF x).symm
    simp only [localWheel,color,paint,Int.cast_natCast,he,mul_ite,ite_mul,mul_zero,zero_mul,
      sum_ite_eq',mem_univ,ite_true,hy,mul_one]
    field_simp
  · have hz : omegaW n.factorial x = 0 := by rw [←wheelRaw_eq,wheelRaw,scale,ite_eq_right hh]
    simp [localWheel,hz]

lemma mass_unit [NeZero w] [NeZero N] (hw : w ∣ wheel n.factorial)
    (l : (ZMod w)ˣ) : (𝔼 x : Dom n N, localWheel n N l x) = 1 := by
  have hv : Invariant w (fun _ : Dom n N => (1:ℝ)) := fun _ _ => rfl
  have h (x : Dom n N) := mean_colors hw hv x
  simp only [mul_one] at h
  calc
    _ = 𝔼 u : (ZMod w)ˣ, 𝔼 x, localWheel n N u x := by
      simp_rw [←twist_mass l _ hw,expect_const univ_nonempty]
    _ = 1 := by rw [expect_comm];simp_rw [h];exact wheel_mean (Nat.factorial_pos _)


end
end Linnik2.Cubes.Full.Half

end

/- KeelLocal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

def Budget [NeZero X] (w : ℕ) (g z : ZMod X → ℝ) (A : ℝ) : Prop :=
  ∀ v : ZMod X → ℝ, Invariant w v → (∀ x, 0 ≤ v x) →
    (𝔼 x, g x * z x^2 * v x) ≤ A * (𝔼 x, g x * v x)

theorem budget_of_classes [NeZero w] [NeZero N] (hw : w ∣ wheel n.factorial)
    (hz : ∀ l : (ZMod w)ˣ, wsize (localWheel n N l) Z ≤ A) :
    Budget w (omegaW n.factorial) Z A := by
  intro v hv hp
  have he (x : Dom n N) :
      omegaW n.factorial x * Z x^2 * v x =
        𝔼 l : (ZMod w)ˣ, localWheel n N l x * Z x^2 * v ↑l.val.val := by
    rw [mul_right_comm,←mean_colors hw hv,expect_mul]
    exact expect_congr rfl fun _ _ => mul_right_comm ..
  simp_rw [he,←mean_colors hw hv]
  rw [expect_comm,expect_comm (f:=fun x l => localWheel n N l x * v ↑l.val.val),mul_expect]
  refine expect_le_expect fun l _ => ?_
  rw [←expect_mul,←expect_mul,mass_unit hw l,one_mul]
  exact mul_le_mul_of_nonneg_right (hz l) (hp _)

theorem Run.local_budget [NeZero w] (o : Run s (m+1) neutral η)
    (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ x in o.models, Budget w (wheelRaw x.level x.modulus) x.signal (4.287 + ε) := by
  filter_upwards [eventually_all.mpr (fun l => o.local_energy l hw he),
    o.tends.eventually_ge_atTop q] with x hx hn
  simpa only [show wheelRaw x.level x.modulus = omegaW x.level.factorial (N:=x.period)
    from funext wheelRaw_eq] using budget_of_classes (hw.trans (wheel_chain hn)) hx


end
end Linnik2.Cubes.Full.Half

end

/- BermClose -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma Resolution.cap_of_has [NeZero (span d X)] {Q : Resolution s}
    (hd : d = Q.stage.factorial) (hf : Q.has m f) (x : ZMod X) :
    |f x| ≤ (Fintype.card (Table m Q.count) : ℝ) * Q.radius := by
  subst d
  obtain ⟨u,hu,rfl⟩ := hf
  rw [rowSum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
    fullTest_bound _ (hu i) _).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

abbrev primeBase (x : Sample) := wheelRaw x.level x.modulus

lemma Run.close_train (o : Run s (k+1) neutral η) (hδ : 0 < δ) :
    ∃ Q : Resolution s, ∃ U : FieldAt, ∃ D : ℝ, 0 < D ∧
    ∀ᶠ x in o.models, Q.has (k+1) (U x) ∧ (∀ z, |U x z| ≤ D) ∧
      wsize (primeBase x) (x.signal - U x) ≤ δ := by
  let C (Q : Resolution s) : Demand := fun n N Z => ∀ [NeZero N],
    ∃ F : Dom n N → ℝ, Q.has (k+1) F ∧ wsize (localWheel n N neutral) (Z-F) ≤ δ
  have hc : Offers s (k+1) neutral C := by
    refine ⟨δ,hδ,fun Q => ⟨Q,_,block_reads 1 1 (k+1) 1 zero_lt_one zero_lt_one,?_⟩⟩
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ F _ h _ hz _ _ =>
      ⟨F,h,hz⟩
  obtain ⟨Q,hQ⟩ := o.select hc
  let D := (Fintype.card (Table (k+1) Q.count) : ℝ) * Q.radius + 1
  have hp := Q.pos
  let P (x : Sample) (F : x.Func) := Q.has (k+1) F ∧ wsize (primeBase x) (x.signal-F) ≤ δ
  let U : FieldAt := fun x => if h : ∃ F, P x F then h.choose else 0
  refine ⟨Q,U,D,by unfold D;positivity,?_⟩
  filter_upwards [hQ,o.span (Nat.factorial_pos Q.stage)] with x h hs
  have h₀ : ∃ F, P x F := by
    unfold P primeBase
    rw [show wheelRaw x.level x.modulus = omegaW x.level.factorial (N:=x.period) from
      funext wheelRaw_eq,←gray]
    exact h
  have hu : P x (U x) := by rw [show U x = h₀.choose from dite_eq_left h₀];exact h₀.choose_spec
  let : NeZero (Skew.Band.Mean.span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  exact ⟨hu.1,fun z => (Resolution.cap_of_has rfl hu.1 z).trans
    (le_add_of_nonneg_right zero_le_one),hu.2⟩


end
end Linnik2.Cubes.Full.Half

end

/- BermScore -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def Shade (q : ℕ) (f : ZMod X → ℝ) :=
  Invariant (wheel q.factorial) f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

def mark [NeZero X] (g f z : ZMod X → ℝ) := 𝔼 x, g x * (f x^2-20) * z x

def shadeOff (f z : ZMod X → ℝ) : ZMod X → ℝ := fun x => f x * (1-z x)

def shadeAdd (f z : ZMod X → ℝ) : ZMod X → ℝ := fun x => f x + (1-f x)*z x

lemma shade_start (q X : ℕ) : Shade q (0 : ZMod X → ℝ) :=
  ⟨fun _ _ => rfl, fun _ => ⟨le_rfl,zero_le_one⟩⟩

lemma Shade.add (hf : Shade q f) (hz : Shade r z) : Shade (max q r) (shadeAdd f z) := by
  refine ⟨fun x y => ?_,fun x => ?_⟩
  · simp only [shadeAdd,inv_widen (wheel_chain (le_max_left q r)) hf.1 x y,
      inv_widen (wheel_chain (le_max_right q r)) hz.1 x y]
  · have h := sub_nonneg.mpr (hf.2 x).2
    exact ⟨add_nonneg (hf.2 x).1 (mul_nonneg h (hz.2 x).1),
      (add_le_add_right (mul_le_of_le_one_right h (hz.2 x).2) (f x)).trans_eq (by ring)⟩

lemma Shade.bound (hz : Shade q z) (hf : ∀ x, |f x| ≤ D) (x : ZMod X) :
    |shadeOff f z x| ≤ D := by
  rw [shadeOff,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hz.2 x).2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (hz.2 x).1)).trans (hf _)

lemma mark_add [NeZero X] {v : ZMod X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hz : Shade q z) (hv : Shade r v) :
    mark g f z + mark g (shadeOff f z) v ≤ mark g f (shadeAdd z v) := by
  rw [mark,mark,mark,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have a := mul_nonneg (hz.2 x).1 (sub_nonneg.mpr (hz.2 x).2)
  have b := add_nonneg (mul_nonneg (sq_nonneg (f x)) a)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (hz.2 x).1)
  unfold shadeOff shadeAdd
  linarith only [mul_nonneg (mul_nonneg (hg x) b) (hv.2 x).1]

lemma mark_bound [NeZero X] (hg : ∀ x, 0 ≤ g x) (hz : Shade q z) :
    mark g f z ≤ wsize g f := by
  refine expect_le_expect fun x _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num : (0:ℝ)≤20)) (hz.2 x).1).trans
      (mul_le_of_le_one_right (sq_nonneg _) (hz.2 x).2)) (hg x)


end
end Linnik2.Cubes.Full.Half

end

/- BermPick -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def Holds (𝒱 : Ultrafilter Sample) (U χ : FieldAt) (q : ℕ) (D : ℝ) :=
  ∀ᶠ x in 𝒱, Shade q (χ x) ∧ D ≤ mark (primeBase x) (U x) (χ x)

def Fair (𝒱 : Ultrafilter Sample) (V : FieldAt) (δ : ℝ) :=
  ∀ r : ℕ, ∀ᶠ x in 𝒱, ∀ v : x.Func, Shade r v → mark (primeBase x) (V x) v ≤ δ

lemma Holds.improve (hc : Holds 𝒱 U χ q D)
    (hf : ¬Fair 𝒱 (fun x => shadeOff (U x) (χ x)) δ) :
    ∃ r : ℕ, ∃ V : FieldAt, Holds 𝒱 U V r (D+δ) := by
  obtain ⟨r,hr⟩ := not_forall.mp hf
  let P (x : Sample) (v : x.Func) := Shade r v ∧
    δ < mark (primeBase x) (shadeOff (U x) (χ x)) v
  let v : FieldAt := fun x => if h : ∃ a, P x a then h.choose else 0
  refine ⟨max q r,fun x => shadeAdd (χ x) (v x),?_⟩
  filter_upwards [hc,Ultrafilter.eventually_not.mpr hr] with x hx h
  have hv : ∃ a, P x a := by simpa only [P,not_forall,not_le,exists_prop] using h
  have hh : P x (v x) := by rw [show v x = hv.choose from dite_eq_left hv];exact hv.choose_spec
  exact ⟨hx.1.add hh.1,(add_le_add hx.2 hh.2.le).trans
    (mark_add (raw_nn x.level x.modulus) hx.1 hh.1)⟩

theorem choose_shade (hU : ∀ᶠ x in 𝒱, wsize (primeBase x) (U x) ≤ D)
    (he : 0 < ε) :
    ∃ q : ℕ, ∃ χ : FieldAt, Holds 𝒱 U χ q 0 ∧ Fair 𝒱 (fun x => shadeOff (U x) (χ x)) ε := by
  by_contra! h
  have aux (n : ℕ) : ∃ q : ℕ, ∃ χ : FieldAt, Holds 𝒱 U χ q (n*ε) := by
    induction n with
    | zero =>
      exact ⟨1,fun _ => 0,Eventually.of_forall fun x => ⟨shade_start ..,by simp [mark]⟩⟩
    | succ n ih =>
      obtain ⟨q,χ,hχ⟩ := ih
      have hu : Holds 𝒱 U χ q 0 := by
        filter_upwards [hχ] with x hx
        exact ⟨hx.1,le_trans (by positivity) hx.2⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact hχ.improve (h q χ hu)
  obtain ⟨n,hn⟩ := exists_nat_gt (D/ε)
  obtain ⟨q,χ,hχ⟩ := aux n
  obtain ⟨x,hx,hx'⟩ := (hU.and hχ).exists
  exact ((div_lt_iff₀ he).mp hn).not_ge (hx'.2.trans ((mark_bound (raw_nn x.level x.modulus) hx'.1).trans hx))


end
end Linnik2.Cubes.Full.Half

end

/- BermGap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {v : ZMod X → ℝ}

lemma shade_point {x y c : ℝ} (hc : 0 ≤ c) (h : c ≤ 1) :
    (x-y*(1-c))^2 + c*(y^2-20)/2 ≤ 2*(x-y)^2 + 2*(x^2-5)*c := by
  have he : (x-y*(1-c))^2 ≤ (1-c)*(x-y)^2 + c*x^2 := by
    linarith only [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h)) (sq_nonneg y)]
  linarith only [he,mul_nonneg hc (sq_nonneg (y-2*x)),mul_nonneg hc (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-y))]

lemma shade_gap [NeZero X] (hg : ∀ x, 0 ≤ g x)
    (hz : Budget (wheel q.factorial) g z 5) (hv : Shade q v)
    (hh : 0 ≤ mark g f v) (hf : wsize g (z-f) ≤ δ) :
    wsize g (z-shadeOff f v) ≤ 2*δ := by
  have h₁ := hz v hv.1 (fun x => (hv.2 x).1)
  have he : wsize g (z-shadeOff f v) + mark g f v / 2 ≤
      2*wsize g (z-f) + 2*((𝔼 x, g x * z x^2 * v x) - 5 * (𝔼 x, g x * v x)) := by
    simp only [wsize,mark,mul_expect,expect_div,←expect_sub_distrib,←expect_add_distrib,
      Pi.sub_apply,shadeOff]
    refine expect_le_expect fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (shade_point (x:=z x) (y:=f x) (hv.2 x).1 (hv.2 x).2) (hg x)]
  linarith only [h₁,he,hh,hf]

def Allowance [NeZero X] (q : ℕ) (g f : ZMod X → ℝ) (ε : ℝ) :=
  ∀ v : ZMod X → ℝ, Shade q v →
    (𝔼 x, g x * f x^2 * v x) ≤ 50 * (𝔼 x, g x * v x) + 2*ε

lemma allowance_of_mark [NeZero X] (hg : ∀ x, 0 ≤ g x)
    (hz : Budget (wheel q.factorial) g z 5) (hf : ∀ v, Shade q v → mark g f v ≤ ε) :
    Allowance q g (z-f) ε := by
  intro v hv
  have h₁ := hz v hv.1 (fun x => (hv.2 x).1)
  have h₂ := hf v hv
  have he : (𝔼 x, g x * (z-f) x^2 * v x) ≤
      2 * (𝔼 x, g x * z x^2 * v x) + 2 * mark g f v + 40 * (𝔼 x, g x * v x) := by
    simp only [mark,mul_expect,←expect_add_distrib,Pi.sub_apply]
    refine expect_le_expect fun x _ => ?_
    linarith only [mul_nonneg (mul_nonneg (hg x) (hv.2 x).1) (sq_nonneg (z x+f x))]
  linarith only [he,h₁,h₂]


end
end Linnik2.Cubes.Full.Half

end

/- BermTrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma base_mass (x : Sample) : (𝔼 z, primeBase x z) = 1 := by
  rw [show primeBase x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
  exact wheel_mean (Nat.factorial_pos _)

lemma Run.base_budget (o : Run s (k+1) neutral η) (q : ℕ) :
    ∀ᶠ x in o.models, Budget (wheel q.factorial) (primeBase x) x.signal 5 :=
  o.local_budget (dvd_refl _) (show 0 < 5-4.287 by norm_num) |>.mono fun x hx => by
    norm_num at hx
    exact hx

structure ShadeFit (𝒱 : Ultrafilter Sample) (U V : FieldAt) (q : ℕ) (D δ ε : ℝ) : Prop where
  fit : ∀ᶠ x in 𝒱, (∃ z : x.Func, Shade q z ∧ V x = shadeOff (U x) z) ∧
    (∀ y, |V x y| ≤ D) ∧ wsize (primeBase x) (x.signal - V x) ≤ δ
  fee : ∀ r : ℕ, ∀ᶠ x in 𝒱, Allowance r (primeBase x) (x.signal - V x) ε

theorem Run.settle (o : Run s (k+1) neutral η) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hδ : 0 < δ) :
    ∃ Q : Resolution s, ∃ U : FieldAt, ∃ D : ℝ, 0 < D ∧
      (∀ᶠ x in 𝒱, Q.has (k+1) (U x) ∧ (∀ z, |U x z| ≤ D)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ V : FieldAt, ShadeFit 𝒱 U V q D δ ε := by
  obtain ⟨Q,U,D,hD,h⟩ := o.close_train (half_pos hδ)
  have hu := h.filter_mono hv
  refine ⟨Q,U,D,hD,hu.mono fun _ hx => ⟨hx.1,hx.2.1⟩,fun ε he => ?_⟩
  have hi : ∀ᶠ x in 𝒱, wsize (primeBase x) (U x) ≤ D^2 := by
    filter_upwards [hu] with x hx
    rw [←one_mul (D^2),←base_mass x,expect_mul]
    exact expect_le_expect fun y _ => mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((hx.2.1 y).trans (le_abs_self _))) (raw_nn ..)
  obtain ⟨q,χ,hχ,hv'⟩ := choose_shade hi he
  refine ⟨q,fun x => shadeOff (U x) (χ x),⟨?_,?_⟩⟩
  · filter_upwards [hu,hχ,(o.base_budget q).filter_mono hv] with x hx hχ' hb
    exact ⟨⟨_,hχ'.1,rfl⟩,hχ'.1.bound hx.2.1,
      (shade_gap (raw_nn x.level x.modulus) hb hχ'.1 hχ'.2 hx.2.2).trans_eq (by ring)⟩
  · intro r
    filter_upwards [hv' r,(o.base_budget r).filter_mono hv] with x hx hb
    exact allowance_of_mark (raw_nn x.level x.modulus) hb hx


end
end Linnik2.Cubes.Full.Half

end

/- PoolScalar -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

lemma two_five (hr : 0 < R) (ht : 0 ≤ t) (hy : 0 ≤ y₀)
    (he : R ≤ t ∨ R ≤ y₀) :
    y₀^2*t^2 ≤ (y₀^5+t^5) / R := by
  rw [le_div_iff₀ hr]
  rcases le_total y₀ t with h|h
  · have hh : R ≤ t := he.elim id (·.trans h)
    calc
      _ ≤ t^2*t^2*t := by gcongr
      _ = t^5 := by ring
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hy _)
  · have hh : R ≤ y₀ := he.elim (·.trans h) id
    calc
      _ ≤ y₀^2*y₀^2*y₀ := by gcongr
      _ = y₀^5 := by ring
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg ht _)

lemma scalar_aux (hl : 0 < L) (hr : 0 < R) (ht : 0 ≤ t) (ht' : t ≤ R)
    (hq : 0 ≤ q) (hz : 0 ≤ z₀) (hx : |x| ≤ L*t) (hu : u₀^2 ≤ t*z₀) :
    x^2 ≤ min R (2*q) * z₀ + 2*L*R*|x-u₀| + 2*L^2*R*|t-q| := by
  have hb : |x| ≤ L*R := hx.trans (by gcongr)
  rcases le_total t (2*q) with h|h
  · have h₁ := hu.trans (mul_le_mul_of_nonneg_right (le_min ht' h) hz)
    have h₂ : x*(x-u₀) ≤ L*R*|x-u₀| := (le_abs_self _).trans (by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    linarith only [h₁,h₂,sq_nonneg (x-u₀),
      mul_nonneg (show 0 ≤ 2*L^2*R by positivity) (abs_nonneg (t-q))]
  · have h₁ : t ≤ 2*|t-q| := by linarith only [h,le_abs_self (t-q)]
    have h₂ : x^2 ≤ L^2 * t^2 := by
      rw [←mul_pow]
      exact sq_le_sq.mpr (hx.trans (le_abs_self _))
    have h₃ : t^2 ≤ R*(2*|t-q|) := by rw [sq];gcongr
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg L),
      mul_nonneg (le_min hr.le (mul_nonneg zero_le_two hq)) hz,
      mul_nonneg (show 0 ≤ 2*L*R by positivity) (abs_nonneg (x-u₀))]


end
end Linnik2.Sail

end

/- PoolPrice -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

def rate (R y q : ℝ) := min R y ^ 2 * min R (2*q)

lemma rate_nn (hr : 0 ≤ R) (hq : 0 ≤ q) (y₀ : ℝ) : 0 ≤ rate R y₀ q :=
  mul_nonneg (sq_nonneg _) (le_min hr (mul_nonneg zero_le_two hq))

lemma rate_le (hr : 0 ≤ R) (hy : 0 ≤ y₀) (q : ℝ) : rate R y₀ q ≤ R^3 := by
  rw [rate,pow_succ R 2]
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min hr hy) (min_le_left ..) _) hr)

lemma rate_scalar (hl : 0 < L) (hr : 0 < R) (ht : 0 ≤ t) (hy : 0 ≤ y₀)
    (hq : 0 ≤ q) (hz : 0 ≤ z₀) (hx : |x| ≤ L*t) (hu : u₀^2 ≤ t*z₀) :
    y₀^2*x^2 ≤ rate R y₀ q*z₀ + 2*L*R^3*|x-u₀| + 2*L^2*R^3*|t-q| +
      L^2/R*(y₀^5+t^5) := by
  have hA : 0 ≤ rate R y₀ q * z₀ := mul_nonneg (rate_nn hr.le hq y₀) hz
  by_cases h : t ≤ R ∧ y₀ ≤ R
  · rw [rate,min_eq_right h.2]
    have hb := scalar_aux hl hr ht h.1 hq hz hx hu
    have he : y₀^2*(2*L*R*|x-u₀| + 2*L^2*R*|t-q|) ≤
        R^2*(2*L*R*|x-u₀| + 2*L^2*R*|t-q|) := by gcongr;exact h.2
    linarith only [he,mul_le_mul_of_nonneg_left hb (sq_nonneg y₀),
      show 0 ≤ L^2/R*(y₀^5+t^5) by positivity]
  · have hh : R ≤ t ∨ R ≤ y₀ := by grind
    have he : y₀^2*x^2 ≤ L^2/R*(y₀^5+t^5) := by
      calc
        _ ≤ y₀^2*(L*t)^2 := mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_nonneg _)
        _ = L^2*(y₀^2*t^2) := by ring
        _ ≤ L^2*((y₀^5+t^5)/R) := mul_le_mul_of_nonneg_left (two_five hr ht hy hh) (sq_nonneg _)
        _ = _ := by ring
    exact he.trans (le_add_of_nonneg_left (by positivity))


end
end Linnik2.Sail

end

/- PoolShift -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

def dues (a : ι → G) (b y v : G → ℝ) (R : ℝ) :=
  shift a (fun x => b x * rate R (y x) (v x))

def levy (a : ι → G) (b y v : G → ℝ) (R : ℝ) :=
  (shift a b)^5 + shift a (fun x => b x * (min R (2*v x) ^ 4 + min R (y x) ^ 4))

lemma levy_nn (hb : ∀ x, 0 ≤ b x) (a : ι → G) (y v : G → ℝ) (R : ℝ) (x : G) :
    0 ≤ levy a b y v R x := by
  exact add_nonneg (pow_nonneg (shift_positive _ hb x) _)
    (shift_positive _ (fun z => mul_nonneg (hb z)
      (add_nonneg (by positivity) (by positivity))) x)

lemma dues_le (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x) (hv : ∀ x, 0 ≤ v x)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (a : ι → G) (x : G) :
    M * dues a b y v R x ≤ M^5 + levy a b y v R x := by
  have hc : M * dues a b y v R x ≤ M^4 * shift a b x +
      shift a (fun z => b z * (min R (2*v z) ^ 4 + min R (y z) ^ 4)) x := by
    rw [dues,shift_at,shift_at,shift_at,mul_expect,mul_expect,←expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left
      (four_part hm (le_min hr (mul_nonneg zero_le_two (hv (x+a i))))
        (le_min hr (hy (x+a i)))) (hb (x+a i))]
  rw [levy,Pi.add_apply,Pi.pow_apply,←add_assoc]
  exact hc.trans (add_le_add_left (five_part hm (shift_positive a hb x)) _)

lemma levy_upper (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x) (hv : ∀ x, 0 ≤ v x)
    (hr : 0 ≤ R) (a : ι → G) (x : G) :
    levy a b y v R x ≤ shift a b x ^ 5 + 2*R^4 * shift a b x := by
  rw [levy,Pi.add_apply,Pi.pow_apply]
  refine add_le_add_right ?_ _
  rw [shift_at,shift_at,mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [mul_comm (2*R^4),two_mul (R^4)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (le_min hr (mul_nonneg zero_le_two (hv _))) (min_le_left ..) _)
    (pow_le_pow_left₀ (le_min hr (hy _)) (min_le_left ..) _)) (hb _)


end
end Linnik2.Sail

end

/- PoolMean -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

variable [Fintype G]

lemma levy_mean (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (hv : ∀ x, 0 ≤ v x) (hr : 0 ≤ R) (a : ι → G) :
    pair w (levy a b y v R) ≤ pair w ((shift a b)^5) +
      2 * pair b ((shift (-a) w)^5) + 32 * pair b (v^5) + pair b (y^5) := by
  have he (u z : G → ℝ) : pair w (u+z) = pair w u + pair w z := by
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [levy,he,pair_adj a w,add_assoc,add_assoc]
  apply add_le_add_right
  simp only [Model.pair,mul_expect,←expect_add_distrib,Pi.pow_apply]
  refine expect_le_expect fun x _ => ?_
  let t := shift (-a) w x
  have ht : 0 ≤ t := shift_positive (-a) hw _
  have hi : min R (2*v x)^4 + min R (y x)^4 ≤ (2*v x)^4 + y x^4 := add_le_add (pow_le_pow_left₀ (le_min hr (mul_nonneg zero_le_two (hv x))) (min_le_right ..) _)
      (pow_le_pow_left₀ (le_min hr (hy x)) (min_le_right ..) _)
  have hi' : (min R (2*v x)^4 + min R (y x)^4)*t ≤ 2*t^5 + 32*v x^5 + y x^5 := by
    linarith only [mul_le_mul_of_nonneg_right hi ht,five_part (hy x) ht,
      five_part (mul_nonneg zero_le_two (hv x)) ht]
  unfold t at hi'
  linarith only [mul_le_mul_of_nonneg_left hi' (hb x)]

lemma pay_dues (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (hv : ∀ x, 0 ≤ v x) (hm : 0 ≤ M) (hr : 0 ≤ R) (a : ι → G) (f : G → ℝ) :
    M * pair (fun z => b z * rate R (y z) (v z)) (shift (-a) (w*f^2)) ≤
      M^5 * wsize w f + wsize (w * levy a b y v R) f := by
  rw [pair_adj,neg_neg]
  change M * pair (w*f^2) (dues a b y v R) ≤ _
  simp only [Model.pair,wsize,Pi.mul_apply,Pi.pow_apply,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (dues_le hb hy hv hm hr a x)
    (mul_nonneg (hw x) (sq_nonneg (f x)))]


end
end Linnik2.Sail

end

/- PoolCompare -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

variable [Fintype G]

lemma rate_average (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (hv : ∀ x, 0 ≤ v x) (hl : 0 < L) (hr : 0 < R) (hb' : ∀ x, b x ≤ B)
    (a : ι → G) (f : G → ℝ) (hg : ∀ x, |g x| ≤ L * shift (-a) w x) :
    wsize (b*y^2) g ≤ pair (fun z => b z * rate R (y z) (v z)) (shift (-a) (w*f^2)) +
      2*L*R^3*B * Model.mass (g - shift (-a) (w*f)) +
      2*L^2*R^3*B * Model.mass (shift (-a) w - v) +
      L^2/R * (pair b (y^5) + pair b ((shift (-a) w)^5)) := by
  simp only [wsize,Model.pair,Model.mass,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
    ←expect_add_distrib,mul_expect]
  refine expect_le_expect fun x _ => ?_
  have ht := shift_positive (-a) hw x
  have hz : ∀ z, 0 ≤ (w*f^2) z := fun z => mul_nonneg (hw z) (sq_nonneg _)
  have hs := rate_scalar hl hr ht (hy x) (hv x) (shift_positive (-a) hz x)
    (hg x) (shift_cost (-a) hw f x)
  have h₀ : 0 ≤ 2*L*R^3*|g x-shift (-a) (w*f) x| +
      2*L^2*R^3*|shift (-a) w x-v x| := by positivity
  linarith only [mul_le_mul_of_nonneg_left hs (hb x),mul_le_mul_of_nonneg_right (hb' x) h₀]

lemma levy_tail (ht : 0 ≤ t) (hr : 0 < R) (hh : L ≤ t^5 + 2*R^4*t) :
    L ≤ min L (3*R^5) + (3/R)*t^6 := by
  rw [←min_add_add_right]
  refine le_min (le_add_of_nonneg_right (by positivity)) ?_
  rcases le_total t R with h|h
  · have h₁ : t^5 + 2*R^4*t ≤ R^5 + 2*R^4*R := by gcongr
    linarith only [hh,h₁,show 0 ≤ 3/R*t^6 by positivity]
  · have h₁ : t^5 + 2*R^4*t ≤ t^5 + 2*t^4*t := by gcongr
    have h₂ : 3 * t^5 ≤ 3/R*t^6 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg ht 5)]
    linarith only [hh,h₁,h₂,show 0 ≤ R^5 by positivity]


end
end Linnik2.Sail

end

/- PoolAllow -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

variable [NeZero X]

lemma scale_allow (ha : Allowance q w f ε) (hv : Invariant (wheel q.factorial) v)
    (hv₀ : ∀ x, 0 ≤ v x) (hk : 0 < K) (hv' : ∀ x, v x ≤ K) :
    wsize (w*v) f ≤ 50 * pair w v + 2*ε*K := by
  have hs : Shade q (fun x => v x / K) :=
    ⟨fun x y => congrArg (·/K) (hv x y),fun x =>
      ⟨div_nonneg (hv₀ x) hk.le,(div_le_one hk).mpr (hv' x)⟩⟩
  have h := ha _ hs
  simp only [←mul_div_assoc,←expect_div] at h
  simp only [wsize,Model.pair,Pi.mul_apply,mul_right_comm (w _) (v _)]
  linarith only [(div_le_iff₀ hk).mp h,div_mul_cancel₀ (50*(𝔼 x, w x*v x)) hk.ne']

lemma clipped_point {x z₀ f₀ t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hr : 0 < R)
    (hh : x ≤ t^5 + 2*R^4*t) (hf : |f₀| ≤ D) :
    x*(z₀-f₀)^2 ≤ min x (3*R^5)*(z₀-f₀)^2 + 2*x*z₀^2 + 6*D^2/R*t^6 := by
  let e := x - min x (3*R^5)
  have he : 0 ≤ e := sub_nonneg.mpr (min_le_left ..)
  have hl : e ≤ x := sub_le_self _ (le_min hx (by positivity))
  have hu : e ≤ 3/R*t^6 := by unfold e;linarith only [levy_tail ht hr hh]
  have hc : e*f₀^2 ≤ (3/R*t^6)*D^2 :=
    mul_le_mul hu (sq_le_sq.mpr (hf.trans (le_abs_self _))) (sq_nonneg _) (by positivity)
  have hd := mul_le_mul_of_nonneg_right hl (sq_nonneg z₀)
  have hi := mul_nonneg he (sq_nonneg (z₀+f₀))
  unfold e at hi hc hd
  rw [div_eq_mul_inv] at hc ⊢
  linarith only [hc,hd,hi]


end
end Linnik2.Sail

end

/- PoolEnergy -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

variable [NeZero X]

lemma cut_energy (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, 0 ≤ u x)
    (hi : Invariant (wheel q.factorial) g)
    (hr : 0 < R) (hz : Budget (wheel q.factorial) w z 5)
    (ha : Allowance q w (z-f) ε) (hf : ∀ x, |f x| ≤ D)
    (hh : ∀ x, g x ≤ u x^5 + 2*R^4*u x) :
    wsize (w*g) (z-f) ≤ 60*pair w g + 6*ε*R^5 + 6*D^2/R*pair w (u^6) := by
  let v (x : ZMod X) := min (g x) (3*R^5)
  have hi' : Invariant (wheel q.factorial) v := fun x y => by simp only [v,hi x y]
  have hv : ∀ x, 0 ≤ v x := fun x => le_min (hg x) (by positivity)
  have hp := scale_allow ha hi' hv (K:=3*R^5) (by positivity) (fun _ => min_le_right ..)
  have hv' : pair w v ≤ pair w g :=
    expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (min_le_left ..) (hw x)
  have hz' : wsize (w*g) z ≤ 5*pair w g := by
    simpa only [wsize,Model.pair,Pi.mul_apply,mul_right_comm (w _) (g _)] using hz g hi hg
  have he : wsize (w*g) (z-f) ≤ wsize (w*v) (z-f) + 2*wsize (w*g) z +
      6*D^2/R*pair w (u^6) := by
    simp only [wsize,Model.pair,v,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
      mul_expect,←expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (clipped_point (z₀:=z x) (hg x) (hu x) hr (hh x) (hf x)) (hw x)]
  linarith only [hp,hv',hz',he]

omit [NeZero X] in
lemma invariant_shift (hi : Invariant m f) (a : ι → ZMod X) : Invariant m (shift a f) := by
  intro x y
  refine expect_congr rfl fun i _ => ?_
  rw [add_right_comm,hi _ _]

omit [NeZero X] in
lemma invariant_levy (hb : Invariant m b) (hy : Invariant m y) (hv : Invariant m v)
    (a : ι → ZMod X) (R : ℝ) : Invariant m (levy a b y v R) := by
  have hi : Invariant m (fun x => b x * (min R (2*v x) ^ 4 + min R (y x) ^ 4)) :=
    fun x t => by simp only [hb x t,hv x t,hy x t]
  intro x t
  simp only [levy,Pi.add_apply,Pi.pow_apply,invariant_shift hb a x t,invariant_shift hi a x t]


end
end Linnik2.Sail

end

/- PoolData -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

variable [NeZero X]

structure Rated (a : ι → ZMod X) (w b y v : ZMod X → ℝ) (C : ℝ) : Prop where
  left : ∀ x, 0 ≤ w x
  right : ∀ x, 0 ≤ b x
  first : ∀ x, 0 ≤ y x
  comp : ∀ x, 0 ≤ v x
  five : pair w ((shift a b)^5) ≤ C
  six : pair w ((shift a b)^6) ≤ C
  opposed : pair b ((shift (-a) w)^5) ≤ C
  terrain : pair b (y^5) ≤ C
  extra : pair b (v^5) ≤ C

structure AlignedAt (q : ℕ) (b y v : ZMod X → ℝ) : Prop where
  anchor : Invariant (wheel q.factorial) b
  first : Invariant (wheel q.factorial) y
  comp : Invariant (wheel q.factorial) v

lemma Rated.limit (hi : Rated a w b y v C)
    (hp : AlignedAt q b y v) (hr : 0 < R)
    (hz : Budget (wheel q.factorial) w z 5)
    (ha : Allowance q w (z-f) η) (hf : ∀ x, |f x| ≤ D) :
    wsize (w * levy a b y v R) (z-f) ≤ 2160*C + 6*η*R^5 + 6*D^2/R*C := by
  have hh := levy_mean hi.left hi.right hi.first hi.comp hr.le a
  have hu := cut_energy hi.left (levy_nn hi.right a y v R) (shift_positive a hi.right)
    (invariant_levy hp.anchor hp.first hp.comp a R) hr hz ha hf
    (levy_upper hi.right hi.first hi.comp hr.le a)
  have he : 0 ≤ 6*D^2/R := by positivity
  linarith only [hh,hu,hi.five,hi.opposed,hi.terrain,hi.extra,mul_le_mul_of_nonneg_left hi.six he]

lemma Rated.bound (hi : Rated a w b y v C)
    (hp : AlignedAt q b y v) (hr : 0 < R) (hm : 0 < M)
    (hz : Budget (wheel q.factorial) w z 5)
    (ha : Allowance q w (z-f) η) (hf : ∀ x, |f x| ≤ D)
    (hδ : wsize w (z-f) ≤ δ) :
    M*pair (fun t => b t * rate R (y t) (v t)) (shift (-a) (w*(z-f)^2)) ≤
      M^5*δ + 2160*C + 6*η*R^5 + 6*D^2/R*C := by
  linarith only [hi.limit hp hr hz ha hf,
    pay_dues hi.left hi.right hi.first hi.comp hm.le hr.le a (z-f),
    mul_le_mul_of_nonneg_left hδ (pow_nonneg hm.le 5)]


end
end Linnik2.Sail

end

/- PoolTerms -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

structure Terms (C ε M δ D L R η B K : ℝ) : Prop where
  main : 0 < M
  large : 0 < R
  extra : 2160*C + 2 ≤ M*ε/3
  initial : M^5*δ ≤ M*ε/3
  trim : 6*η*R^5 ≤ 1
  high : 6*D^2/R*C + M*(L^2/R*(C+C)) ≤ 1
  flat : 2*L*R^3*B*K+2*L^2*R^3*B*K ≤ ε/3

theorem terms_choice (hC : 0 < C) (he : 0 < ε) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ D L : ℝ, 0 < D → 0 < L →
    ∃ R η : ℝ, 0 < η ∧ ∀ B : ℝ, 0 < B →
    ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D L R η B K := by
  let M := 3*(2160*C+2)/ε
  have hm : 0 < M := by unfold M;positivity
  let δ := ε/(3*M^4)
  have hd : 0 < δ := by unfold δ;positivity
  refine ⟨M,δ,hd,fun D L hD hL => ?_⟩
  let R := 6*D^2*C + M*(L^2*(C+C))
  have hr : 0 < R := by unfold R;positivity
  let η := 1/(6*R^5)
  refine ⟨R,η,by unfold η;positivity,fun B hB => ?_⟩
  let K := ε / (3*(2*L*R^3*B+2*L^2*R^3*B))
  refine ⟨K,by unfold K;positivity,⟨hm,hr,?_,?_,?_,?_,?_⟩⟩
  · unfold M
    field_simp
    rfl
  · unfold δ
    field_simp
    rfl
  · unfold η
    field_simp
    rfl
  · have h : 6*D^2/R*C + M*(L^2/R*(C+C)) = R / R := by
      conv_rhs => lhs; unfold R
      ring
    rw [h,div_self hr.ne']
  · rw [←add_mul]
    unfold K
    field_simp
    rfl


end
end Linnik2.Sail

end

/- PoolPreserve -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

variable [NeZero X]

theorem Rated.preserve (hi : Rated a w b y v C) (hp : AlignedAt q b y v)
    (ht : Terms C ε M δ D L R η B K) (hl : 0 < L)
    (hb : 0 < B) (hb' : ∀ x, b x ≤ B)
    (hz : Budget (wheel q.factorial) w z 5)
    (ha : Allowance q w (z-f) η) (hf : ∀ x, |f x| ≤ D)
    (hδ : wsize w (z-f) ≤ δ)
    (hg : ∀ x, |g x| ≤ L * shift (-a) w x)
    (he : Model.mass (g - shift (-a) (w*(z-f))) ≤ K)
    (hc : Model.mass (shift (-a) w - v) ≤ K) :
    wsize (b*y^2) g ≤ ε := by
  have hr := ht.large
  have hm := ht.main
  have ht₁ := hi.bound hp hr hm hz ha hf hδ
  have ht₂ := rate_average hi.left hi.right hi.first hi.comp hl hr hb' a (z-f) hg
  have hlow : 2*L*R^3*B * Model.mass (g - shift (-a) (w*(z-f))) +
      2*L^2*R^3*B * Model.mass (shift (-a) w - v) ≤ ε/3 :=
    le_trans (by gcongr) ht.flat
  have hhigh := mul_le_mul_of_nonneg_left (add_le_add hi.terrain hi.opposed)
    (show 0 ≤ L^2/R by positivity)
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht₁,ht.extra,ht.initial,ht.trim,ht.high,
    mul_le_mul_of_nonneg_left ht₂ hm.le,mul_le_mul_of_nonneg_left hlow hm.le,
    mul_le_mul_of_nonneg_left hhigh hm.le]


end
end Linnik2.Sail

end

/- PoolWheel -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

theorem rated_wheels (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m q r : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel n.factorial ∣ X → wheel m.factorial ∣ X →
    wheel q.factorial ∣ X → wheel r.factorial ∣ X →
    Rated (ray X d h) (wheelRaw n X) (wheelRaw m X)
      (terrain q X t j) (terrain r X d h) C := by
  obtain ⟨A,hA,h₁⟩ := anchored_moment hd hh (by decide : 5 ≤ 8)
  obtain ⟨B,hB,h₂⟩ := anchored_moment hd hh (by decide : 6 ≤ 8)
  obtain ⟨D,hD,h₃⟩ := anchored_moment ht hj (by decide : 5 ≤ 8)
  refine ⟨A+B+D,by positivity,fun n m q r => ?_⟩
  filter_upwards [h₁ m,h₂ m,h₁ n,h₃ q,h₁ r] with X hm' hm'' hn' hq' hr'
  intro _ hn hm hq hr
  refine ⟨raw_nn _ _,raw_nn _ _,terrain_nn _ _ _ _,terrain_nn _ _ _ _,?_,?_,?_,?_,?_⟩
  · simp only [Model.pair,Pi.pow_apply]
    rw [moment_rev hn hm]
    exact (hm' hm n hn).trans (by linarith)
  · simp only [Model.pair,Pi.pow_apply]
    rw [moment_rev hn hm]
    exact (hm'' hm n hn).trans (by linarith)
  · exact (hn' hn m hm).trans (by linarith)
  · exact (hq' hq m hm).trans (by linarith)
  · exact (hr' hr m hm).trans (by linarith)

lemma aligned_wheels [NeZero X] (hm : m ≤ p) (hq : q ≤ p) (hr : r ≤ p)
    (hp : wheel p.factorial ∣ X) (d h t j : ℕ) :
    AlignedAt p (wheelRaw m X) (terrain q X t j) (terrain r X d h) :=
  ⟨inv_widen (wheel_chain hm) (raw_inv ((wheel_chain hm).trans hp)),
    inv_widen (wheel_chain hq) (terrain_inv ((wheel_chain hq).trans hp) t j),
    inv_widen (wheel_chain hr) (terrain_inv ((wheel_chain hr).trans hp) d h)⟩


end
end Linnik2.Sail

end

/- PortCut -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def leveled (d h : ℕ) (Y : FieldAt) : FieldAt :=
  fun x z => min (Y x z) (4.001*ground d h x z)

def traceAt (d h : ℕ) (V : FieldAt) : FieldAt :=
  fun x => traceRay x.level d h neutral (V x)

lemma trace_at (d h : ℕ) (V : FieldAt) (x : Sample) :
    traceAt d h V x =
      shift (-(ray x.modulus d h)) (primeBase x * (1 + V x)) := by
  rw [traceAt,traceRay,density,color_trivial,one_mul]

lemma Profile.level_bound (hY : Profile o d H Y) (x : Sample) (hv : ∀ z, |V x z| ≤ D)
    (y : x.Space) :
    |(leveled d H Y x - traceAt d H V x) y| ≤
      (D+6)*ground d H x y := by
  have ht : 0 ≤ ground d H x y := terrain_nn ..
  have hu : (1+V x) ∈ Cube x.Space (1+D) :=
    cube.mpr fun z => by
      rw [Pi.add_apply,Pi.one_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      exact add_le_add_right (hv z) _
  have h₀ : 0 ≤ leveled d H Y x y :=
    le_min (hY.pos x y) (mul_nonneg (by norm_num) ht)
  rw [Pi.sub_apply,trace_at]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h₀]
  have he : leveled d H Y x y ≤ 4.001 * ground d H x y := min_le_right ..
  have he' := shift_scaled (-(ray x.modulus d H)) (raw_nn x.level x.modulus) hu y
  change _ ≤ ground d H x y * (1+D) at he'
  linarith only [ht,he,he']

lemma level_error (d h : ℕ) (Y V : FieldAt) (x : Sample) :
    Model.mass (leveled d h Y x - traceAt d h V x -
      shift (-(ray x.modulus d h)) (primeBase x * (x.signal - V x))) ≤
      Model.mass (rawTrace d h neutral x - Y x) + excess (Y x) (ground d h x) := by
  have he : shift (-(ray x.modulus d h)) (primeBase x * (x.signal - V x)) =
      rawTrace d h neutral x - traceAt d h V x := by
    change _ = traceAt d h (fun x => x.signal) x - _
    rw [trace_at,trace_at,←map_sub,←mul_sub,add_sub_add_left_eq_sub]
  rw [he,sub_sub_sub_cancel_right]
  simp only [Model.mass,excess,←expect_add_distrib,Pi.sub_apply,leveled]
  refine expect_le_expect fun y _ => ?_
  rw [abs_sub_comm]
  apply (abs_sub_le _ (Y x y) _).trans
  refine add_le_add_right ?_ _
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
  by_cases h : Y x y ≤ 4.001 * ground d h x y
  · rw [min_eq_left h,sub_self];exact le_max_right ..
  · rw [min_eq_right (le_of_not_ge h)];exact le_max_left ..


end
end Linnik2.Cubes.Full.Half

end

/- PortTerms -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def Rates (o : Run s (k+1) neutral η) (d h t j : ℕ) (C : ℝ) :=
  ∀ m q r : ℕ, ∀ᶠ x in o.models,
    Rated (ray x.modulus d h) (primeBase x) (wheelRaw m x.modulus)
      (terrain q x.modulus t j) (terrain r x.modulus d h) C

lemma Run.find_rates (o : Run s (k+1) neutral η)
    (hd : 0 < d) (hh : 0 < H) (ht : 0 < t) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ Rates o d H t j C := by
  obtain ⟨C,hC,hb⟩ := rated_wheels hd hh ht hj
  refine ⟨C,hC,fun m q r => o.on_ring (P₀:=fun n X [_] =>
    Rated (ray X d H) (wheelRaw n X) (wheelRaw m X)
      (terrain q X t j) (terrain r X d H) C) ?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop q,eventually_ge_atTop r]
    with n hm hq hr
  filter_upwards [hb n m q r] with X hX
  intro _ hn
  exact hX hn ((wheel_chain hm).trans hn) ((wheel_chain hq).trans hn)
    ((wheel_chain hr).trans hn)

def wPair (m q t j : ℕ) : FieldAt :=
  fun x => wheelRaw m x.modulus * (terrain q x.modulus t j)^2

lemma Profile.level_mass (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (V : FieldAt) (he : 0 < ε) :
    ∀ᶠ x in o.models, Model.mass (leveled d H Y x - traceAt d H V x -
      shift (-(ray x.modulus d H)) (primeBase x * (x.signal - V x))) ≤ ε := by
  filter_upwards [hY.error _ (half_pos he),hY.cap hd hh _ (half_pos he)] with x hx hc
  exact (level_error d H Y V x).trans
    ((add_le_add hx ((le_abs_self _).trans hc)).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- PortFit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {σ : ℝ}

lemma ShadeFit.preserve (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hV : ShadeFit 𝒱 U V i D δ σ) (hD : 0 < D) (hc : Rates o d H t j C)
    (hp : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D (D+6) R σ B K)
    (m q : ℕ) :
    ∀ᶠ x in 𝒱, wsize (wPair m q t j x) (leveled d H Y x - traceAt d H V x) ≤ ε := by
  have hb := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨K,hK,hp'⟩ := hp _ hb
  obtain ⟨r,hr⟩ := (o.ground_approx hd hh hK).exists
  let p := m+q+r
  filter_upwards [hV.fit,hV.fee p,(o.base_budget p).filter_mono hv,hr.filter_mono hv,
    (hY.level_mass hd hh V hK).filter_mono hv,(hc m q r).filter_mono hv,
    (o.tends.eventually_ge_atTop p).filter_mono hv] with x hfit ha hz hground hm hx hn
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have h₀ := aligned_wheels (m:=m) (q:=q) (r:=r) (by unfold p;omega)
    (by unfold p;omega) (by unfold p;omega) hw d H t j
  exact hx.preserve h₀ hp' (by positivity) hb
    (fun z => (le_abs_self _).trans (cube.mp (raw_cap m _) z)) hz ha hfit.2.1 hfit.2.2
    (hY.level_bound _ hfit.2.1) hm hground


end
end Linnik2.Cubes.Full.Half

end

/- PortResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def FromTrain (𝒱 : Ultrafilter Sample) (s m : ℕ) (V : FieldAt) :=
  ∃ Q : Resolution s, ∃ i : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ᶠ x in 𝒱, ∃ u z : x.Func, Q.has m u ∧ (∀ y, |u y| ≤ D) ∧
      Shade i z ∧ V x = shadeOff u z

theorem Profile.uniform_train (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < t) (hj : 0 < j) (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∃ V : FieldAt, FromTrain 𝒱 s (k+1) V ∧
      ∀ m q : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m q t j x) (leveled d H Y x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_rates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  obtain ⟨Q,U,D,hD,hu,hU⟩ := o.settle hv hδ
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  obtain ⟨i,V,hV⟩ := hU σ hσ
  refine ⟨V,⟨Q,i,D,hD,?_⟩,hV.preserve hY hd hh hv hD hc hp'⟩
  filter_upwards [hu,hV.fit] with x hx hx'
  obtain ⟨z,hz,hz'⟩ := hx'.1
  exact ⟨U x,z,hx.1,hx.2,hz,hz'⟩


end
end Linnik2.Cubes.Full.Half

end

/- PierBlock -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def hits (S : Finset ℕ) (s : I → ℤ) :=
  S.filter fun p => ¬Injective (fun i => (s i:ZMod p))

def slip (k p : ℕ) : ℝ := ((k:ℝ)*(p:ℝ)⁻¹)^2

lemma block_nn (hp : p.Prime) (s : I → ℤ) : 0 ≤ Ram.avg p (block s p) :=
  Ram.avg_nonneg p fun _ => prod_nonneg fun _ _ => local_nn hp _

lemma fact_down (hp : p.Prime) (k : ℕ) :
    1 + (k:ℝ)*(p:ℝ)⁻¹ ≤ factor p ^ k := by
  have he := factor_bounds hp.two_le
  have h : 1 + (p:ℝ)⁻¹ ≤ factor p := by
    have ht := he.2.2
    rw [one_div] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right he.1
      (show 0 ≤ (p:ℝ)⁻¹ by positivity)]
  apply le_trans (one_add_mul_le_pow (by linarith [show 0 ≤ (p:ℝ)⁻¹ by positivity] :
    -2 ≤ (p:ℝ)⁻¹) k)
  exact pow_le_pow_left₀ (by positivity) h _

lemma block_down (hp : p.Prime) (hk : Fintype.card I ≤ k) (s : I → ℤ) :
    1 - slip k p ≤ Ram.avg p (block s p) := by
  let d := Fintype.card I
  have hd : (d:ℝ)*(p:ℝ)⁻¹ ≤ k*(p:ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  by_cases h : 1 ≤ d*(p:ℝ)⁻¹
  · exact le_trans (sub_nonpos.mpr (one_le_pow₀ (h.trans hd))) (block_nn hp _)
  have hd' : distinct s p ≤ d := card_image_le.trans_eq card_univ
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [Strong.block_eq,rate,ZMod.card,slip]
  calc
    _ ≤ 1 - ((d:ℝ)*(p:ℝ)⁻¹)^2 :=
      sub_le_sub_left (pow_le_pow_left₀ (by positivity) hd _) _
    _ = (1 + d*(p:ℝ)⁻¹)*(1 - d*(p:ℝ)⁻¹) := by ring
    _ ≤ _ := by
      refine mul_le_mul (fact_down hp d) (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd') (by positivity)) _)
        (sub_nonneg.mpr (le_of_not_ge h)) (pow_nonneg (zero_le_one.trans (factor_bounds hp.two_le).1) _)


end
end Linnik2.Pier

end

/- PierLayer -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def active (v : I → ℕ) (p : ℕ) := univ.filter fun i => p ∣ v i

def layer (v : I → ℕ) (s : I → ℤ) (p : ℕ) (x : ℤ) :=
  ∏ i, gate (v i) p (x+s i)

lemma layer_cycle (v : I → ℕ) (s : I → ℤ) (p : ℕ) : Ram.Cycle p (layer v s p) := by
  intro x y e
  refine prod_congr rfl fun i _ => gate_cycle (v i) p ?_
  rw [Int.cast_add,Int.cast_add,e]

lemma layer_eq (v : I → ℕ) (s : I → ℤ) (p : ℕ) :
    layer v s p = Strong.block (fun i : active v p => s i.val) p := by
  funext x
  have h := prod_attach (active v p) (fun i => localUnit p (x+s i))
  rw [active,prod_filter] at h
  exact h.symm

lemma active_le (v : I → ℕ) (p : ℕ) : Fintype.card (active v p) ≤ Fintype.card I := by
  rw [Fintype.card_coe]
  exact card_le_univ _

lemma layer_nn (hp : p.Prime) (v : I → ℕ) (s : I → ℤ) :
    0 ≤ Ram.avg p (layer v s p) := by rw [layer_eq];exact block_nn hp _

lemma layer_down (hp : p.Prime) (v : I → ℕ) (s : I → ℤ) :
    1-slip (Fintype.card I) p ≤ Ram.avg p (layer v s p) := by
  rw [layer_eq]
  exact block_down hp (active_le ..) _

lemma layer_up (hp : p.Prime) (v : I → ℕ) (s : I → ℤ) :
    Ram.avg p (layer v s p) ≤
      if ¬Injective (fun i => (s i:ZMod p)) then exp ((2*Fintype.card I:ℕ)*(p:ℝ)⁻¹) else 1 := by
  rw [layer_eq]
  refine (block_upper hp _).trans ?_
  unfold Strong.penalty
  split
  · have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    rw [show ((2*Fintype.card I:ℕ):ℝ)*(p:ℝ)⁻¹ = (Fintype.card I:ℝ) * (2/(p:ℝ)) by
      push_cast; ring,exp_nat_mul]
    exact (pow_le_pow_right₀ (factor_bounds hp.two_le).1
      ((Nat.sub_le ..).trans (active_le ..))).trans
        (pow_le_pow_left₀ (zero_le_one.trans (factor_bounds hp.two_le).1)
          (factor_cap hp.two_le le_rfl hpos) _)
  · rename_i h
    have he := not_not.mp h
    have hi : Injective (fun i : active v p => (s i.val:ZMod p)) :=
      fun _ _ e => Subtype.ext (he e)
    simp only [distinct,card_image_of_injective _ hi,card_univ,tsub_self,pow_zero,le_refl]


end
end Linnik2.Pier

end

/- PierProduct -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def mult (S : Finset ℕ) (v : I → ℕ) (s : I → ℤ) :=
  ∏ p ∈ S, Ram.avg p (layer v s p)

def gain (S : Finset ℕ) (s : I → ℤ) :=
  energy (2*Fintype.card I) (hits S s)

def recoil (S : Finset ℕ) (s : I → ℤ) :=
  (∑ p ∈ S, slip (Fintype.card I) p) + gain S s

lemma slip_nn (k p : ℕ) : 0 ≤ slip k p := sq_nonneg _

lemma mult_nn (hS : Ram.Good S) (v : I → ℕ) (s : I → ℤ) : 0 ≤ mult S v s :=
  prod_nonneg fun p hp => layer_nn (hS p hp) v s

lemma mult_down (hS : Ram.Good S) (v : I → ℕ) (s : I → ℤ) :
    1 - ∑ p ∈ S, slip (Fintype.card I) p ≤ mult S v s := by
  induction S using Finset.induction_on with
  | empty => simp [mult]
  | @insert p T hp ih =>
    have ht := hS.sub (subset_insert p T)
    have h := hS p (mem_insert_self ..)
    rw [sum_insert hp,mult,prod_insert hp]
    change _ ≤ _ * mult T v s
    by_cases hu : 1 ≤ slip (Fintype.card I) p
    · exact le_trans (sub_nonpos.mpr (hu.trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => slip_nn ..)))) (mul_nonneg (layer_nn h ..) (mult_nn ht ..))
    have hj := mul_le_mul_of_nonneg_right (layer_down h v s) (mult_nn ht v s)
    have hk := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr (le_of_not_ge hu))
    linarith only [hj,hk,mul_nonneg (slip_nn (Fintype.card I) p)
      (sum_nonneg (s:=T) fun a _ => slip_nn (Fintype.card I) a)]

lemma mult_up (hS : Ram.Good S) (v : I → ℕ) (s : I → ℤ) :
    mult S v s ≤ gain S s + 1 := by
  rw [gain,energy,sub_add_cancel,mul_sum,exp_sum,hits,prod_filter]
  exact prod_le_prod₀ (fun p hp => layer_nn (hS p hp) ..) (fun p hp => layer_up (hS p hp) ..)

lemma mult_diff (hS : Ram.Good S) (v : I → ℕ) (s : I → ℤ) :
    |mult S v s - 1| ≤ recoil S s := by
  have hg : 0 ≤ gain S s := energy_nn ..
  have hr := sum_nonneg (s:=S) fun a _ => slip_nn (Fintype.card I) a
  unfold recoil
  rw [abs_le]
  constructor <;> linarith only [mult_up hS v s,mult_down hS v s,hg,hr]


end
end Linnik2.Pier

end

/- PierExtra -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma outer (W N : ℕ) :
    Ram.extra W N = N.primeFactors.filter fun p => ¬p ∣ W := by
  ext p
  rw [Ram.extra,mem_filter,mem_filter]
  exact and_congr_right fun hp => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd

lemma outer_good (W N : ℕ) : Ram.Good (Ram.extra W N) :=
  fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma layer_full [NeZero N] (v : I → ℕ) (s : I → ℤ)
    (hv : ∀ i, 0 < v i) (hn : ∀ i, v i ∣ N) (x : ℤ) :
    ∏ p ∈ N.primeFactors, layer v s p x = ∏ i, stamp (v i) (x+s i) := by
  unfold layer
  rw [Finset.prod_comm]
  exact prod_congr rfl fun i _ => gate_prod (hn i) (hv i) _

lemma layer_inner [NeZero N] (v : I → ℕ) (s : I → ℤ) (hW : 0 < W)
    (hw : W ∣ N) (hv : ∀ i, W ∣ v i) (x : ℤ) :
    ∏ p ∈ N.primeFactors.filter (· ∣ W), layer v s p x = ∏ i, stamp W (x+s i) := by
  rw [←layer_full (N:=N) (fun _ : I => W) s (fun _ => hW) (fun _ => hw),
    prod_filter]
  apply prod_congr rfl
  intro p _
  unfold layer
  split
  · rename_i h
    exact prod_congr rfl fun i _ => by simp only [gate,ite_eq_left h,ite_eq_left (h.trans (hv i))]
  · rename_i h
    simp only [gate,ite_eq_right h,prod_const_one]

lemma unpack [NeZero N] (v : I → ℕ) (s : I → ℤ) (hW : 0 < W)
    (hw : W ∣ N) (hv : ∀ i, W ∣ v i) (hn : ∀ i, v i ∣ N) (x : ℤ) :
    ∏ i, stamp (v i) (x+s i) =
      (∏ i, stamp W (x+s i)) * ∏ p ∈ Ram.extra W N, layer v s p x := by
  rw [outer,←layer_inner v s hW hw hv,prod_filter_mul_prod_filter_not]
  exact (layer_full v s (fun i => Nat.pos_of_dvd_of_pos (hn i) (NeZero.pos _)) hn _).symm


end
end Linnik2.Pier

end

/- PierPeriod -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def frame (F : ℤ → ℝ) (v : I → ℕ) (s : I → ℤ) (x : ℤ) :=
  F x * ∏ i, stamp (v i) (x+s i)

lemma frame_cycle (hF : Ram.Cycle W F) (s : I → ℤ) :
    Ram.Cycle W (frame F (fun _ : I => W) s) := by
  refine hF.mul ?_
  intro x y h
  refine prod_congr rfl fun i _ => stamp_cycle W ?_
  rw [Int.cast_add,Int.cast_add,h]

theorem frame_split [NeZero X] [NeZero W] (hF : Ram.Cycle W F)
    (hw : W ∣ N) (hx : N ∣ X) (hv : ∀ i, W ∣ v i) (hn : ∀ i, v i ∣ N) (s : I → ℤ) :
    Ram.avg X (frame F v s) = Ram.avg W (frame F (fun _ => W) s) * mult (Ram.extra W N) v s := by
  have hN := Nat.pos_of_dvd_of_pos hx (NeZero.pos X)
  let : NeZero N := ⟨hN.ne'⟩
  let S := Ram.extra W N
  obtain ⟨⟨hS,hc⟩,hm⟩ := (Ram.free_extra (d:=W) hN).mp (mem_powerset.mpr (Subset.refl S))
  let : NeZero (Ram.mass S) := ⟨hS.pos.ne'⟩
  have hr : W * Ram.mass S ∣ X := (hc.symm.mul_dvd_of_dvd_of_dvd hw hm).trans hx
  have h₀ := frame_cycle hF s
  have h₁ : ∀ p ∈ S, Ram.Cycle p (layer v s p) := fun p _ => layer_cycle ..
  have h₂ := Ram.prod_cycle h₁
  have h₃ := (h₀.extend (dvd_mul_right _ (Ram.mass S))).mul (h₂.extend (dvd_mul_left _ W))
  have he : frame F v s = fun x => frame F (fun _ => W) s x * ∏ p ∈ S, layer v s p x := by
    funext x
    rw [frame,unpack v s (NeZero.pos W) hw hv hn,frame,mul_assoc]
  rw [he,Ram.avg_dvd (Nat.mul_pos (NeZero.pos W) hS.pos) h₃ hr,
    Ram.average_crt h₀ h₂ hc.symm,Ram.product_mean _ hS h₁]
  rfl


end
end Linnik2.Pier

end

/- PierError -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma reference (W : ℕ) [NeZero W] (hF : ∀ x, |F x| ≤ 1) (s : I → ℤ) :
    |Ram.avg W (frame F (fun _ => W) s)| ≤ gain W.primeFactors s + 1 := by
  refine (Ram.abs_mean ..).trans ?_
  have he : Ram.avg W (fun x => ∏ i, stamp W (x+s i)) =
      mult W.primeFactors (fun _ => W) s := by
    have h := mean_factor (X:=W) (layer (fun _ => W) s) (layer_cycle _ _)
    simp_rw [layer_full (N:=W) (fun _ => W) s (fun _ => NeZero.pos W) (fun _ => dvd_refl _)] at h
    exact h
  refine le_trans ?_ (he.le.trans (mult_up (fun _ hp => Nat.prime_of_mem_primeFactors hp) _ _))
  refine Ram.avg_mono W fun x => ?_
  rw [frame,abs_mul,abs_of_nonneg (prod_nonneg (s:=univ)
    (fun i _ => stamp_nn W (x+s i)))]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => stamp_nn ..) (hF x)

def fee (W N : ℕ) (s : I → ℤ) :=
  (gain W.primeFactors s+1)*recoil (Ram.extra W N) s

lemma frame_error [NeZero X] [NeZero W] (hF : Ram.Cycle W F) (hf : ∀ x, |F x| ≤ 1)
    (hw : W ∣ N) (hx : N ∣ X) (hv : ∀ i, W ∣ v i) (hn : ∀ i, v i ∣ N) (s : I → ℤ) :
    |Ram.avg X (frame F v s) - Ram.avg W (frame F (fun _ => W) s)| ≤ fee W N s := by
  rw [frame_split hF hw hx hv hn,←mul_sub_one,abs_mul]
  exact mul_le_mul (reference W hf s) (mult_diff (outer_good W N) v s) (abs_nonneg _)
    ((abs_nonneg _).trans (reference W hf s))


end
end Linnik2.Pier

end

/- PierSpoke -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def Thin (S : Finset ℕ) (k : ℕ) (ε : ℝ) (u : I → ℤ) :=
  ∀ w : ℤ, (𝔼 i, energy k (marks S (w-u i))) ≤ ε

def beam (M d a : ℕ) (i : Fin M) : ℤ := ((a*2^(d*i.val+1):ℕ):ℤ)

lemma beam_eq (M d a : ℕ) (i : Fin M) :
    beam M d a i = ((a*2:ℕ):ℤ) * 2^(d*i.val) := by
  simp only [beam,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

lemma spoke_line {a : ℕ} (ha : 0 < a) (hn : a ≤ n) (hs : Outside n.factorial S)
    (hd : d ∣ n.factorial) (M : ℕ) (w : ℤ) :
    Line n.factorial M S (fun i => marks S (w-(a:ℤ)*2^(d*i))) := by
  refine ⟨fun _ _ => filter_subset ..,?_⟩
  intro i _ j _ hij p u v
  obtain ⟨hp,hp'⟩ := mem_filter.mp u
  have he := dvd_sub hp' (mem_filter.mp v).2
  have h : (p:ℤ) ∣ (a:ℤ) * ((2:ℤ)^(d*j) - 2^(d*i)) := by
    convert he using 1
    ring
  have e := power_divide (hs p hp).1 (hs p hp).2.1 (clear_factor ha hn hs hp) hij h
  exact e.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (mul_dvd_mul_right hd _))

theorem spoke_small {a : ℕ} (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ S : Finset ℕ, Outside n.factorial S → S.card ≤ M^3 → Thin S k ε (beam M d a) := by
  filter_upwards [line_small hk he,eventually_ge_atTop (a*2),eventually_ge_atTop d]
    with n hl hn hn'
  filter_upwards [hl,eventually_ge_atTop 1] with M hM hm
  intro S hs hc w
  have aux := hM S hs hc _ (spoke_line (by positivity : 0 < a*2) hn hs
      (Nat.dvd_factorial hd hn') M w)
  rw [←Fin.sum_univ_eq_sum_range] at aux
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm ε]
  simpa only [beam_eq] using aux


end
end Linnik2.Pier

end

/- PierNodes -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

abbrev Node := Bool × Option Bool

def branch (b : J → ℤ) (v : Bool → J) (f : Option Bool) : ℤ :=
  match f with
  | none => 0
  | some j => b (v j)

def points (a : I → ℤ) (b : J → ℤ) (u : Bool → I) (v : Bool → J) (e : Node) : ℤ :=
  -(a (u e.1)) - branch b v e.2

lemma marks_rev (S : Finset ℕ) (x y : ℤ) : marks S (x-y) = marks S (y-x) := by
  ext p
  rw [marks,marks,mem_filter,mem_filter,dvd_sub_comm]

variable [Nonempty I] [Nonempty J] {a : I → ℤ} {c : J → ℤ}

omit [Nonempty I] [Fintype I] in
lemma vertex_right (hb : Thin S k ε c) (a : I → ℤ) (u : Bool → I) (i j : Bool)
    (t : Option Bool) (h : some j ≠ t) :
    (𝔼 v, energy k (marks S (points a c u v (i,some j) - points a c u v (i,t)))) ≤ ε := by
  rw [GridCS.resample j]
  refine expect_le univ_nonempty fun v _ => ?_
  have hh (x : J) : branch c (update v j x) t = branch c v t := by
    cases t with
    | none => rfl
    | some l =>
      have hl : l ≠ j := fun el => h (congrArg some el.symm)
      simp only [branch,update_of_ne hl]
  refine le_trans ?_ (hb (branch c v t))
  refine le_of_eq (expect_congr rfl fun x _ => congrArg (fun y => energy k (marks S y)) ?_)
  simp only [points,hh]
  change -a (u i) - c (update v j x j) - (-a (u i) - branch c v t) = _
  rw [update_self]
  ring

theorem pair_thin (ha : Thin S k ε a) (hb : Thin S k ε c)
    (e f : Node) (h : e ≠ f) :
    (𝔼 u, 𝔼 v, energy k (marks S (points a c u v e - points a c u v f))) ≤ ε := by
  obtain ⟨e,i⟩ := e
  obtain ⟨f,j⟩ := f
  by_cases he : e = f
  · subst f
    refine expect_le univ_nonempty fun u _ => ?_
    cases i with
    | some t => exact vertex_right hb a u e t j (fun h' => h (h' ▸ rfl))
    | none =>
      cases j with
      | none => contradiction
      | some t =>
        simp_rw [marks_rev S (points a c u _ (e,none))]
        exact vertex_right hb a u e t none (by simp)
  rw [expect_comm]
  refine expect_le univ_nonempty fun v _ => ?_
  rw [GridCS.resample e]
  refine expect_le univ_nonempty fun u _ => ?_
  simp only [points,update_self,update_of_ne (Ne.symm he)]
  have eq (x : I) : -a x - branch c v i - (-a (u f) - branch c v j) =
      a (u f) + branch c v j - branch c v i - a x := by ring
  simp only [eq]
  exact ha _


end
end Linnik2.Pier

end

/- PierEdges -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def edge (S : Finset ℕ) (s : I → ℤ) (e : I × I) :=
  S.filter fun p : ℕ => e.1 ≠ e.2 ∧ (p:ℤ) ∣ s e.1 - s e.2

def tolls (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p:ℝ)⁻¹

lemma tolls_nn (S : Finset ℕ) : 0 ≤ tolls S := sum_nonneg fun _ _ => by positivity

lemma tolls_hits (S : Finset ℕ) (s : I → ℤ) :
    tolls (hits S s) ≤ ∑ e, tolls (edge S s e) := by
  simp only [tolls,hits,edge,sum_filter]
  rw [sum_comm (s:=univ)]
  refine sum_le_sum fun p _ => ?_
  split
  · rename_i h
    unfold Injective at h
    push Not at h
    obtain ⟨i,j,he,hne⟩ := h
    have ht : (p:ℤ) ∣ s i - s j := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,he,sub_self]
    refine le_trans ?_ (single_le_sum (f:=fun e : I × I =>
      if e.1 ≠ e.2 ∧ (p:ℤ) ∣ s e.1 - s e.2 then (p:ℝ)⁻¹ else 0)
      (fun _ _ => by split <;> positivity) (mem_univ (i,j)))
    exact (ite_eq_left ⟨hne,ht⟩).symm.le
  · exact sum_nonneg fun _ _ => by split <;> positivity

lemma energy_hits [Nonempty I] (S : Finset ℕ) (s : I → ℤ) (k : ℕ) :
    energy k (hits S s) ≤ ∑ e, energy (k*Fintype.card (I × I)) (edge S s e) := by
  obtain ⟨e,he,h⟩ := exists_max_image univ (fun e => tolls (edge S s e)) univ_nonempty
  have h₁ := (tolls_hits S s).trans (sum_le_sum fun j hj => h j hj)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  refine le_trans ?_ (single_le_sum (f:=fun e =>
    energy (k*Fintype.card (I × I)) (edge S s e)) (fun _ _ => energy_nn ..) he)
  rw [energy,energy,Nat.cast_mul,mul_assoc]
  exact sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k))) le_rfl


end
end Linnik2.Pier

end
