import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U55
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger056 for the common LinnikFiveUnconditional environment.

/- HyssopTest -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}

def applyPoly (p : ScreenOp) (F : ZMod N → ℝ) (x : ZMod N) := p.poly (F x)

omit [NeZero N] in
lemma run {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (hf : J' F r) (p : ScreenOp) :
    J' (applyPoly p F) (p.expense r) := by
  induction p with
  | unchanged => exact j.nn zero_le_one
  | move => exact hf
  | diff p q hp hq => exact j.sub hp hq
  | seq p q hp hq => exact j.mul hp hq

omit [NeZero N] in
lemma Sym.run (hF : Sym F) (p : ScreenOp) : Sym (applyPoly p F) :=
  fun x => congrArg p.poly (hF x)

lemma through (hf : Tariff S T F a) (hF : Sym F) (hg : g ∈ Cube (ZMod N) 1) :
    Bound S T (kernel (act F g)) a := by
  have he : Admits S T (shifted F) a := by
    rw [←mul_one (shifted F),←mul_one a]
    exact hf.2 zero_le_one (init S T)
  have hh (x : ZMod N) : ‖(g x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact cube.mp hg x
  have hu := he.bound hh
  have ht : kernel (act F g) =
      fun x y => shifted F x y * tone (fun x => (g x:ℂ)) (x-y) := by
    funext x y
    rw [kernel,coeff_act hF,shifted,tone,coeff,expect_eq_sum_div_card,card_univ,ZMod.card]
  rw [ht]
  exact hu

end
end Linnik2.Finch.Hyssop

end

/- HyssopScaled -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}

open Marina
variable {b₀ k : ℕ}

lemma act_comm (hF : Sym F) (f : ZMod N → ℝ) (a : I → ZMod N) :
    act F (shift a f) = shift a (act F f) := by
  apply ext_coeff
  intro y
  rw [coeff_act hF,coeff_shift,coeff_shift,coeff_act hF,mul_left_comm]

lemma act_sub (hF : Sym F) (hG : Sym G) (f : ZMod N → ℝ) :
    act (F-G) f = act F f - act G f := by
  have he : Sym (F-G) := fun x => by simp only [Pi.sub_apply,hF x,hG x]
  apply ext_coeff
  intro y
  rw [coeff_act he,coeff_sub,coeff_act hF,coeff_act hG,Pi.sub_apply,Complex.ofReal_sub,sub_mul]

lemma act_bound (hf : f ∈ Cube (ZMod N) 1) (h : Fare F a) : act F f ∈ Cube (ZMod N) a := by
  have hl : Orbit.Binary.Level (coeff f) 1 := by
    intro x
    have hu := Spectral.inverse f (-x)
    simp only [mul_neg,neg_neg] at hu
    rw [hu,Complex.norm_real,Real.norm_eq_abs]
    exact cube.mp hf _
  have hh := Orbit.Binary.Price.act h zero_le_one hl
  refine cube.mpr fun x => (Complex.abs_re_le_norm _).trans ?_
  have ht := hh (-x)
  simpa only [raw,mul_neg,mul_one] using ht

lemma scaled (hf : f ∈ row Unit N D k b₀) (hF : Sym F) (h : Fare F a)
    (hs : a ≤ r) (hr : 0 < r) : Scaled N D k b₀ r (act F f) := by
  obtain ⟨c,ha,hb,g,hg,rfl⟩ := read_unit hf
  have hh : r⁻¹ • act F g ∈ Cube (ZMod N) 1 := by
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact (cube.mp (act_bound hg h) x).trans hs
  refine ⟨_,row_unit ha hb hh,?_⟩
  rw [act_comm hF]
  change _ = r • shift (multiSteps N D c) (r⁻¹ • act F g)
  rw [Linnik2.linear_smul,smul_inv_smul₀ hr.ne']

end
end Linnik2.Finch.Hyssop

end

/- HyssopStage -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}

open ScreenOp

structure Stage (D : ℕ) (r s : ℝ) where
  glass : Violet.Window D r s
  op : ScreenOp
  fits : Fits op 0.468 glass.level 0.1

namespace Stage

variable {p : Stage D r s} {i : ℕ}

lemma make (B₀ : Violet.Window D r s) : ∃ p : Stage D r s, p.glass = B₀ := by
  obtain ⟨p,hp⟩ := seed le_rfl B₀.lt B₀.le
  exact ⟨⟨B₀,p,hp⟩,rfl⟩

def film (p : Stage D r s) (i N : ℕ) [NeZero N] :=
  applyPoly (p.op.polish i) (p.glass.view N)

def expense (p : Stage D r s) (i : ℕ) := (p.op.polish i).expense 1

lemma pos (p : Stage D r s) (i : ℕ) : 0 < p.expense i := expense_pos _ zero_lt_one

lemma fee (p : Stage D r s) (i N : ℕ) [NeZero N] : Fare (p.film i N) (p.expense i) :=
  run (Fare.rule N) (p.glass.fee N) _

lemma symm (p : Stage D r s) (i N : ℕ) [NeZero N] : Sym (p.film i N) :=
  Sym.run (fun x => p.glass.symm x) _

lemma safe (p : Stage D r s) (i : ℕ) (x : ZMod N) : p.film i N x ∈ Set.Icc (0:ℝ) 1 :=
  (p.fits.polished i).safe _ (p.glass.safe x)

lemma low (p : Stage D r s) (i : ℕ) (x : ZMod N) (hx : mean D x ≤ r) :
    p.film i N x ≤ lowFee i :=
  ((p.fits.polished i).low _ (p.glass.safe x) (p.glass.low x hx)).trans (rate_under _)

lemma high (p : Stage D r s) (i : ℕ) (x : ZMod N) (hx : s ≤ mean D x) :
    1 - p.film i N x ≤ lowFee i :=
  ((p.fits.polished i).high _ (p.glass.safe x) (p.glass.high x hx)).trans (rate_under _)

lemma reduced (p : Stage D r s) (i : ℕ) (h : Tariff S T (p.glass.view N) 0.468) :
    Tariff S T (p.film i N) (lowFee i) :=
  (Tariff.rule S T).mono (run (Tariff.rule S T) h (p.op.polish i))
    ((p.fits.polished i).fee.trans (rate_under _))

end Stage

end
end Linnik2.Finch.Hyssop

end

/- HyssopCover -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}

def Contract (p : Stage D r s) (h : ℝ) :=
  ∃ m : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] [NeZero (span D N)], 2/((span D N*D:ℕ):ℝ) ≤ δ →
    ∀ (i : ℕ) (f : ZMod N → ℝ), f ∈ Cube (ZMod N) 1 →
       Bound (dim N D m δ) (hot N D h) (kernel (act (p.film i N) f)) (C*lowFee i)

lemma contract_of_shield (hp : Shield p.glass h) : Contract p h := by
  obtain ⟨m,δ,l,W,hδ,hw,hf⟩ := hp
  refine ⟨m,δ,↑W.card,hδ,Nat.cast_pos.mpr (card_pos.mpr hw.ne),?_⟩
  intro N _ _ he i f hf'
  apply Violet.cover (U₀:=fun a => spot N a l) hw.ne _ _ (lowFee_pos _).le
  · intro y hy
    obtain ⟨a,ha,ht⟩ := hw.hit y hy
    exact ⟨a,ha,ht.le⟩
  intro a ha
  exact through (p.reduced _ (hf N he a ha)) (p.symm i N) hf'

lemma make_contract (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1)
    (hh : h ≤ 1) (hgap : 1.500001 < r+h) :
    ∃ p : Stage D r s, Contract p h := by
  obtain ⟨B,hB⟩ := shield D hr hs hv hh hgap
  obtain ⟨p,hp⟩ := Stage.make B
  exact ⟨p,contract_of_shield (hp.symm ▸ hB)⟩

lemma stage_exists (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    Nonempty (Stage D r s) := by
  obtain ⟨B⟩ := any_window D hr hs hv
  exact (Stage.make B).nonempty

end
end Linnik2.Finch.Hyssop

end

/- HyssopSift -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}

def Sift (N D k b₀ i H : ℕ) [NeZero N] (δ : ℝ) (z : ZMod N → ℝ) (B : ℝ) :=
  ∃ w : ZMod N → ℂ, On (dim N D H δ) w ∧ ell w ≤ B*i ∧
    ∀ f g, Scaled N D k b₀ (2^i) f → Scaled N D k b₀ (2^i) g →
      |pair z (f*g)| ≤ ‖report w (f*g)‖ + 2*(2:ℝ)⁻¹^i

theorem sifted (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ H : ℕ)
    (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Sift (wheel n.factorial*N) D (k+1) b₀ t H δ
        (P₀.wide n N-omegaW n.factorial) B := by
  obtain ⟨B,hB,hh⟩ := acorn_screened (I:=Bool × Unit) P₀ P₀.four hd hk.1 hk.2.2 b₀ H
    (lt_min hδ zero_lt_one) (min_le_right ..)
  refine ⟨Real.sqrt B*3,by positivity,?_⟩
  filter_upwards [(dilation (by decide : 0 < 3)).eventually hh] with t ht
  filter_upwards [ht] with n hn
  filter_upwards [hn] with N hN
  intro _
  obtain ⟨w,hw,hl,he⟩ := hN
  refine ⟨w,fun x hx j hj => (hl x hx j hj).trans (min_le_left ..),?_,
    fun _ _ => seal_pair he⟩
  refine (Real.sqrt_le_sqrt hw).trans_eq ?_
  rw [Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  push_cast
  ring

lemma drape_dim (hw : On (dim N D H δ) φ) (hd : W ∣ wheel D) (hχ : Invariant W χ) :
    On (dim N D H δ) (drape χ φ) := by
  intro y hy
  by_contra he
  apply hy
  rw [drape]
  suffices h : (∑ x, coeff χ (x-y) * conj (φ x)) = 0 by rw [h,map_zero]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : φ x = 0
  · rw [hx,map_zero,mul_zero]
  have hz : (W:ZMod N)*(x-y) ≠ 0 := by
    intro hu
    apply he
    intro a ha
    have hj := Orbit.symb_twist hd (Orbit.mem_ann.mpr hu) a x
    rw [sub_sub_cancel] at hj
    exact hj.le.trans (hw x hx a ha)
  rw [Orbit.vanish χ W hz (fun x => by simpa using hχ x 1),zero_mul]

lemma Sift.mask (hz : Sift N D k b₀ i H δ z C₂) (hd : W ∣ wheel D)
    (hχ : Invariant W χ) (hc : χ ∈ Cube (ZMod N) 1) : Sift N D k b₀ i H δ (χ*z) C₂ := by
  obtain ⟨u,hu,hb,he⟩ := hz
  refine ⟨_,drape_dim hu hd hχ,(drape_ell hc _).trans hb,?_⟩
  intro f g hf hg
  have hh := he _ _ (hf.mask hd hχ hc) hg
  rw [mul_assoc χ f g,drape_report] at hh
  rw [show pair (χ*z) (f*g) = pair z (χ*(f*g)) from
    expect_congr rfl fun x _ => by simp only [Pi.mul_apply];ring]
  exact hh

end
end Linnik2.Finch.Hyssop

end

/- HyssopSlice -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}

lemma slice (hf : size f ≤ 1) (hF : Sym F) (ha : 0 ≤ a)
    (he : ∀ x ∈ T, |F x| ≤ a) :
    ell (side T (coeff (act F f))) ≤ a := by
  apply le_of_sq_le_sq _ ha
  rw [ell_sq]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg a) hf)
  rw [parseval_size,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ T
  · rw [side,ite_eq_left hx,coeff_act hF,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2) (sq_nonneg _)
  rw [side,ite_eq_right hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

lemma small (hf : size f ≤ 1) (hF : Sym F) (ha : 0 ≤ a)
    (he : ∀ x, |F x| ≤ a) : size (act F f) ≤ a^2 := by
  have hu := slice (T:=Set.univ) hf hF ha (fun x _ => he x)
  rw [show side Set.univ (coeff (act F f)) = coeff (act F f) from
    funext fun _ => ite_eq_left (Set.mem_univ _),ell_coeff] at hu
  exact (Real.sqrt_le_iff.mp hu).2

lemma cut_report {E : ZMod N → ℝ} (hp : g ∈ Cube (ZMod N) (p.expense i))
    (he : Sym E) (hf : size f ≤ 1)
    (h₁ : ∀ x, |E x| ≤ 1) (h₂ : ∀ x ∈ Tᶜ, |E x| ≤ lowFee (2*i))
    (hc : Bound S T (kernel g) (C₃*lowFee i)) (hC : 0 ≤ C₃)
    (hw : On S φ) (ha : p.expense i * lowFee (2*i) ≤ lowFee i) :
    ‖report φ (g * act E f)‖ ≤ (C₃+1)*ell φ*lowFee i := by
  let Ψ := fun x => conj (φ x)
  have hΨ : On S Ψ := fun x hx => hw x (fun h => hx (by simp [Ψ,h]))
  have hw' : ell Ψ = ell φ := ell_conj φ
  let G := coeff (act E f)
  have ht : ell (side T G) ≤ 1 := slice hf he zero_le_one (fun x _ => h₁ x)
  have hl : ell (side Tᶜ G) ≤ lowFee (2*i) := slice hf he (lowFee_pos _).le h₂
  have hu := hc Ψ _ hΨ (side_on T G)
  have hv := base_scaled hp (p.pos i) Ψ _ hΨ (side_on Tᶜ G)
  rw [as_hit,hit_split _ _ _ T]
  refine (norm_add_le ..).trans ((add_le_add hu hv).trans ?_)
  rw [hw']
  have hn := ell_nn φ
  have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (p.pos i).le hn)
  have ha₁ := mul_nonneg (mul_nonneg hC (lowFee_pos i).le) hn
  linarith only [mul_le_of_le_one_right ha₁ ht,hh,mul_le_mul_of_nonneg_left ha hn]

end
end Linnik2.Finch.Hyssop

end

/- HyssopInset -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

def inside (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :=
  e.film (2*i) N * q'.film i N

def outside (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :=
  q'.film i N - inside q' e i N

lemma inside_symm (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Sym (inside q' e i N) := by
  intro x
  rw [inside,Pi.mul_apply,Pi.mul_apply,e.symm _ _,q'.symm _ _]

lemma outside_symm (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Sym (outside q' e i N) := by
  intro x
  rw [outside,Pi.sub_apply,Pi.sub_apply,inside_symm _ _ _ _,q'.symm _ _]

lemma inside_fare (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Fare (inside q' e i N) ((q'.op.inset e.op i).expense 1) :=
  (Fare.rule N).mul (e.fee _ _) (q'.fee _ _)

lemma outside_fare (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Fare (outside q' e i N) ((q'.op.rest e.op i).expense 1) :=
  (Fare.rule N).sub (q'.fee _ _) (inside_fare _ _ _ _)

lemma inside_safe (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N) :
    |inside q' e i N x| ≤ 1 := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [inside,Pi.mul_apply,abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_of_le_one_right ha.1 hb.2).trans ha.2

lemma inside_low (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N)
    (hx : x ∈ (hot N D h)ᶜ) : |inside q' e i N x| ≤ lowFee (2*i) := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [inside,Pi.mul_apply,abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_of_le_one_right ha.1 hb.2).trans (e.low _ _ (lt_of_not_ge hx).le)

lemma outside_safe (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N) :
    |outside q' e i N x| ≤ lowFee i := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [outside,Pi.sub_apply,inside,Pi.mul_apply,← one_sub_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1)]
  rcases le_total (mean D x) t with hl|hl
  · exact (mul_le_of_le_one_left hb.1 (sub_le_self _ ha.1)).trans (q'.low _ _ hl)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hb.2).trans
    ((e.high _ _ hl).trans (by
      unfold lowFee
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.pow_le_pow_right (by decide) (by omega))))

end
end Linnik2.Finch.Hyssop

end

/- HyssopPrice -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

def Admit (p : Stage D r s) (q' : Stage D t u) (e : Stage D h t) (i : ℕ) :=
  p.expense i * lowFee (2*i) ≤ lowFee i ∧ p.expense i ≤ 2^height i ∧
  (q'.op.rest e.op i).expense 1 ≤ 2^height i

lemma admit_late (p : Stage D r s) (q' : Stage D t u) (e : Stage D h t) :
    ∀ᶠ i : ℕ in atTop, Admit p q' e i := by
  filter_upwards [outer_exp p.op,both_exp p.op p.op,both_exp q'.op e.op] with i h₁ h₂ h₃
  exact ⟨h₁,(price_max p.op p.op i).1.trans h₂,h₃⟩

variable [NeZero (span D N)]

lemma head (hz : Sift N D k b₀ (height i) H δ z C₂) (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hc : Bound (dim N D H δ) (hot N D h) (kernel (act (p.film i N) f)) (C₃*lowFee i))
    (hC : 0 ≤ C₃) :
    |pair z (act (p.film i N) f * act (inside q' e i N) g)| ≤
      (C₃+1)*(C₂*height i)*lowFee i+2*lowFee i := by
  obtain ⟨w,hw,hb,he⟩ := hz
  have h₁ := scaled hf (p.symm _ _) (p.fee _ _) ha.2.1 (by positivity)
  have h₂ := scaled hg (inside_symm _ _ _ _) (inside_fare q' e i N)
    ((price_max ..).2.trans ha.2.2) (by positivity)
  have ht := cut_report (act_bound (row_cap hf) (p.fee i N)) (inside_symm q' e i N)
    (row_size _ hg) (inside_safe q' e i) (inside_low q' e i) hc hC hw ha.1
  refine (he _ _ h₁ h₂).trans (add_le_add (ht.trans ?_)
    (mul_le_mul_of_nonneg_left (height_gap i) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (lowFee_pos _).le

lemma tail (hz : Tight N D k b₀ (height i) z C₁) (hA : 0 ≤ C₁) (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀) :
    |pair z (act (p.film i N) f * act (outside q' e i N) g)| ≤
      2*C₁*(height i:ℝ)^2*lowFee i := by
  have h₁ := scaled hf (p.symm _ _) (p.fee _ _) ha.2.1 (by positivity)
  have h₂ := scaled hg (outside_symm q' e i N) (outside_fare q' e i N) ha.2.2 (by positivity)
  refine hz.uniform hA (height_pos _) h₁ h₂ ?_
    (small (row_size _ hg) (outside_symm _ _ _ _) (lowFee_pos _).le (outside_safe q' e i))
    (height_gap i)
  refine (small (row_size _ hf) (p.symm _ _) zero_le_one ?_).trans_eq (one_pow _)
  intro x
  have h₃ := p.safe i x
  rw [abs_of_nonneg h₃.1]
  exact h₃.2

end
end Linnik2.Finch.Hyssop

end

/- HyssopCompare -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

theorem compare [NeZero (span D N)]
    (ht : Tight N D k b₀ (height i) z C₁) (hA : 0 ≤ C₁)
    (hz : Sift N D k b₀ (height i) H δ z C₂) (hB : 0 ≤ C₂)
    (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hc : Bound (dim N D H δ) (hot N D h) (kernel (act (p.film i N) f)) (C₃*lowFee i))
    (hC : 0 ≤ C₃) :
    |pair z (act (p.film i N) f * act (q'.film i N) g)| ≤ limitCost C₁ C₂ C₃ i := by
  have he : act (q'.film i N) g = act (inside q' e i N) g + act (outside q' e i N) g := by
    rw [outside,act_sub (q'.symm _ _) (inside_symm _ _ _ _),add_sub_cancel]
  rw [he,mul_add,pair_symm]
  have hsum (u v : ZMod N → ℝ) : pair (u+v) z = pair z u + pair z v := by
    rw [pair_symm]
    simp only [pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [hsum]
  refine (abs_add_le ..).trans ((add_le_add (head hz ha hf hg hc hC)
    (tail ht hA ha hf hg)).trans ?_)
  have hl : (1:ℝ) ≤ height i := Nat.one_le_cast.mpr (height_pos _)
  have hr : (height i:ℝ) ≤ (height i:ℝ)^2 := by nlinarith only [hl]
  have hm := lowFee_pos i
  unfold limitCost
  linarith only [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (C₃+1)*C₂*lowFee i by positivity),mul_le_mul_of_nonneg_right (hl.trans hr) hm.le]

end
end Linnik2.Finch.Hyssop

end

/- HyssopTransfer -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

theorem transfer (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hp : Contract p h) (hh : 0 ≤ h) (ht : h < t) (hu : t ≤ 1)
    (q' : Stage D t u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel D) χ →
    ∀ f ∈ row Unit (wheel n.factorial*N) D (k+1) b₀,
    ∀ g ∈ row Unit (wheel n.factorial*N) D (k+1) b₀,
      |pair (χ*(P₀.wide n N-omegaW n.factorial))
        (act (p.film i _) f * act (q'.film i _) g)| ≤ ε := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨e⟩ := stage_exists D hh ht hu
  obtain ⟨H,δ,C,hδ,hC,hc⟩ := hp
  obtain ⟨A,hA,ha⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨B,hB,hb⟩ := sifted P₀ hd hk b₀ H hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  filter_upwards [admit_late p q' e,(limitCost_zero A B C).eventually (ge_mem_nhds he),
    height_grows.eventually ha,height_grows.eventually hb] with i hi htime hi₁ hi₂
  filter_upwards [hi₁,hi₂] with n hn₁ hn₂
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hdil.eventually ((span_grows hd).eventually_ge_atTop (L+1))]
    with N h₁ h₂ h₃
  intro _ χ hχ hv f hf g hg
  let : NeZero (span D (wheel n.factorial*N)) := ⟨by omega⟩
  have hm : 2/((span D (wheel n.factorial*N)*D:ℕ):ℝ) ≤ δ := by
    have hv' := Nat.le_mul_of_pos_right (span D (wheel n.factorial*N)) hd
    have hp' : 0 < span D (wheel n.factorial*N)*D := by omega
    rw [div_le_iff₀ (by exact_mod_cast hp' : (0:ℝ) < _),mul_comm]
    exact (div_le_iff₀ hδ).mp (hL.le.trans (Nat.cast_le.mpr (by omega)))
  have hcost := hc _ hm i f (row_cap hf)
  exact (compare (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hi hf hg hcost hC.le).trans htime

end
end Linnik2.Finch.Hyssop

end

/- SaffronStep -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

def stress (x : ℝ) := 4*x*(1-x)

lemma stress_ok (hx : x ∈ Set.Icc (0:ℝ) 1) : stress x ∈ Set.Icc (0:ℝ) 1 := by
  unfold stress
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),
    by linarith only [sq_nonneg (1-2*x)]⟩

lemma stress_next (hx : x ∈ Set.Icc (0:ℝ) 1) :
    stress (enhance x) ≤ stress x ^ 2 := by
  have he : stress (enhance x) = stress x ^ 2 * ((3+stress x)/4) := by
    unfold stress enhance
    ring
  rw [he]
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [(stress_ok hx).2])

lemma jump (hx : x ∈ Set.Icc (0:ℝ) 1) : |enhance x-x| ≤ stress x := by
  rw [show enhance x-x = stress x*((2*x-1)/4) by unfold enhance stress; ring,abs_mul,
      abs_of_nonneg (stress_ok hx).1]
  refine mul_le_of_le_one_right (stress_ok hx).1 (abs_le.mpr ?_)
  constructor <;> linarith only [hx.1,hx.2]

def curve (i : ℕ) (x : ℝ) := (ScreenOp.move.polish i).poly x

lemma curve_next (i : ℕ) (x : ℝ) : curve (i+1) x = enhance (curve i x) := by
  simp only [curve,polish,iterate_succ_apply',boost_poly]

lemma curve_ok (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    curve i x ∈ Set.Icc (0:ℝ) 1 := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [curve_next]; exact enhance_ok ih

lemma curve_stress (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    stress (curve i x) ≤ stress x ^ (2^i) := by
  induction i with
  | zero => rw [pow_zero,pow_one]; exact le_refl (stress x)
  | succ i ih =>
    rw [curve_next,pow_succ (2:ℕ),pow_mul]
    exact (stress_next (curve_ok hx _)).trans
      (pow_le_pow_left₀ (stress_ok (curve_ok hx _)).1 ih 2)

end
end Linnik2.Finch.Saffron

end

/- SaffronDamp -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma power_gap (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    n*((1-x)*x^n) ≤ 1 := by
  have hp := sub_nonneg.mpr hx.2
  have he := one_add_mul_le_pow (by linarith only [hp] : -2 ≤ 1-x) n
  have hl := mul_le_mul_of_nonneg_right he (pow_nonneg hx.1 n)
  rw [←mul_pow] at hl
  have ht := pow_le_one₀ (mul_nonneg (by linarith only [hp] : 0 ≤ 1+(1-x)) hx.1)
    (by linarith only [sq_nonneg (1-x)]) (n:=n)
  linarith only [hl,ht,pow_nonneg hx.1 n]

def rate (i : ℕ) := ((2:ℝ)⁻¹^16)^i

lemma rate_pos (i : ℕ) : 0 < rate i := by unfold rate; positivity

lemma damp_gap (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    (1-x)^16*x^(2^(i+4)) ≤ rate i := by
  have hu : (1-x)*x^(2^i) ≤ (2:ℝ)⁻¹^i := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
    have hl := power_gap hx (2^i)
    push_cast at hl
    exact hl
  rw [pow_add (2:ℕ) i 4,pow_mul,show (2:ℕ)^4 = 16 by norm_num,←mul_pow,rate,
    ←pow_mul,mul_comm 16,pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)) hu _

def tint (i : ℕ) (x : ℝ) := (1-stress x)^16*curve (i+4) x

lemma tint_safe (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    tint i x ∈ Set.Icc (0:ℝ) 1 := by
  have hs := stress_ok hx
  have hp := sub_nonneg.mpr hs.2
  have hl := curve_ok hx (i+4)
  exact ⟨mul_nonneg (pow_nonneg hp _) hl.1,
    (mul_le_of_le_one_right (pow_nonneg hp _) hl.2).trans
      (pow_le_one₀ hp (sub_le_self _ hs.1))⟩

lemma tint_step (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |tint (i+1) x - tint i x| ≤ rate i := by
  rw [tint,tint,show i+1+4=i+4+1 by omega,curve_next,←mul_sub,abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (stress_ok hx).2) _)]
  exact (mul_le_mul_of_nonneg_left ((jump (curve_ok hx _)).trans (curve_stress hx (i+4)))
    (pow_nonneg (sub_nonneg.mpr (stress_ok hx).2) _)).trans (damp_gap (stress_ok hx) i)

end
end Linnik2.Finch.Saffron

end

/- SaffronBand -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma curve_low (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : x ≤ 0.1) (i : ℕ) :
    curve i x ≤ errorAt i := by
  induction i with
  | zero => rw [show errorAt 0 = 0.1 by norm_num [errorAt] ]; exact ha
  | succ i ih =>
    rw [curve_next,error_next]
    exact enhance_small (curve_ok hx _).1 ih

lemma curve_high (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 1-x ≤ 0.1) (i : ℕ) :
    1-curve i x ≤ errorAt i := by
  induction i with
  | zero => rw [show errorAt 0 = 0.1 by norm_num [errorAt] ]; exact ha
  | succ i ih =>
    rw [curve_next,enhance_flip,error_next]
    exact enhance_small (sub_nonneg.mpr (curve_ok hx _).2) ih

lemma tint_low (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : x ≤ 0.1) (i : ℕ) :
    tint i x ≤ lowFee i := by
  have hs := stress_ok hx
  exact (mul_le_of_le_one_left (curve_ok hx (i+4)).1
    (pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) (n:=16))).trans
    ((curve_low hx ha _).trans ((rate_under _).trans (lowFee_anti (by omega))))

lemma tint_high (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 1-x ≤ 0.1) (i : ℕ) :
    1-tint i x ≤ 64*(1-x)+lowFee i := by
  have hs := stress_ok hx
  have hq : stress x ≤ 4*(1-x) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hx.2)
      (sub_nonneg.mpr hx.2)
  have ht := one_add_mul_le_pow (by linarith only [hs.2] : -2 ≤ -stress x) 16
  rw [← sub_eq_add_neg] at ht
  push_cast at ht
  have hl := (curve_high hx ha (i+4)).trans ((rate_under _).trans (lowFee_anti (show i ≤ i+4 by omega)))
  have hc := mul_nonneg (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) (n:=16)))
    (sub_nonneg.mpr (curve_ok hx (i+4)).2)
  unfold tint
  linarith only [hq,ht,hl,hc]

end
end Linnik2.Finch.Saffron

end

/- SaffronCurve -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma curve_growth (hb : 1 ≤ b) (hm : 5*b ≤ 2^m) (i : ℕ) :
    1 ≤ (ScreenOp.move.polish i).expense b ∧
    5*(ScreenOp.move.polish i).expense b ≤ 2^(m*3^i) := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨hb,hm⟩
  | succ i ih =>
    have hh := ih.1
    let d := (ScreenOp.move.polish i).expense b
    have hd : 1 ≤ d := hh
    have he := one_le_pow₀ hd (n:=2)
    rw [polish,iterate_succ_apply',boost_exp,pow_succ (3:ℕ),←mul_assoc m,pow_mul (2:ℝ) _ 3]
    change 1 ≤ d^2*(3+2*d) ∧ 5*(d^2*(3+2*d)) ≤ _
    refine ⟨one_le_mul_of_one_le_of_one_le he (by linarith only [hd]),?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith only [hd] : 0 ≤ 5*d) ih.2 3)
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg d),sq_nonneg d]

def coat (i : ℕ) (F : ZMod N → ℝ) := fun x => tint i (F x)

lemma coat_fare (hF : Fare F b) (hb : 1 ≤ b) (hm : 5*b ≤ 2^m) (i : ℕ) :
    Fare (coat i F) (((1+4*b*(1+b))^16)*2^(m*3^(i+4))) := by
  have hh := Fare.rule N
  have ht := hh.mul (hh.mul (hh.nn (by norm_num : (0:ℝ) ≤ 4)) hF)
    (hh.sub (hh.nn zero_le_one) hF)
  have hp := hh.pow (hh.sub (hh.nn zero_le_one) ht) 16
  have hl := curve_growth hb hm (i+4)
  exact hh.mul hp (hh.mono (Hyssop.run hh hF (ScreenOp.move.polish (i+4))) (by
    linarith only [hl.1,hl.2]))

end
end Linnik2.Finch.Saffron

end

/- SaffronShape -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

def charge (i : ℕ) : ℝ := 2^height i

lemma charge_pos (i : ℕ) : 0 < charge i := by unfold charge; positivity

lemma charge_up : Monotone charge := fun _ _ hi =>
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hi)

lemma charge_late (hb : 1 ≤ b) :
    ∀ᶠ i in atTop, ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
      Fare F b → Fare (coat i F) (charge i) := by
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (5*b)).exists
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ((1+4*b*(1+b))^16)).exists
  filter_upwards [ratio (n+m*3^4) (by decide : 0 < 3) (by decide : 3 < 16)] with i hi
  intro N _ F hF
  refine (Fare.rule N).mono (coat_fare hF hb hm i)
    ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [add_comm i 4,pow_add,←mul_assoc m]
  rw [add_mul] at hi
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _).trans hi

structure Shape (D : ℕ) (r : ℝ) (i : ℕ) (F : ZMod N → ℝ) : Prop where
  symm : Hyssop.Sym F
  price : Fare F (charge i)
  safe : ∀ x, |F x| ≤ 1
  low : ∀ x, mean D x ≤ r → |F x| ≤ lowFee i

structure Path (D : ℕ) (r : ℝ) (i : ℕ) (p : ℕ → ZMod N → ℝ) : Prop where
  shape : ∀ j, i ≤ j → Shape D r j (p j)
  step : ∀ j, i ≤ j → ∀ x, |p (j+1) x-p j x| ≤ rate j

variable {p q' : ℕ → ZMod N → ℝ}

lemma Path.tail (hp : Path D r i p) (hj : i ≤ j) : Path D r j p :=
  ⟨fun a ha => hp.shape a (hj.trans ha),fun a ha => hp.step a (hj.trans ha)⟩

lemma Path.mul (hp : Path D r i p) (hF : Hyssop.Sym F) (hf : Fare F 1)
    (hs : ∀ x, |F x| ≤ 1) : Path D r i (fun j => F*p j) := by
  constructor
  · intro j hj
    have h := hp.shape j hj
    refine ⟨fun x => by simp only [Pi.mul_apply,hF x,h.symm x],
      (Fare.rule N).mono ((Fare.rule N).mul hf h.price) (one_mul _).le,?_,?_⟩
    · intro x
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (h.safe x)
    intro x hx
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (h.low x hx)
  intro j hj x
  rw [Pi.mul_apply,Pi.mul_apply,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (hp.step j hj x)

end
end Linnik2.Finch.Saffron

end

/- SaffronNear -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

lemma twice (i : ℕ) : charge i + charge i ≤ charge (i+1) ∧
    charge i * charge i ≤ charge (i+1) := by
  have hh := height_pos i
  have he : height (i+1) = height i *16 := pow_succ _ _
  unfold charge
  rw [←two_mul,←pow_succ',←pow_add]
  constructor <;> exact pow_le_pow_right₀ (by norm_num) (by omega)

structure Mild (i : ℕ) (F : ZMod N → ℝ) : Prop where
  symm : Sym F
  price : Fare F (charge i)
  safe : ∀ x, |F x| ≤ 1

lemma Shape.mild (hf : Shape D r i F) (h : i ≤ j) : Mild j F :=
  ⟨hf.symm,(Fare.rule N).mono hf.price (charge_up h),hf.safe⟩

lemma Mild.up (hf : Mild i F) (h : i ≤ j) : Mild j F :=
  ⟨hf.symm,(Fare.rule N).mono hf.price (charge_up h),hf.safe⟩

lemma Mild.mul (hf : Mild i F) (hg : Mild i G) : Mild (i+1) (F*G) := by
  refine ⟨fun x => by simp only [Pi.mul_apply,hf.symm x,hg.symm x],
      (Fare.rule N).mono ((Fare.rule N).mul hf.price hg.price) (twice _).2,fun x => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.safe x)).trans (hg.safe x)

variable [NeZero (span d₀ N)]

lemma charge_right (h : Tight N d₀ k b₀ (height (i+1)) z a) (ha : 0 ≤ a)
    (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hF : Mild i F) (hG : Mild i G) (hR : Mild i R) (hδ : (2:ℝ)⁻¹^height (i+1) ≤ δ)
    (he : ∀ x, |G x-R x| ≤ δ) :
    |pair z (act F f * act G g) - pair z (act F f * act R g)| ≤
      2*a*(height (i+1):ℝ)^2*δ := by
  have hs : Sym (G-R) := fun x => by simp only [Pi.sub_apply,hG.symm x,hR.symm x]
  rw [pair_symm z,pair_symm z,←pair_sub,pair_symm,←mul_sub,←act_sub hG.symm hR.symm]
  exact h.uniform ha (height_pos _)
    (scaled hf hF.symm hF.price (charge_up (Nat.le_succ i)) (charge_pos _))
    (scaled hg hs ((Fare.rule N).sub hG.price hR.price) (twice i).1 (charge_pos _))
    ((small (row_size _ hf) hF.symm zero_le_one hF.safe).trans_eq (one_pow _))
    (small (row_size _ hg) hs (le_trans (by positivity) hδ) he) hδ

end
end Linnik2.Finch.Saffron

end

/- SaffronWalk -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

def test (z f g F G : ZMod N → ℝ) := pair z (act F f * act G g)

lemma charge_both [NeZero (span d₀ N)] (h : Tight N d₀ k b₀ (height (i+1)) z a)
    (ha : 0 ≤ a) (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hF : Mild i F) (hG : Mild i G) (hP : Mild i P) (hR : Mild i R)
    (hδ : (2:ℝ)⁻¹^height (i+1) ≤ δ)
    (h₁ : ∀ x, |F x-P x| ≤ δ) (h₂ : ∀ x, |G x-R x| ≤ δ) :
    |test z f g F G - test z f g P R| ≤ 4*a*(height (i+1):ℝ)^2*δ := by
  have hm := charge_right h ha hg hf hR hF hP hδ h₁
  rw [mul_comm (act R g),mul_comm (act R g)] at hm
  unfold test
  refine (abs_sub_le _ (pair z (act F f * act R g)) _).trans ?_
  linarith only [charge_right h ha hf hg hF hG hR hδ h₂,hm]

def tailCost (a : ℝ) (i : ℕ) := 8*a*(height (i+2):ℝ)^2*rate i

lemma gap_cost (ha : 0 ≤ a) (i : ℕ) :
    4*a*(height (i+2):ℝ)^2*rate i ≤ tailCost a i - tailCost a (i+1) := by
  have hl : (height (i+1+2):ℝ) = height (i+2)*16 := by
    rw [height,show i+1+2=i+2+1 by omega,pow_succ,Nat.cast_mul,Nat.cast_ofNat,height]
  have ht := mul_nonneg (mul_nonneg ha (sq_nonneg (height (i+2):ℝ))) (rate_pos i).le
  rw [tailCost,tailCost,hl,show rate (i+1)=rate i*((2:ℝ)⁻¹^16) from pow_succ _ _]
  linarith only [ht]

lemma tailCost_tends (a : ℝ) : Tendsto (tailCost a) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (16:ℝ)^2*((2:ℝ)⁻¹^16)) (by norm_num)
  have he (i : ℕ) : tailCost a i =
      8*a*((16:ℝ)^2)^2*((16:ℝ)^2*((2:ℝ)⁻¹^16))^i := by
    simp only [tailCost,height,Nat.cast_pow,Nat.cast_ofNat,rate]
    simp only [pow_add,mul_pow,
      ←pow_mul,show 2*i=i*2 by omega]
    ring
  simp_rw [funext he]
  simpa only [mul_zero] using ht.const_mul (8*a*((16:ℝ)^2)^2)

lemma rate_height (i : ℕ) : (2:ℝ)⁻¹^height (i+2) ≤ rate i := by
  rw [rate,←pow_mul]
  apply pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have hl : i ≤ 16^i := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) _)
  rw [height,pow_add]
  omega

end
end Linnik2.Finch.Saffron

end

/- SaffronTrail -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

lemma trail [NeZero (span d₀ N)] (ha : 0 ≤ a) (hi : i ≤ j)
    (h : ∀ l, i ≤ l → l < j → Tight N d₀ k b₀ (height (l+2)) z a)
    (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hp : Path D r i p) (hq : Path D s i q') :
    |test z f g (p i) (q' i)-test z f g (p j) (q' j)| ≤ tailCost a i-tailCost a j := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hu := (charge_both (h j hij (Nat.lt_succ_self j)) ha hf hg
      ((hp.shape (j+1) (by omega)).mild le_rfl) ((hq.shape (j+1) (by omega)).mild le_rfl)
      ((hp.shape j hij).mild (Nat.le_succ j)) ((hq.shape j hij).mild (Nat.le_succ j))
      (rate_height j) (hp.step j hij) (hq.step j hij)).trans (gap_cost ha j)
    rw [abs_sub_comm] at hu
    refine (abs_sub_le _ (test z f g (p j) (q' j)) _).trans ?_
    exact (add_le_add (ih (fun l hl hj => h l hl (Nat.lt_succ_of_lt hj))) hu).trans_eq
      (by ring)

end
end Linnik2.Finch.Saffron

end

/- SaffronMask -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Hyssop.Stage D r s} {p₁ : Hyssop.Stage D t u}

lemma film_late (p₀ : Hyssop.Stage D r s) :
    ∀ᶠ i : ℕ in atTop, ∀ N [NeZero N], Mild i (p₀.film i N) := by
  filter_upwards [both_exp p₀.op p₀.op] with i hi
  intro N _
  refine ⟨p₀.symm _ _,(Fare.rule N).mono (p₀.fee _ _) ((price_max ..).1.trans hi),fun x => ?_⟩
  rw [abs_of_nonneg (p₀.safe i x).1]
  exact (p₀.safe i x).2

lemma film_hold (p₀ : Hyssop.Stage D r s) (hF : Shape D s i F) (hj : i ≤ j) (x : ZMod N) :
    |F x - (p₀.film j N * F) x| ≤ lowFee i := by
  have hm := p₀.safe j x
  rw [Pi.mul_apply,←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2)]
  rcases le_total (mean D x) s with h|h
  · exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hm.1)).trans (hF.low x h)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hm.2) (hF.safe x)).trans
    ((p₀.high j x h).trans (lowFee_anti hj))

lemma coeff_smul (a : ℝ) (f : ZMod N → ℝ) (x : ZMod N) :
    coeff (a • f) x = (a:ℂ)*coeff f x := by
  simp only [coeff,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,←mul_sum,mul_div_assoc]

lemma place (hP : Sym P) (hF : Sym F) (hf : f ∈ row Unit N D k b₀)
    (he : Fare F (charge i)) :
    ∃ g ∈ row Unit N D k b₀, act (P*F) f = charge i • act P g := by
  have hv : Sym (P*F) := fun x => by simp only [Pi.mul_apply,hP x,hF x]
  obtain ⟨g,hg,hh⟩ := scaled hf hF he le_rfl (charge_pos i)
  refine ⟨g,hg,?_⟩
  have ht : act (P*F) f = act P (act F f) := by
    apply Hyssop.ext_coeff
    intro x
    rw [Hyssop.coeff_act hv,Hyssop.coeff_act hP,Hyssop.coeff_act hF,Pi.mul_apply,
      Complex.ofReal_mul,mul_assoc]
  rw [ht,hh]
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act hP,coeff_smul,coeff_smul,Hyssop.coeff_act hP,mul_left_comm]

end
end Linnik2.Finch.Saffron

end

/- SaffronInsert -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Hyssop.Stage D r s} {p₁ : Hyssop.Stage D t u}

def Check (N D k b₀ : ℕ) [NeZero N] (z P R : ZMod N → ℝ) (a : ℝ) :=
  ∀ f ∈ row Unit N D k b₀, ∀ g ∈ row Unit N D k b₀, |test z f g P R| ≤ a

lemma placed (hP : Sym P) (hR : Sym R) (hh : Check N D k b₀ z P R a)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hF : Mild i F) (hG : Mild i G) :
    |test z f g (P*F) (R*G)| ≤ (charge i)^2 * a := by
  obtain ⟨f',hf',he⟩ := place hP hF.symm hf hF.price
  obtain ⟨g',hg',he'⟩ := place hR hG.symm hg hG.price
  have ht : test z f g (P*F) (R*G) = (charge i)^2 * test z f' g' P R := by
    rw [test,he,he',test,pair,pair,mul_expect]
    exact expect_congr rfl fun _ _ => by
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
  rw [ht,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hh _ hf' _ hg') (sq_nonneg _)

lemma insert [NeZero (span D N)]
    (hz : Tight N D k b₀ (height (5*i+2)) z a) (ha : 0 ≤ a)
    (hu : Check N D k b₀ z (p₀.film (5*i) N) (p₁.film (5*i) N) b)
    (hP : Mild (5*i) (p₀.film (5*i) N)) (hR : Mild (5*i) (p₁.film (5*i) N))
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hF : Shape D s i F) (hG : Shape D u i G) :
    |test z f g F G| ≤
      4*a*(height (5*i+2):ℝ)^2*lowFee i + (charge i)^2 * b := by
  have hj : i ≤ 5*i := by omega
  have he := charge_both hz ha hf hg (hF.mild (by omega)) (hG.mild (by omega))
    (hP.mul (hF.mild hj)) (hR.mul (hG.mild hj))
    ((height_gap _).trans (lowFee_anti (by omega : i ≤ 5*i+2)))
    (film_hold p₀ hF hj) (film_hold p₁ hG hj)
  have hh := placed hP.symm hR.symm hu hf hg (hF.mild le_rfl) (hG.mild le_rfl)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he) |>.trans (add_le_add le_rfl hh)

end
end Linnik2.Finch.Saffron

end

/- SaffronBill -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Hyssop.Stage D r s} {p₁ : Hyssop.Stage D t u}

lemma speed :
    ∀ᶠ i : ℕ in atTop, (charge i)^2 * lowFee (5*i) ≤ lowFee i := by
  filter_upwards [ratio 3 (by decide : 0 < 16) (by decide : 16 < 32)] with i hi
  have hl : height i*2 + 2^i ≤ 2^(5*i) := by
    have ht := Nat.pow_le_pow_left (by decide : 2 ≤ 16) i
    rw [pow_mul (2:ℕ),show (2:ℕ)^5=32 by decide,height]
    omega
  simp only [charge,lowFee,inv_pow,←pow_mul,←div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) hl

def last (a b c : ℝ) (i : ℕ) :=
  (4*a*16^4+((c+1)*b+2+2*a))*((height (5*i):ℝ)^2*lowFee i)

lemma last_tends (a b c : ℝ) : Tendsto (last a b c) atTop (𝓝 0) := by
  have hv := tendsto_pow_const_mul_const_pow_of_lt_one 40
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have he := hv.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have ht : Tendsto (fun i => (height (5*i):ℝ)^2*lowFee i) atTop (𝓝 0) := by
    convert he using 1
    funext i
    simp only [Function.comp_apply,height,lowFee,Nat.cast_pow,Nat.cast_ofNat]
    rw [←pow_mul,←pow_mul,show 5*i*2=10*i by omega,mul_comm i 40,pow_mul,pow_mul]
    norm_num
  unfold last
  simpa only [mul_zero] using ht.const_mul (4*a*16^4+((c+1)*b+2+2*a))

lemma billing (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : (charge i)^2 * lowFee (5*i) ≤ lowFee i) :
    4*a*(height (5*i+2):ℝ)^2*lowFee i + (charge i)^2 * limitCost a b c (5*i) ≤
    last a b c i := by
  have ht : (height (5*i+2):ℝ) = height (5*i)*16^2 := by
    rw [height,height,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    norm_num
  rw [ht,limitCost,last]
  linarith only [mul_le_mul_of_nonneg_left hs
    (show 0 ≤ ((c+1)*b+2+2*a)*(height (5*i):ℝ)^2 by positivity)]

end
end Linnik2.Finch.Saffron

end

/- SaffronEnd -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Hyssop.Stage D r s} {p₁ : Hyssop.Stage D t u}

def Screened (N D k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (s u ε : ℝ) (i : ℕ) :=
  ∀ χ ∈ Cube (ZMod N) 1, Invariant (wheel D) χ →
    ∀ F G, Shape D s i F → Shape D u i G → Check N D k b₀ (χ*z) F G ε

theorem finish (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hp : Hyssop.Contract p₀ h) (hh : 0 ≤ h) (ht : h < t) (hu : t ≤ 1)
    (p₁ : Hyssop.Stage D t u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Screened (wheel n.factorial*N) D (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨e⟩ := Hyssop.stage_exists D hh ht hu
  obtain ⟨H,δ,C,hδ,hC,hc⟩ := hp
  obtain ⟨A,hA,ha⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨B,hB,hb⟩ := Hyssop.sifted P₀ hd hk b₀ H hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  have h₅ := dilation (by decide : 0 < 5)
  have h₆ : Tendsto (fun i : ℕ => 5*i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (5*i) 2) h₅
  filter_upwards [speed,(last_tends A B C).eventually (ge_mem_nhds he),
    h₅.eventually (Hyssop.admit_late p₀ p₁ e),h₅.eventually (film_late p₀),
    h₅.eventually (film_late p₁),h₅.eventually (height_grows.eventually ha),
    h₅.eventually (height_grows.eventually hb),h₆.eventually (height_grows.eventually ha)]
    with i hi htime hm hp' hq' hi₁ hi₂ hi₃
  filter_upwards [hi₁,hi₂,hi₃] with n hn₁ hn₂ hn₃
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hn₃,hdil.eventually ((span_grows hd).eventually_ge_atTop (L+1))]
    with N h₁ h₂ h₃ h₄
  intro _ χ hχ hv F G hF hG f hf g hg
  let : NeZero (span D (wheel n.factorial*N)) := ⟨by omega⟩
  have hsize : 2/((span D (wheel n.factorial*N)*D:ℕ):ℝ) ≤ δ := by
    have hv' := Nat.le_mul_of_pos_right (span D (wheel n.factorial*N)) hd
    have hp'' : 0 < span D (wheel n.factorial*N)*D := by omega
    rw [div_le_iff₀ (by exact_mod_cast hp'' : (0:ℝ) < _),mul_comm]
    exact (div_le_iff₀ hδ).mp (hL.le.trans (Nat.cast_le.mpr (by omega)))
  refine le_trans ?_ ((billing hA.le hB.le hC.le hi).trans htime)
  refine insert (h₃.mask hχ) hA.le ?_ (hp' _) (hq' _) hf hg hF hG
  intro f' hf' g' hg'
  exact Hyssop.compare (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hm hf' hg'
    (hc _ hsize _ _ (row_cap hf')) hC.le

end
end Linnik2.Finch.Saffron

end

/- SaffronDual -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Hyssop.Stage D r s} {p₁ : Hyssop.Stage D t u}

lemma dual (hF : Sym F) (f g : ZMod N → ℝ) : pair f (act F g) = pair (act F f) g := by
  apply Complex.ofReal_injective
  rw [Spectral.parseval,Spectral.parseval]
  exact sum_congr rfl fun x _ => by
    rw [Hyssop.coeff_act hF,Hyssop.coeff_act hF,map_mul,Complex.conj_ofReal]
    ring

lemma mass_product (hf : f ∈ Cube (ZMod N) a) (hg : Model.mass g ≤ b) :
    Model.mass (f*g) ≤ a*b := by
  have ha := (abs_nonneg _).trans (cube.mp hf 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg ha)
  rw [Model.mass,Model.mass,mul_expect]
  exact expect_le_expect fun x _ => by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (cube.mp hf _) (abs_nonneg _)

lemma mass_act (hF : Sym F) (he : Fare F b) (hf : Model.mass f ≤ a) :
    Model.mass (act F f) ≤ b*a := by
  obtain ⟨v,hv,ht⟩ := Reef.exact_sign (act F f)
  rw [ht,←dual hF,pair_symm]
  refine (le_abs_self _).trans ((abs_expect_le _ _).trans ?_)
  exact mass_product (Hyssop.act_bound hv he) hf

def back (z g F G : ZMod N → ℝ) := act F (act G g * z)

lemma test_back (hF : Sym F) (z f g G : ZMod N → ℝ) :
    test z f g F G = pair (back z g F G) f := by
  rw [back,←dual hF,test]
  exact expect_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

lemma mass_back (hF : Mild i F) (hG : Mild i G)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hg : g ∈ Cube (ZMod N) 1) :
    Model.mass (back (χ*z) g F G) ≤ charge i*(charge i*3) := by
  have hl : Model.mass (χ*z) ≤ 3 := (mass_product hχ hz).trans_eq (one_mul _)
  exact mass_act hF.symm hF.price (mass_product (Hyssop.act_bound hg hG.price) hl)

end
end Linnik2.Finch.Saffron

end

/- SaffronRefine -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

def Finer (N d₀ r₀ k b₀ i : ℕ) [NeZero N] (δ : ℝ) :=
  ∀ V : ZMod N → ℝ, Model.mass V ≤ charge i*(charge i*3) →
  ∀ a : ℝ, (∀ f ∈ row Unit N r₀.factorial k (b₀*2^r₀.factorial), |pair V f| ≤ a) →
    ∀ f ∈ row Unit N d₀ k b₀, |pair V f| ≤ a+δ

lemma finer_late (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial) (k b₀ i : ℕ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Finer N d₀ r₀ k b₀ i δ := by
  obtain ⟨m,hm⟩ := hr
  have hd' : 0 < d₀*m := hm ▸ Nat.factorial_pos _
  have hm' := Nat.pos_of_mul_pos_left hd'
  let : NeZero m := ⟨hm'.ne'⟩
  have hp : 0 < charge i*(charge i*3) := by have := charge_pos i; positivity
  filter_upwards [close_probe k hd hm' (div_pos hδ hp)] with N hN
  intro _ V hV a ha f hf
  have ht : Half.Reads r₀ k (b₀*2^r₀.factorial) 1 a V :=
    fun _ h _ hu => ha _ (row_unit (fun j => (h j).1) (fun j => (h j).2) hu)
  obtain ⟨u,hu,hb,g,hg,rfl⟩ := read_unit hf
  have hh := ht.refine_probe hd hm.symm (fun j => ⟨hu j,hb j⟩) hg
  have he := price_sup hV (hN.2.2 u g (cube.mp hg))
  rw [mul_div_cancel₀ _ hp.ne'] at he
  exact he.trans (add_le_add hh le_rfl)

lemma Finer.refine (h : Finer N d₀ r₀ k b₀ i δ)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hF : Mild i F) (hG : Mild i G) (hg : g ∈ Cube (ZMod N) 1)
    (ha : ∀ f ∈ row Unit N r₀.factorial k (b₀*2^r₀.factorial),
      |test (χ*z) f g F G| ≤ a) :
    ∀ f ∈ row Unit N d₀ k b₀, |test (χ*z) f g F G| ≤ a+δ := by
  simp only [test_back hF.symm] at ha ⊢
  exact h _ (mass_back hF hG hz hχ hg) _ ha

end
end Linnik2.Finch.Saffron

end

/- SaffronShift -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

lemma swap (z f g F G : ZMod N → ℝ) : test z f g F G = test z g f G F := by
  rw [test,test,mul_comm]

variable [NeZero (span d₀ N)] [NeZero (span r₀.factorial N)]

lemma Finer.both (h : Finer N d₀ r₀ k b₀ i δ)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hF : Mild i F) (hG : Mild i G)
    (ha : Check N r₀.factorial k (b₀*2^r₀.factorial) (χ*z) F G a) :
    Check N d₀ k b₀ (χ*z) F G (a+δ+δ) := by
  intro f hf g hg
  refine h.refine hz hχ hF hG (row_cap hg) ?_ f hf
  intro f' hf'
  rw [swap]
  refine h.refine hz hχ hG hF (row_cap hf') ?_ g hg
  intro g' hg'
  rw [swap]
  exact ha _ hf' _ hg'

def Settled (N d₀ r₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (s u ε : ℝ) (i : ℕ) :=
  ∀ χ ∈ Cube (ZMod N) 1, Invariant (wheel r₀.factorial) χ →
    ∀ p q', Path r₀.factorial s i p → Path r₀.factorial u i q' →
      Check N d₀ k b₀ (χ*z) (p i) (q' i) ε

lemma settle (h : Finer N d₀ r₀ k b₀ j (ε/8)) (hz : Model.mass z ≤ 3)
    (ha : 0 ≤ a) (hsmall : tailCost a i ≤ ε/2) (hij : i ≤ j)
    (ht : ∀ l ∈ Ico i j, Tight N d₀ k b₀ (height (l+2)) z a)
    (hs : Screened N r₀.factorial k (b₀*2^r₀.factorial) z s u (ε/4) j) :
    Settled N d₀ r₀ k b₀ z s u ε i := by
  intro χ hχ hv p q' hp hq f hf g hg
  have ht' := trail ha hij (fun l hl hj => (ht _ (mem_Ico.mpr ⟨hl,hj⟩)).mask hχ)
    hf hg hp hq
  have hp' := hp.shape j hij
  have hq' := hq.shape j hij
  have ha' := h.both hz hχ (hp'.mild le_rfl) (hq'.mild le_rfl)
    (hs _ hχ hv _ _ hp' hq') f hf g hg
  have hl : 0 ≤ tailCost a j :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (rate_pos _).le
  linarith only [ha',hl,hsmall,(abs_sub_abs_le_abs_sub _ _).trans ht']

end
end Linnik2.Finch.Saffron

end

/- SaffronResult -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

lemma separation (P₀ : Acorn.Net) (D : ℕ) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.500001 < s+u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Screened (wheel n.factorial*N) D (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  let : NeZero D := ⟨hd.ne'⟩
  let δ := (s+u-1.500001)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hgap]
  have hr : 0 ≤ s-δ := by unfold δ; linarith only [hu,hgap]
  have hh : 0 ≤ u-2*δ := by unfold δ; linarith only [hs,hgap]
  obtain ⟨p,hp⟩ := Hyssop.make_contract D hr (sub_lt_self _ hδ) hs
    (show u-2*δ ≤ 1 by linarith only [hu,hδ]) (by unfold δ; linarith only [hgap])
  obtain ⟨q'⟩ := Hyssop.stage_exists D (show 0 ≤ u-δ by linarith only [hδ,hh])
    (sub_lt_self _ hδ) hu
  exact finish P₀ hd hk b₀ hp hh (by linarith only [hδ]) (by linarith only [hu,hδ]) q' he

theorem transfer (P₀ : Acorn.Net) (hd : 0 < d₀) (hk : Depth (k+1)) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.500001 < s+u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ r₀ : ℕ, d₀ ∣ r₀.factorial →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Settled (wheel n.factorial*N) d₀ r₀ (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  obtain ⟨a,ha,h₁⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨l,hl⟩ := eventually_atTop.mp (height_grows.eventually h₁)
  filter_upwards [eventually_ge_atTop l,
    (tailCost_tends a).eventually (ge_mem_nhds (half_pos he))] with i hi ht
  intro r₀ hr
  have hr' := Nat.factorial_pos r₀
  obtain ⟨j,hij,hj⟩ := ((eventually_ge_atTop i).and
    (separation P₀ _ hr' hk (b₀*2^r₀.factorial) hs hu hgap
      (by positivity : 0 < ε/4))).exists
  have h₂ := (eventually_all_finset (Ico i j)).mpr fun m hm =>
    hl (m+2) ((hi.trans (mem_Ico.mp hm).1).trans (Nat.le_add_right _ _))
  filter_upwards [P₀.budget,hj,h₂] with n hn₁ hn₂ hn₃
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,(eventually_all_finset _).mpr hn₃,
    hdil.eventually (finer_late hd hr (k+1) b₀ j (by positivity : 0 < ε/8)),
    hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows hr').eventually_ge_atTop 1)] with N hz hx hy hf h₃ h₄
  intro _
  let : NeZero (span d₀ (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span r₀.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  exact settle hf hz ha.le ht hij (fun _ hm => hy _ hm) hx

end
end Linnik2.Finch.Saffron

end

/- SaffronApprox -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

def root : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => root n t + (1/2)*(t-root n t*root n t)

def rootFee : ℕ → ℝ
  | 0 => 0
  | n+1 => rootFee n + (1/2)*(1+rootFee n*rootFee n)

lemma root_ok (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ root n (x^2) ∧ root n (x^2) ≤ x ∧
      x-root n (x^2) ≤ x*(1-x/2)^n := by
  induction n with
  | zero => simp [root,hx.1]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have h₄ := pow_le_pow_left₀ h₁ h₂ 2
    have h₅ := mul_nonneg (sub_nonneg.mpr h₂)
      (show 0 ≤ 1-(x+root n (x^2))/2 by linarith only [hx.2,h₂])
    have h₆ := mul_le_mul_of_nonneg_right h₃ (by linarith only [hx.2] : 0 ≤ 1-x/2)
    rw [root,pow_succ _ n]
    refine ⟨by linarith only [h₁,h₄],by linarith only [h₅],?_⟩
    linarith only [h₆,mul_nonneg h₁ (sub_nonneg.mpr h₂)]

lemma root_close (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : 2 ≤ n*δ) :
    x - root n (x^2) ≤ δ := by
  have h := power_gap (show 1-x/2 ∈ Set.Icc (0:ℝ) 1 from
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩) n
  have hl : 0 < (n:ℝ) := by
    by_contra! he
    rw [le_antisymm he (Nat.cast_nonneg _)] at hn
    linarith only [hn]
  refine (root_ok hx n).2.2.trans (le_of_mul_le_mul_left ?_ hl)
  linarith only [h,hn]

lemma root_fare (hF : Fare F 1) (n : ℕ) :
    Fare (fun x => root n (F x)) (rootFee n) := by
  have h := Fare.rule N
  induction n with
  | zero => exact h.nn le_rfl
  | succ n ih =>
    exact h.add ih (h.mul (h.nn (by norm_num : (0:ℝ) ≤ 1/2)) (h.sub hF (h.mul ih ih)))

end
end Linnik2.Finch.Saffron

end

/- SaffronCurrent -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

def current (D n : ℕ) (x : ZMod N) :=
  𝔼 i, (0 * root n (‖pulse N D x i‖^2) + 2*‖pulse N D x i‖^2 + 2)/4

omit [NeZero D] in
lemma current_symm (n : ℕ) : Sym (current (N:=N) D n) := by
  intro x
  simp only [current,pulse_neg,Complex.norm_conj]

omit [NeZero D] in
lemma current_fixed {v : ZMod N} (hv : v ∈ Orbit.ann N (wheel D)) (n : ℕ) (x : ZMod N) :
    current D n (x-v) = current D n x := by
  simp only [current,pulse,Complex.norm_conj,Orbit.symb_twist (dvd_refl (wheel D)) hv]

omit [NeZero D] in
lemma pulse_ok (x : ZMod N) (i : Fin D) :
    ‖pulse N D x i‖ ∈ Set.Icc (0:ℝ) 1 := ⟨norm_nonneg _,pulse_bound _ _⟩

lemma current_safe (n : ℕ) (x : ZMod N) :
    current D n x ∈ Set.Icc (0:ℝ) 1 ∧ current D n x ≤ mean D x := by
  have hu : current D n x ≤ mean D x := by
    refine expect_le_expect fun i _ => ?_
    unfold Violet.mass
    exact div_le_div_of_nonneg_right (by
      linarith only [(root_ok (pulse_ok x i) n).2.1]) (by norm_num)
  refine ⟨⟨expect_nonneg ?_,hu.trans (mean_le x)⟩,hu⟩
  intro i _
  have hr := (root_ok (pulse_ok x i) n).1
  positivity

lemma current_close (hn : 2 ≤ n*δ) (x : ZMod N) :
    mean D x - current D n x ≤ δ := by
  rw [mean,current,←expect_sub_distrib]
  refine expect_le univ_nonempty fun i _ => ?_
  unfold Violet.mass
  linarith only [root_close (pulse_ok x i) hn,(root_ok (pulse_ok x i) n).2.1]

def quoteRoot (n : ℕ) := (0*rootFee n+2*1+2)*4⁻¹

lemma current_fare (n : ℕ) : Fare (current (N:=N) D n) (quoteRoot n) := by
  have R := Fare.rule N
  apply R.avg (f:=fun i x => (0*root n (‖pulse N D x i‖^2)+2*‖pulse N D x i‖^2+2)/4)
  intro i
  have h := Orbit.Binary.Price.symbol (ray N D (1*2^i.val))
  have hf : Fare (fun x => ‖pulse N D x i‖^2) 1 := by
    simpa only [Fare,pulse,Complex.norm_conj,←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,one_mul] using h.mul h.conjugate
  simp only [div_eq_mul_inv]
  exact R.mul (R.add (R.add (R.mul (R.nn (by norm_num : (0:ℝ) ≤ 0)) (root_fare hf n))
    (R.mul (R.nn zero_le_two) hf)) (R.nn zero_le_two))
    (R.nn (by norm_num : (0:ℝ) ≤ 4⁻¹))

end
end Linnik2.Finch.Saffron

end

/- SaffronSeed -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

lemma lowFee_tends : Tendsto lowFee atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

structure Lens (r s ε : ℝ) where
  level : ℕ
  op : ScreenOp
  safe : ∀ x ∈ Set.Icc (0:ℝ) 1, op.poly x ∈ Set.Icc (0:ℝ) 1
  low : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≤ r → op.poly x ≤ 0.1
  high : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y : ℝ, s ≤ y → y-x ≤ (s-r)/2 →
    1-op.poly x ≤ 0.1 ∧ 64*(1-op.poly x) ≤ ε/2
  steps : 2 ≤ level*((s-r)/2)

lemma lens_exists (hr : 0.468 ≤ r) (hs : r < s) (hv : s ≤ 1) (he : 0 < ε) :
    Nonempty (Lens r s ε) := by
  obtain ⟨p,hp⟩ := seed hr (show r < (s+r)/2 by linarith only [hs])
    (by linarith only [hs,hv])
  obtain ⟨n,hn⟩ := exists_nat_gt (2/((s-r)/2))
  have ht := (div_le_iff₀ (by linarith only [hs] : 0 < (s-r)/2)).mp hn.le
  obtain ⟨i,hi⟩ := (lowFee_tends.eventually (ge_mem_nhds
    (lt_min (by norm_num : (0:ℝ)<0.1) (by positivity : 0<ε/128)))).exists
  have ha := (rate_under i).trans hi
  refine ⟨⟨n,p.polish i,(hp.polished i).safe,fun x hx hl => ?_,fun x hx y hy h' => ?_,ht⟩⟩
  · exact ((hp.polished i).low _ hx hl).trans (ha.trans (min_le_left ..))
  have hh := ((hp.polished i).high _ hx
    (by linarith only [hy,h'])).trans ha
  exact ⟨hh.trans (min_le_left ..),by linarith only [hh.trans (min_le_right ..)]⟩

variable (B₀ : Lens r s ε)

def Lens.start (D N : ℕ) [NeZero N] :=
  Hyssop.applyPoly B₀.op (current (N:=N) D B₀.level)

def Lens.form (i D N : ℕ) [NeZero N] := coat i (B₀.start D N)

end
end Linnik2.Finch.Saffron

end

/- SaffronLens -/
section
namespace Linnik2.Finch.Saffron
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Hyssop (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

namespace Lens
variable (B₀ : Lens r s ε)

def bill := max 1 (B₀.op.expense (quoteRoot B₀.level))

lemma paid (D : ℕ) [NeZero D] (N : ℕ) [NeZero N] :
    Fare (B₀.start D N) B₀.bill :=
  (Fare.rule N).mono (Hyssop.run (Fare.rule N) (current_fare _) B₀.op) (le_max_right ..)

lemma calm (x : ZMod N) : B₀.start D N x ∈ Set.Icc (0:ℝ) 1 :=
  B₀.safe _ (current_safe _ _).1

omit [NeZero D] in
lemma fixed {v : ZMod N} (hv : v ∈ Orbit.ann N (wheel D)) (i : ℕ) (x : ZMod N) :
    B₀.form i D N (x-v) = B₀.form i D N x := by
  simp only [form,coat,start,Hyssop.applyPoly,current_fixed hv]

omit [NeZero D] in
lemma even (i : ℕ) : Sym (B₀.form i D N) := by
  intro x
  simp only [form,coat,start,Hyssop.applyPoly,current_symm (D:=D) _ x]

lemma bounds (i : ℕ) (x : ZMod N) : B₀.form i D N x ∈ Set.Icc (0:ℝ) 1 :=
  tint_safe (B₀.calm x) _

lemma below (i : ℕ) (x : ZMod N) (hx : mean D x ≤ r) :
    B₀.form i D N x ≤ lowFee i := by
  have h := current_safe (D:=D) B₀.level x
  exact tint_low (B₀.calm x) (B₀.low _ h.1 (h.2.trans hx)) _

lemma above (hi : lowFee i ≤ ε/2) (x : ZMod N) (hx : s ≤ mean D x) :
    1-B₀.form i D N x ≤ ε := by
  have h := B₀.high _ (current_safe (D:=D) B₀.level x).1 _ hx (current_close B₀.steps x)
  exact (tint_high (B₀.calm x) h.1 i).trans ((add_le_add h.2 hi).trans_eq (add_halves _))

omit [NeZero D] in
lemma path :
    ∀ᶠ i : ℕ in atTop, ∀ D [NeZero D] N [NeZero N],
      Path D r i (fun j => B₀.form j D N) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late (show 1 ≤ B₀.bill from le_max_left ..))
  filter_upwards [eventually_ge_atTop m] with i hi
  intro D _ N _
  refine ⟨fun j hj => ⟨B₀.even _,hm j (hi.trans hj) N _ (B₀.paid D N),?_,?_⟩,fun _ _ x =>
    tint_step (B₀.calm x) _⟩
  · intro x
    rw [abs_of_nonneg (B₀.bounds _ _).1]
    exact (B₀.bounds _ _).2
  intro x hx
  rw [abs_of_nonneg (B₀.bounds _ _).1]
  exact B₀.below _ _ hx

end Lens

end
end Linnik2.Finch.Saffron

end

/- PoppyMove -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}

abbrev Base (N d₀ k b₀ : ℕ) := row Unit N d₀ k b₀

lemma coeff_add (f g : ZMod N → ℝ) (x : ZMod N) :
    coeff (f+g) x = coeff f x + coeff g x := by
  simp only [coeff,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,add_div]

def linear (hF : Sym F) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun := act F
  map_add' := by
    intro f g
    apply Hyssop.ext_coeff
    intro x
    rw [Hyssop.coeff_act hF,coeff_add,coeff_add,Hyssop.coeff_act hF,Hyssop.coeff_act hF,mul_add]
  map_smul' := by
    intro c f
    apply Hyssop.ext_coeff
    intro x
    rw [RingHom.id_apply,Hyssop.coeff_act hF,Saffron.coeff_smul,Saffron.coeff_smul,
      Hyssop.coeff_act hF,mul_left_comm]

omit [NeZero N] in
lemma through (hf : Blend U₀ a f) (L : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ))
    (hb : 0 ≤ b) (h : ∀ f ∈ U₀, Blend (Base N d₀ k b₀) b (L f)) :
    Blend (Base N d₀ k b₀) (b*a) (L f) := by
  induction hf with
  | zero => rw [mul_zero,map_zero]; exact .zero
  | one hx => rw [mul_one]; exact h _ hx
  | scalar c _ ih => rw [mul_left_comm b,Linnik2.linear_smul]; exact .scalar _ ih
  | plus _ _ ih jh => rw [mul_add,map_add]; exact ih.plus jh
  | weaken _ ht ih => exact ih.weaken (mul_le_mul_of_nonneg_left ht hb)

omit [NeZero N] in
lemma scaled_blend (hf : Scaled N d₀ k b₀ a f) (ha : 0 ≤ a) :
    Blend (Base N d₀ k b₀) a f := by
  obtain ⟨g,hg,rfl⟩ := hf
  simpa only [abs_of_nonneg ha,mul_one] using
    (Blend.one (U:=Base N d₀ k b₀) hg).scalar a

lemma move (hf : Blend (Base N d₀ k b₀) a f) (hF : Sym F) (h : Fare F b) (hb : 0 < b) :
    Blend (Base N d₀ k b₀) (b*a) (act F f) :=
  through hf (linear hF) hb.le fun _ hx =>
    scaled_blend (scaled hx hF h le_rfl hb) hb.le

lemma cap (hF : Sym F) (h : Fare F b) (hf : f ∈ Cube (ZMod N) a) (ha : 0 < a) :
    act F f ∈ Cube (ZMod N) (b*a) := by
  have hc := Hyssop.act_bound (cube_recip ha hf) h
  change linear hF (a⁻¹ • f) ∈ _ at hc
  rw [Linnik2.linear_smul] at hc
  refine cube.mpr fun x => ?_
  have ht := cube.mp hc x
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at ht
  rw [mul_comm b]
  exact ht

end
end Linnik2.Finch.Poppy

end

/- PoppyAmount -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}

omit [NeZero N] in
lemma listed {u : J → ZMod N → ℝ} {α : J → Fin k → ℕ}
    (ha : ∀ i j, 0 < α i j) (hb : ∀ i j, α i j ≤ b₀)
    (hp : 0 < a) (hu : ∀ i x, |u i x| ≤ a) :
    Blend (Base N d₀ k b₀) (Fintype.card J*a) (rowSum d₀ α u) := by
  have h (i : J) : Blend (Base N d₀ k b₀) a (fullTest N d₀ (α i) (u i)) := by
    refine scaled_blend ⟨_,row_unit (ha i) (hb i) (cube_recip hp (cube.mpr (hu i))),?_⟩ hp.le
    change shift (multiSteps N d₀ (α i)) (u i) =
      a • shift (multiSteps N d₀ (α i)) (a⁻¹ • u i)
    rw [Linnik2.linear_smul,smul_inv_smul₀ hp.ne']
  have hh := Blend.sum h
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  convert hh using 1
  funext x
  rw [rowSum,Finset.sum_apply]

omit [NeZero N] in
lemma shaded (hf : Blend (Base N d₀ k b₀) a f) (hz : Shade i z) (hi : wheel i.factorial ∣ wheel d₀) :
    Blend (Base N d₀ k b₀) a (shadeOff f z) := by
  have hv : Invariant (wheel i.factorial) (1-z) := by
    intro x y
    simp only [Pi.sub_apply,Pi.one_apply,hz.1 x y]
  have hu : 1-z ∈ Cube (ZMod N) 1 := by
    refine cube.mpr fun x => ?_
    simp only [Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (hz.2 x).2)]
    exact sub_le_self _ (hz.2 x).1
  let L : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) := LinearMap.mul ℝ (ZMod N → ℝ) (1-z)
  have h : shadeOff f z = L f := mul_comm f (1-z)
  rw [h,←one_mul a]
  refine through hf L zero_le_one ?_
  intro g hg
  have h' : Scaled N d₀ k b₀ 1 g := ⟨_,hg,(one_smul ℝ g).symm⟩
  exact scaled_blend (h'.mask hi hv hu) zero_le_one

omit [NeZero N] in
lemma signed (hf : Blend (Base N d₀ k b₀) a f) (hb : b₀ ≤ m) (hm : 1 ≤ m) :
    signedBound Unit d₀ k m a f := by
  induction hf with
  | one hx =>
    obtain ⟨u,ha,hb',g,hg,rfl⟩ := read_unit hx
    exact signed_probe ha (fun j => (hb' j).trans hb) zero_lt_one hg
  | zero => exact signed_zero hm
  | scalar c _ ih => exact ih.scale _
  | plus _ _ ih jh => exact ih.plus jh
  | weaken _ h ih => exact ih.weaken h

end
end Linnik2.Finch.Poppy

end

/- PoppyFamily -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

def Near (d₀ k b₀ : ℕ) (a δ : ℝ) (f : ZMod N → ℝ) :=
  ∃ g, Blend (Base N d₀ k b₀) a g ∧ f-g ∈ Cube (ZMod N) δ

def Family (𝒱 : Ultrafilter Sample) (k : ℕ) (V₀ : FieldAt) :=
   ∀ᶠ r : ℕ in atTop, ∃ b₀ : ℕ, 0 < b₀ ∧ ∃ a : ℝ, 1 ≤ a ∧
     ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝒱, Near r.factorial k b₀ a δ (V₀ x)

lemma of_trained (hV : FromTrain 𝒱 g₀ k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    Family 𝒱 k V₀ := by
  obtain ⟨Q,i,D,hD,h⟩ := hV
  filter_upwards [eventually_ge_atTop Q.stage,eventually_ge_atTop i] with r hr hi
  let d := Q.stage.factorial
  have hd : 0 < d := Nat.factorial_pos _
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial hr
  change r.factorial = d*b at hb
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  let a : Table k Q.count → Fin k → ℕ := label
  let c := Q.count*2^(d*b)
  let J := Table k Q.count × WordSpace b k
  have ha (i : J) (j : Fin k) : 0 < refineTag d b a i j ∧ refineTag d b a i j ≤ c := by
    have h₀ := tags_ok hd (label_positive i.1 j) i.2 j
    exact ⟨h₀.1,h₀.2.trans (Nat.mul_le_mul_right _ (i.1 j).isLt)⟩
  have hR := Q.pos
  refine ⟨c+1,by omega,Fintype.card J*Q.radius+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro η he
  filter_upwards [h,(o.space_tends.eventually (split_close a hd hb' hR he)).filter_mono hv]
    with x hx hX
  obtain ⟨_,z,⟨u,hu,rfl⟩,_,hz,hz'⟩ := hx
  let v := rowSum (d*b) (refineTag d b a) (share b k u)
  have hh : Blend (Base _ (d*b) k (c+1)) (Fintype.card J*Q.radius) v :=
    listed (fun i j => (ha i j).1) (fun i j => (ha i j).2.trans (Nat.le_succ _))
      hR (share_bound hu)
  rw [hb]
  have hw := wheel_chain hi
  rw [hb] at hw
  refine ⟨_,(shaded hh hz hw).weaken (le_add_of_nonneg_right zero_le_one),?_⟩
  rw [hz']
  refine Model.cube.mpr fun y => ?_
  rw [Pi.sub_apply,shadeOff,shadeOff,←sub_mul]
  exact hz.bound (f:=rowSum d a u - v) (fun t => hX u hu t) y

lemma Family.stable (h : Family 𝒱 k V₀) : StableBound 𝒱 k V₀ := by
  filter_upwards [h] with r hr
  obtain ⟨b,hb,a,ha,hh⟩ := hr
  refine ⟨a,zero_lt_one.trans_le ha,?_⟩
  filter_upwards [eventually_ge_atTop b] with m hm
  intro δ hδ
  filter_upwards [hh _ hδ] with x hx
  obtain ⟨g,hg,hg'⟩ := hx
  exact ⟨g,signed hg hm (hb.trans_le hm),hg'⟩

end
end Linnik2.Finch.Poppy

end

/- PoppyNear -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

omit [NeZero N] in
lemma Near.plus (hf : Near d₀ k b₀ a δ f) (hg : Near d₀ k b₀ b ε g) :
    Near d₀ k b₀ (a+b) (δ+ε) (f+g) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,ht⟩ := hg
  refine ⟨_,hu.plus hv,?_⟩
  rw [show f+g-(u+v)=f-u+(g-v) by abel]
  exact cube_add he ht

omit [NeZero N] in
lemma Near.negative (hf : Near d₀ k b₀ a δ f) :
    Near d₀ k b₀ a δ (-f) := by
  obtain ⟨u,hu,he⟩ := hf
  have h := hu.scalar (-1)
  rw [neg_one_smul,abs_neg,abs_one,one_mul] at h
  refine ⟨_,h,cube.mpr fun y => ?_⟩
  rw [show -f - -u = -(f-u) by abel,Pi.neg_apply,abs_neg]
  exact cube.mp he y

omit [NeZero N] in
lemma Near.weaken (hf : Near d₀ k b₀ a δ f) (h : a ≤ b) (h' : δ ≤ ε) :
    Near d₀ k b₀ b ε f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,hu.weaken h,cube_bigger he h'⟩

lemma Near.act (hf : Near d₀ k b₀ a δ f) (hF : Sym F) (h : Fare F b)
    (hb : 0 < b) (hδ : 0 < δ) :
    Near d₀ k b₀ (b*a) (b*δ) (Hyssop.act F f) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,move hu hF h hb,?_⟩
  change linear hF f - linear hF u ∈ _
  rw [←map_sub]
  exact cap hF h he hδ

omit [NeZero N] in
lemma Near.shift {I : Type} [Fintype I] [Nonempty I]
    (hf : Near d₀ k b₀ a δ f) (v : I → ZMod N) :
    Near d₀ k b₀ a δ (Model.shift v f) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,?_,show Model.shift v f - Model.shift v u ∈ _ from by rw [←map_sub]; exact cube_shift v he⟩
  rw [←one_mul a]
  refine through hu _ zero_le_one ?_
  intro g hg
  obtain ⟨α,ha,hb,w,hw,rfl⟩ := read_unit hg
  rw [shift_cross]
  exact Blend.one (row_unit ha hb (cube_shift v hw))

lemma Family.act (h : Family 𝒱 k V₀) (hF : ∀ᶠ x in 𝒱, Sym (U₁ x) ∧ Fare (U₁ x) b)
    (hb : 1 ≤ b) : Family 𝒱 k (fun x => Hyssop.act (U₁ x) (V₀ x)) := by
  have hp := zero_lt_one.trans_le hb
  filter_upwards [h] with r hr
  obtain ⟨b₀,hb₀,a,ha,hh⟩ := hr
  refine ⟨b₀,hb₀,b*a,one_le_mul_of_one_le_of_one_le hb ha,fun δ hδ => ?_⟩
  filter_upwards [hh _ (div_pos hδ hp),hF] with x hx hv
  exact (hx.act hv.1 hv.2 hp (div_pos hδ hp)).weaken le_rfl (mul_div_cancel₀ _ hp.ne').le

end
end Linnik2.Finch.Poppy

end

/- PoppyProduct -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

lemma extend (hf : Blend U₀ a f) (hb : 0 ≤ b)
    (he : ∀ u ∈ U₀, |pair z u| ≤ b) : |pair z f| ≤ a*b := by
  simpa only [mul_one] using hf.linear (g:=1) hb (z:=z)
    (fun u hu => by simpa only [mul_one] using he u hu)

lemma expense (hF : Sym F) (hG : Sym G) (hδ : 0 ≤ δ)
    (hh : Check N d₀ k b₀ z F G δ)
    (hf : Blend (Base N d₀ k b₀) a f) (hg : Blend (Base N d₀ k b₀) b g) :
    |test z f g F G| ≤ a*(b*δ) := by
  rw [test_back hF]
  refine extend hf (mul_nonneg hg.nn hδ) ?_
  intro u hu
  rw [←test_back hF,Saffron.swap,test_back hG]
  refine extend hg hδ ?_
  intro v hv
  rw [←test_back hG,Saffron.swap]
  exact hh _ hu _ hv

omit [NeZero N] in
lemma full_cube [NeZero (span d₀ N)] (hf : Blend (Base N d₀ k b₀) a f) :
    f ∈ Cube (ZMod N) a := by
  induction hf with
  | one h => exact row_cap h
  | zero => exact cube_zero le_rfl
  | scalar c _ ih =>
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (cube.mp ih x) (abs_nonneg _)
  | plus _ _ ih jh => exact cube_add ih jh
  | weaken _ h ih => exact cube_bigger ih h

omit [NeZero N] in
lemma Near.cube [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f) :
    f ∈ Cube (ZMod N) (δ+a) := by
  obtain ⟨u,hu,he⟩ := hf
  simpa only [sub_add_cancel] using cube_add he (full_cube hu)

omit [NeZero N] in
lemma product_sup {u v : ZMod N → ℝ} (hf : f-u ∈ Cube (ZMod N) δ)
    (hg : g-v ∈ Cube (ZMod N) δ) (hu : u ∈ Cube (ZMod N) a) (hv : v ∈ Cube (ZMod N) a) :
    f*g-u*v ∈ Cube (ZMod N) (δ*(δ+a)+a*δ) := by
  have h : g ∈ Cube (ZMod N) (δ+a) := by simpa only [sub_add_cancel] using cube_add hg hv
  rw [show f*g-u*v = (f-u)*g+u*(g-v) by ring]
  exact cube_add (cube_mult hf h) (cube_mult hu hg)

end
end Linnik2.Finch.Poppy

end

/- PoppyCost -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

def chargeError (a b δ : ℝ) := 3*((b*δ)*(b*δ+b*a)+b*a*(b*δ))

lemma pick (a b : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ chargeError a b δ ≤ ε := by
  obtain ⟨δ,hδ,_,h⟩ := tiny_continuous (f:=chargeError a b) (by unfold chargeError; fun_prop)
    (by simp [chargeError]) he
  exact ⟨_,hδ,h⟩

lemma Near.price [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f)
    (hg : Near d₀ k b₀ a δ g) (ha : 0 < a) (hδ : 0 < δ)
    (hF : Sym F) (hG : Sym G) (hp : Fare F b) (hq : Fare G b)
    (hz : Model.mass z ≤ 3) (hh : Check N d₀ k b₀ z F G c) (hc : 0 ≤ c) :
    |test z f g F G| ≤ a*(a*c)+chargeError a b δ := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  have hf' : Hyssop.act F f - Hyssop.act F u ∈ Cube (ZMod N) (b*δ) := by
    change linear hF f - linear hF u ∈ _
    rw [←map_sub]
    exact cap hF hp hf hδ
  have hg' : Hyssop.act G g - Hyssop.act G v ∈ Cube (ZMod N) (b*δ) := by
    change linear hG g - linear hG v ∈ _
    rw [←map_sub]
    exact cap hG hq hg hδ
  have h := product_sup hf' hg' (cap hF hp (full_cube hu) ha) (cap hG hq (full_cube hv) ha)
  exact (price_sup hz (Model.cube.mp h)).trans (add_le_add (expense hF hG hc hh hu hv) le_rfl)

def Plain (N d₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (c : ℝ) :=
  ∀ f ∈ Base N d₀ k b₀, ∀ g ∈ Base N d₀ k b₀, |pair z (f*g)| ≤ c

lemma Near.plain [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f)
    (hg : Near d₀ k b₀ a δ g) (hz : Model.mass z ≤ 3)
    (hh : Plain N d₀ k b₀ z c) (hc : 0 ≤ c) :
    |pair z (f*g)| ≤ a*(a*c)+chargeError a 1 δ := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  rw [chargeError,one_mul,one_mul]
  have h := product_sup hf hg (full_cube hu) (full_cube hv)
  exact (price_sup hz (Model.cube.mp h)).trans (add_le_add (hu.bilinear hv hc hh) le_rfl)

end
end Linnik2.Finch.Poppy

end

/- PoppyBack -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

lemma mask_mass (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1) :
    Model.mass (χ*z) ≤ 3 := (mass_product hχ hz).trans_eq (one_mul _)

lemma shift_mass [Nonempty I] (v : I → ZMod N) (z : ZMod N → ℝ) :
    Model.mass (shift v z) ≤ Model.mass z := by
  simp only [Model.mass,shift_at]
  refine (expect_le_expect fun x _ => abs_expect_le _ _).trans_eq ?_
  rw [expect_comm]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I)) (𝔼 x, |z x|)]
  exact expect_congr rfl fun i _ => mean_shift (v i) (fun x => |z x|)

lemma flat (f : ZMod N → ℝ) : act 1 f = f := by
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act (show Sym (1 : ZMod N → ℝ) from fun _ => rfl),Pi.one_apply,
    Complex.ofReal_one,one_mul]

lemma flat_price : Mild 0 (1 : ZMod N → ℝ) := by
  refine ⟨fun _ => rfl,(Fare.rule N).mono ((Fare.rule N).nn zero_le_one) ?_,fun _ => abs_one.le⟩
  exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma plain_lift [NeZero (span d₀ N)] [NeZero (span r₀.factorial N)]
    (h : Finer N d₀ r₀ k b₀ 0 δ) (hz : Model.mass z ≤ 3)
    (hp : Plain N r₀.factorial k (b₀*2^r₀.factorial) z a) :
    Plain N d₀ k b₀ z (a+δ+δ) := by
  have ht : Check N r₀.factorial k (b₀*2^r₀.factorial) (1*z) 1 1 a := by
    simpa only [Check,Saffron.test,one_mul,flat,Plain,Base] using hp
  have h' := h.both (χ:=1) hz (Model.cube.mpr fun _ => abs_one.le) flat_price flat_price ht
  simpa only [Check,Saffron.test,one_mul,flat,Plain,Base] using h'

end
end Linnik2.Finch.Poppy

end

/- PoppyExchange -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

omit [NeZero N] in
lemma ray_move (h₀ : ℕ) (hv : Invariant (wheel D) χ) (f : ZMod N → ℝ) :
    shift (ray N D h₀) (colorInput χ (fun _ : Fin 1 => h₀) f) =
      χ*shift (ray N D h₀) f := by
  funext x
  have h := multicolor (dvd_refl _) hv (fun _ : Fin 1 => h₀) f x
  change strideTest N D 1 h₀ _ x = χ x * strideTest N D 1 h₀ f x at h
  rw [ray_one,ray_one] at h
  exact h

lemma ray_rel (h₀ : ℕ) (hv : Invariant (wheel D) χ) (f : ZMod N → ℝ) :
    pair (χ*z) (shift (ray N D h₀) f) =
      pair z (shift (ray N D h₀) (colorInput χ (fun _ : Fin 1 => h₀) 1*f)) := by
  have he : colorInput χ (fun _ : Fin 1 => h₀) 1 * f =
      colorInput χ (fun _ : Fin 1 => h₀) f :=
    funext fun _ => by simp only [Pi.mul_apply,colorInput,Pi.one_apply,mul_one]
  rw [he,ray_move _ hv]
  exact expect_congr rfl fun _ _ => by simp only [Pi.mul_apply];ring

omit [NeZero N] in
lemma input_shift (h₀ : ℕ) (hv : Invariant (wheel D) χ) (hχ : χ ∈ Cube (ZMod N) 1) :
    colorInput χ (fun _ : Fin 1 => h₀) 1 ∈ Cube (ZMod N) 1 ∧
    Invariant (wheel D) (colorInput χ (fun _ : Fin 1 => h₀) 1) := by
  refine ⟨Model.cube.mpr (colorInput_bound _ (Model.cube.mp hχ) (fun _ => abs_one.le)),?_⟩
  intro x y
  simp only [colorInput,Pi.one_apply,add_sub_right_comm x,hv _ y]

theorem swap_outer [Nonempty I] [DecidableEq I] (P₀ : Acorn.Net)
    (hA : Serves (Bool × I) P₀.narrow) (r₀ : ℕ) (hh : 0 < h₀)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : 2*exponent (Vertex Unit) < k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
    ∀ f ∈ row I (wheel n.factorial*N) r₀.factorial k b₀,
      |pair (χ*(P₀.wide n N-omegaW n.factorial)) (shift (ray _ r₀.factorial h₀) f)| ≤ ε := by
  filter_upwards [P₀.exchange hA (Nat.factorial_pos r₀) hh hk hu he,
    eventually_ge_atTop b₀,eventually_ge_atTop r₀] with n hn hn' hm
  filter_upwards [hn] with N hN
  rintro _ χ hχ hv _ ⟨a,ha,hb,u,hu,rfl⟩
  rw [ray_rel h₀ hv]
  obtain ⟨hc,hi⟩ := input_shift h₀ hv hχ
  exact hN _ ha (fun i j => (hb i j).trans hn') _ hu _ hc (inv_widen (wheel_chain hm) hi)

end
end Linnik2.Finch.Poppy

end

/- PoppyLine -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

def Simple (N d₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (c : ℝ) :=
  ∀ f ∈ Base N d₀ k b₀, |pair z f| ≤ c

theorem line_price (P₀ : Acorn.Net) (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial)
    (hk : Depth k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Simple (wheel n.factorial*N) d₀ (k+1) b₀ (χ*(P₀.wide n N-omegaW n.factorial)) ε := by
  let b := b₀*2^r₀.factorial
  have hm := (eventually_all_finset (Icc 1 b)).mpr fun h hh =>
    swap_outer P₀ P₀.two r₀ (mem_Icc.mp hh).1 hk.2.1 hk.2.2 b (half_pos he)
  filter_upwards [hm,P₀.budget] with n hn hb
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [(eventually_all_finset _).mpr hn,hb,hdil.eventually
    (finer_late hd hr (k+1) b₀ 0 (half_pos he))] with N hN hz hu
  intro _ χ hχ hv
  have ha := (mask_mass hz hχ).trans
    (show (3:ℝ) ≤ Saffron.charge 0*(Saffron.charge 0*3) by norm_num [Saffron.charge,ScreenOp.height])
  rw [←add_halves ε]
  refine hu _ ha (ε/2) ?_
  intro f hf
  obtain ⟨a,h₁,h₂,g,hg,rfl⟩ := read_unit hf
  change |pair _ (fullTest _ _ a g)| ≤ _
  rw [full_head]
  exact hN _ (mem_Icc.mpr ⟨h₁ 0,h₂ 0⟩) χ hχ hv _
    (row_unit (fun j : Fin k => h₁ j.succ) (fun j => h₂ j.succ) hg)

lemma Near.simple (hf : Near d₀ k b₀ a δ f) (hz : Model.mass z ≤ 3)
    (hh : Simple N d₀ k b₀ z c) (hc : 0 ≤ c) :
    |pair z f| ≤ a*c+3*δ := by
  obtain ⟨u,hu,hf⟩ := hf
  exact (price_sup hz (Model.cube.mp hf)).trans (add_le_add (extend hu hc hh) le_rfl)

end
end Linnik2.Finch.Poppy

end

/- PoppyLift -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

theorem outer_price (P₀ : Acorn.Net) (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial)
    (hh : 0 < h₀) (hk : Depth k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Plain (wheel n.factorial*N) d₀ k b₀ (shift (-(ray _ r₀.factorial h₀))
        (χ*(P₀.wide n N-omegaW n.factorial))) ε := by
  have hp := Nat.factorial_pos r₀
  have hδ := half_pos (half_pos he)
  filter_upwards [swap_outer P₀ P₀.four r₀ hh hk.1 hk.2.2
    (b₀*2^r₀.factorial) (half_pos he),P₀.budget] with n hn hb
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hb,hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows hp).eventually_ge_atTop 1),
    hdil.eventually (finer_late hd hr k b₀ 0 hδ)] with N hN hz hd' hp' hu
  intro _ χ hχ hv
  let : NeZero (span d₀ (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span r₀.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  have ha := (shift_mass (-(ray _ r₀.factorial h₀)) _).trans (mask_mass hz hχ)
  have heq : ε/2+ε/2/2+ε/2/2=ε := by ring
  rw [←heq]
  refine plain_lift hu ha ?_
  intro f hf g hg
  rw [pair_symm,←pair_adj]
  exact hN χ hχ hv _ (row_pair hf hg)

end
end Linnik2.Finch.Poppy

end

/- PoppyWheel -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

lemma Plain.shifted [Nonempty I] (h : Plain N d₀ k b₀ z a) (v : I → ZMod N) :
    Plain N d₀ k b₀ (shift (-v) z) a := by
  intro f hf g hg
  rw [pair_symm,←pair_adj]
  simp only [Model.pair,shift_at,Pi.mul_apply,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun i _ => ?_)
  exact h _ (row_stable Unit _ _ _ _ _ hf (v i)) _ (row_stable Unit _ _ _ _ _ hg (v i))

lemma mirrored_plain (h : Mirrored (Bool × Unit) d₀ k m z a) (hb : b₀ ≤ m)
    (hχ : χ ∈ Cube (ZMod N) 1) (hv : Invariant (wheel m.factorial) χ) :
    Plain N d₀ k b₀ (χ*z) a := by
  intro f hf g hg
  rw [show pair (χ*z) (f*g) = pair z (χ*(f*g)) from
    expect_congr rfl fun _ _ => by simp only [Pi.mul_apply];ring]
  obtain ⟨α,h₁,h₂,u,hu,he⟩ := row_pair hf hg
  rw [he]
  exact h (fun _ => false) _ h₁ (fun i j => (h₂ i j).trans hb) _ hu _ hχ hv

lemma wheel_mass (hn : wheel n.factorial ∣ N) (hm : wheel m.factorial ∣ N) :
    Model.mass (wheelRaw n N - wheelRaw m N) ≤ 3 := by
  have h : (𝔼 x, (wheelRaw n N x+wheelRaw m N x)) ≤ 3 := by
    rw [expect_add_distrib,Half.raw_mean hn,Half.raw_mean hm]
    norm_num
  refine (expect_le_expect fun x _ => ?_).trans h
  rw [Pi.sub_apply]
  exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (Half.raw_nn ..),abs_of_nonneg (Half.raw_nn ..)])

end
end Linnik2.Finch.Poppy

end

/- PoppyRead -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

abbrev drum (N D : ℕ) (i : Fin D) := ray N D (1*2^i.val)

structure Read (d₀ k b₀ D i : ℕ) (z : ZMod N → ℝ) (s u a b : ℝ) : Prop where
  cost : Model.mass z ≤ 3
  single : Simple N d₀ k b₀ z b
  outer : ∀ j, Plain N d₀ k b₀ (shift (-(drum N D j)) z) b
  high : ∀ p q', Path D s i p → Path D u i q' → Check N d₀ k b₀ z (p i) (q' i) a

lemma depth_up (hk : Depth k) : Depth (k+1) :=
  ⟨Nat.lt_succ_of_lt hk.1,Nat.lt_succ_of_lt hk.2.1,Nat.lt_succ_of_lt hk.2.2⟩

theorem available (P₀ : Acorn.Net) (hd : 0 < d₀) (hk : Depth k) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.500001 < s+u) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ r₀ : ℕ, d₀ ∣ r₀.factorial →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Read d₀ (k+1) b₀ r₀.factorial i (χ*(P₀.wide n N-omegaW n.factorial)) s u a b := by
  filter_upwards [Saffron.transfer P₀ hd (depth_up hk) b₀ hs hu hgap ha] with i hi
  intro b hb₁ r₀ hr
  have h₀ := eventually_all.mpr fun j : Fin r₀.factorial =>
    outer_price P₀ hd hr (by positivity : 0 < 1*2^j.val) (depth_up hk) b₀ hb₁
  filter_upwards [hi _ hr,P₀.budget,line_price P₀ hd hr hk b₀ hb₁,h₀]
    with n hn hb hl hm
  filter_upwards [hn,hb,hl,eventually_all.mpr hm] with N hN h₁ h₂ h₃
  intro _ χ hχ hv
  exact ⟨mask_mass h₁ hχ,h₂ _ hχ hv,fun j => h₃ j _ hχ hv,hN _ hχ hv⟩

end
end Linnik2.Finch.Poppy

end

/- PoppyData -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

structure Review (d₀ k b₀ D i : ℕ) (P Y Ω W : ZMod N → ℝ) (s u a b : ℝ) : Prop where
  nn : ∀ x, 0 ≤ P x
  upper : ∀ x, P x ≤ 3.2043*Y x
  period : Invariant (wheel D) W
  live : Model.mass (Ω-W) ≤ 3
  read : Read d₀ k b₀ D i (Y-Ω) s u a b
  wheel : Plain N d₀ k b₀ (Ω-W) b

def wide (P₀ : Acorn.Net) : FieldAt := fun x => P₀.wide x.level x.period

theorem prepared (P₀ : Acorn.Net) (o : Run g₀ (t₀+1) neutral ε)
    (hd : 0 < d₀) (hk : Depth k) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.500001 < s+u) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ x : Sample in o.models,
    ∀ χ : x.Func, χ ∈ Cube x.Space 1 → Invariant (wheel r₀.factorial) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ (k+1) b₀ r₀.factorial i (χ*primeField x) (χ*wide P₀ x)
        (χ*liveWeight x) (χ*fixedWeight r₀ x) s u a b := by
  filter_upwards [available P₀ hd hk b₀ hs hu hgap ha] with i hi
  intro b hb₁
  filter_upwards [o.change_at (I:=Bool × Unit) hd (Nat.succ_pos k) hb₁,
    eventually_ge_atTop d₀,eventually_ge_atTop b₀] with r₀ h₁ hd' hb
  have hr := Nat.dvd_factorial hd hd'
  have h₂ := o.sitewise (P:=fun n N [_] => ∀ χ ∈ Cube (Dom n N) 1,
    Invariant (wheel r₀.factorial) χ →
      Read d₀ (k+1) b₀ r₀.factorial i (χ*(P₀.wide n N-omegaW n.factorial)) s u a b) (hi _ hb₁ _ hr)
  have h₃ := o.sitewise (P:=fun n N [_] => ∀ x, Half.P (wheel n.factorial*N) x ≤
    3.2043*P₀.wide n N x) (Eventually.of_forall (fun n => P₀.prime_dom n))
  filter_upwards [h₁,h₂,h₃,o.tends.eventually_ge_atTop r₀] with x hx hy hp hn
  intro χ hχ hv hχ'
  have hn' := dvd_mul_right (wheel x.level.factorial) x.period
  have hw := (wheel_chain hn).trans hn'
  refine ⟨fun y => mul_nonneg (hχ' y) (prime_nn x y),?_,
    inv_times hv (raw_inv hw),?_,?_,?_⟩
  · intro y
    rw [Pi.mul_apply,Pi.mul_apply,mul_left_comm (3.2043:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp y) (hχ' y)
  · rw [←mul_sub]
    exact mask_mass (wheel_mass hn' hw) hχ
  · rw [←mul_sub]
    have h : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
    rw [h]
    exact hy _ hχ hv
  rw [←mul_sub]
  exact mirrored_plain hx hb hχ hv

end
end Linnik2.Finch.Poppy

end

/- PoppyIntensity -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

abbrev variance (D N : ℕ) [NeZero N] := Orbit.intensity N D 1

lemma sym_var (D N : ℕ) [NeZero N] : Sym (variance D N) := by
  intro x
  refine expect_congr rfl fun i _ => ?_
  have he := congrArg (fun z : ℂ => ‖z‖) (Violet.pulse_neg x i)
  simp only [pulse,Complex.norm_conj] at he
  exact congrArg (fun z : ℝ => z^2) he

lemma fare_var (D N : ℕ) [NeZero N] [NeZero D] [NeZero (span D N)] :
    Fare (variance D N) 1 :=
  Orbit.Binary.Price.of_realizes (Orbit.intensity_realizes 1)

lemma var_ok [NeZero D] (y : ZMod N) : |variance D N y| ≤ 1 := by
  rw [abs_of_nonneg (Orbit.intensity_unit 1 y).1]
  exact (Orbit.intensity_unit 1 y).2

lemma var_path [NeZero D] [NeZero (span D N)] {p : ℕ → ZMod N → ℝ}
    (hp : Path D r i p) : Path D r i (fun j => variance D N*p j) :=
  hp.mul (sym_var _ _) (fare_var _ _) var_ok

lemma path_le {p : ℕ → ZMod N → ℝ} (hp : Path D s i p) (hu : u ≤ s) :
    Path D u i p := by
  refine ⟨fun j hj => ?_,hp.step⟩
  have h := hp.shape j hj
  exact ⟨h.symm,h.price,h.safe,fun x hx => h.low x (hx.trans hu)⟩

lemma act_mul (hF : Sym F) (hG : Sym G) (f : ZMod N → ℝ) :
    act (F*G) f = act F (act G f) := by
  have h : Sym (F*G) := fun x => by simp only [Pi.mul_apply,hF x,hG x]
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act h,Hyssop.coeff_act hF,Hyssop.coeff_act hG,Pi.mul_apply,
    Complex.ofReal_mul,mul_assoc]

lemma coeff_avg (w : I → ZMod N → ℝ) (d : ZMod N) :
    coeff (fun x => 𝔼 i, w i x) d = 𝔼 i, coeff (w i) d := by
  simp only [coeff,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm,div_right_comm]

lemma act_var (D : ℕ) (f : ZMod N → ℝ) :
    act (variance D N) f = fun x =>
      𝔼 j, shift (drum N D j) (shift (-(drum N D j)) f) x := by
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act (sym_var _ _), coeff_avg
    (fun j => shift (drum N D j) (shift (-(drum N D j)) f))]
  simp only [coeff_shift,symb_neg,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    variance,Orbit.intensity,drum,expect_eq_sum_div_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul]

end
end Linnik2.Finch.Poppy

end

/- PoppyJensen -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W : ZMod N → ℝ}

lemma pair_avg (z : ZMod N → ℝ) (w : I → ZMod N → ℝ) :
    pair z (fun x => 𝔼 i, w i x) = 𝔼 i, pair z (w i) := by
  simp only [pair,mul_expect]
  rw [expect_comm]

lemma jensen_var (D : ℕ) (hY : ∀ x, 0 ≤ Y x) (G : ZMod N → ℝ) :
    pair Y (act (variance D N) G * act (variance D N) G) ≤
      𝔼 j, pair (shift (-(drum N D j)) Y)
        (shift (-(drum N D j)) G * shift (-(drum N D j)) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  rw [act_var]
  refine le_trans (b:=pair Y (fun x => 𝔼 j, shift (a j) (g j*g j) x)) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hY x)
    rw [Pi.mul_apply,←sq]
    apply (sq_avg (fun j => shift (a j) (g j) x)).trans
    apply expect_le_expect
    intro j _
    simpa only [shift_at,Pi.mul_apply,sq] using sq_avg (fun i => g j (x+a j i))
  rw [pair_avg Y (fun j => shift (a j) (g j*g j))]
  apply le_of_eq
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm]


omit [NeZero N] in
lemma inv_back (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (x : ZMod N) (j : Fin (span D N)) :
    W (x+(-ray N D h₀) j) = W (x-↑(h₀*2:ℕ)) := by
  have he : ray N D h₀ j = (wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ) := by
    simp only [ray,←Nat.cast_mul,←Nat.cast_add,atom_eq D (dvd_mul_left 2 h₀),pow_succ]
    ring
  rw [Pi.neg_apply,he,show x+ -((wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ)) =
      x-↑(h₀*2:ℕ)+(wheel D:ZMod N)*(-↑(atom D (h₀*2) j.val)) by ring]
  exact hv _ _

omit [NeZero N] in
lemma inv_product [NeZero (span D N)] (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (G : ZMod N → ℝ) : shift (-ray N D h₀) (W*G) =
    shift (-ray N D h₀) W * shift (-ray N D h₀) G := by
  funext x
  simp only [Pi.mul_apply,shift_at,inv_back hv,expect_const univ_nonempty,mul_expect]

lemma collapse_var [NeZero (span D N)] (hv : Invariant (wheel D) W) (G : ZMod N → ℝ) :
    (𝔼 j, pair (shift (-(drum N D j)) W)
      (shift (-(drum N D j)) G * shift (-(drum N D j)) G)) =
      pair W (G*act (variance D N) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  have he : pair W (G*act (variance D N) G) = pair (W*G) (act (variance D N) G) := by
    simp only [pair,Pi.mul_apply,mul_assoc]
  rw [he,act_var,pair_avg (W*G) (fun j => shift (a j) (g j))]
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm (g j)]
  simp only [g,a,drum,inv_product hv,pair,Pi.mul_apply,mul_assoc]

end
end Linnik2.Finch.Poppy

end

/- PoppyRate -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Hyssop (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {R : ℝ}

def total (i : ℕ) (x : ℝ) := 3*(Saffron.charge i*x)

lemma charge_min (i : ℕ) : 1 ≤ Saffron.charge i :=
  one_le_pow₀ (by norm_num)

lemma total_le (i : ℕ) (hx : 0 ≤ x) : x ≤ total i x := by
  have h := le_mul_of_one_le_left hx (charge_min i)
  unfold total
  linarith

structure Budget (i : ℕ) (R a b δ ε : ℝ) : Prop where
  big : 1 ≤ R
  first : 0 < a
  second : 0 < b
  rad : 0 < δ
  high : R*(R*a)+chargeError R (Saffron.charge i) δ ≤ ε
  low : total i R*(total i R*b)+chargeError (total i R) 1 (total i δ) ≤ ε
  one : total i R*b+3*total i δ ≤ ε

theorem budget (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∃ b δ : ℝ, Budget i R a b δ ε := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨a,ha,_,ha'⟩ := tiny_continuous (f:=fun a => R*(R*a))
    (by fun_prop) (by simp) half
  refine ⟨a,ha,fun i => ?_⟩
  let U := total i R
  let g := fun x => max (chargeError R (Saffron.charge i) x)
    (max (U*(U*x)+chargeError U 1 (total i x)) (U*x+3*total i x))
  have hg : Continuous g := by unfold g U chargeError total; fun_prop
  obtain ⟨b,hb,_,hb'⟩ := tiny_continuous hg (by simp [g,chargeError,total]) half
  simp only [g,max_le_iff] at hb'
  obtain ⟨hi,hj,hk⟩ := hb'
  exact ⟨b,b,hR,ha,hb,hb,by linarith only [ha',hi],hj.trans (half_le_self he.le),
    hk.trans (half_le_self he.le)⟩

omit [NeZero N] in
lemma unit_near [NeZero (span d₀ N)] (hb₀ : 0 < b₀) (hR : 1 ≤ R) (hδ : 0 ≤ δ) :
    Near d₀ k b₀ R δ (1 : ZMod N → ℝ) := by
  have h := row_unit (d:=d₀) (a:=fun _ : Fin k => 1) (fun _ => Nat.one_pos)
    (fun _ => hb₀) (f:=(1 : ZMod N → ℝ)) (Model.cube.mpr fun _ => by simp)
  change shift (multiSteps N d₀ _) 1 ∈ _ at h
  rw [shift_one] at h
  exact ⟨_,(Blend.one h).weaken hR,Model.cube.mpr (fun _ => by simpa using hδ)⟩

end
end Linnik2.Finch.Poppy

end
