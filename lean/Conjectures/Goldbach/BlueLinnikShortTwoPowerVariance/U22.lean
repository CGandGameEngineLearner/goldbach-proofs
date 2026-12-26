import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U21
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger022 for the common LinnikFiveUnconditional environment.

/- QuiltMass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

omit [DecidableEq I] in
lemma Pinned.mean [NeZero (strideDepth b n N)]
    (ha : Pinned n N b d ℓ ℓ' Z a₀ ρ) (z : MatSlot n N k) (S : Motif) :
    Model.pair (clothAt n N ℓ ℓ' Z z S.val) 1 ≤ ρ z := by
  have h := ha z S (fun _ _ => 1) (fun _ _ => abs_one.le)
    (fun _ => 1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simp only [probeList,expect_const univ_nonempty,prod_const_one,mul_one] at h
  simpa only [Model.pair,Pi.one_apply,mul_one] using (le_abs_self _).trans h

omit [DecidableEq I] in
lemma Pinned.mass [NeZero (strideDepth b n N)]
    (ha : Pinned n N b d ℓ ℓ' Z a₀ ρ) (hp : Priced ε ρ) (hz : ∀ x, 0 ≤ Z x)
    (z : MatSlot n N k) (S : Finset GridCS.Site) :
    Model.mass (clothAt n N ℓ ℓ' Z z S) ≤ 256*(1+ρ z) := by
  have h : Model.pair (omegaW n.factorial) (1 : Dom n N → ℝ) ≤ 1 := by
    simpa only [Model.pair,Pi.one_apply,mul_one] using
      (wheel_mean (N:=N) (Nat.factorial_pos n)).le
  have hu := screen_test (ℓ:=ℓ) (ℓ':=ℓ') z (hp.1 z) zero_le_one h (ha.mean z)
  refine le_trans (b:=Model.pair (screen n N ℓ ℓ' Z z) 1) (expect_le_expect ?_) hu
  intro x _
  simpa only [one_pow,one_mul,Pi.one_apply,mul_one] using
    screen_major (ℓ:=ℓ) (ℓ':=ℓ') z S hz le_rfl (fun _ => (one_mul _).symm.le) x


end
end Linnik2.Cubes.Full.Half

end

/- QuiltRescale -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

lemma Priced.more {A : Type*} [Fintype A] [Nonempty A] {ρ : A → ℝ}
    (hp : Priced (ε/4) ρ) (he : 0 < ε) (he' : ε ≤ 1) :
    Priced ε (fun z => ρ z + 256*(1+ρ z)*(ε/1024)) := by
  refine ⟨fun z => by have := hp.1 z; positivity,?_⟩
  simp only [expect_add_distrib,←expect_mul,←mul_expect,expect_const univ_nonempty]
  have hh := hp.2
  have hl : 1+(𝔼 z, ρ z) ≤ 2 := by linarith
  linarith only [he,hh,mul_le_mul_of_nonneg_right hl he.le]

theorem Serves.squares [Nonempty I] (hY : Serves (Option (Option I)) Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Option (Option I))) < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ ℓ' : Fin k → ℕ, Side n ℓ → Side n ℓ' →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Priced ε ρ ∧ ∀ z : MatSlot n N k, ∀ S : Motif,
      Allow n d k a (clothAt n N ℓ ℓ' (Y n N) z S.val) (ρ z) := by
  filter_upwards [hY.pin hd hk (show 0 < ε/4 by positivity) (by linarith),
    hY.nn,eventually_ge_atTop d] with n hn hp h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := (ε/1024)/(Fintype.card I:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,hp,(dilation (wheel_pos hb)).eventually hx] with N hN hy hX
  intro _ ℓ ℓ' hℓ hℓ' a ha hc
  let : NeZero (seats n N) := ⟨hX.1.ne'⟩
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  obtain ⟨ρ,hρ,hb''⟩ := hN ℓ ℓ' hℓ hℓ' a ha hc
  refine ⟨_,hρ.more he he',?_⟩
  intro z S u hu v hv hv'
  have h₂ := hb''.mass hρ hy z S.val
  refine (price_sup (ε:=ε/1024) h₂ ?_).trans (add_le_add (hb'' z S u hu v hv hv') le_rfl)
  intro x
  rw [Pi.mul_apply,←mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv x)).trans
  have hq := short_gap univ _ _ (fun i => fullTest_bound (d:=d) (a i) (hu i) x)
    (fun i => list_cap (M:=strideDepth b n N) d (a i) (hu i) x)
    (fun i => hX.2.2 (a i) (u i) (hu i) x)
  rw [card_univ,show (Fintype.card I:ℝ)*δ=ε/1024 from mul_div_cancel₀ _ (by positivity)] at hq
  exact hq


end
end Linnik2.Cubes.Full.Half

end

/- QuiltProduct -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

lemma product_slip {a b c d t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b-c*d| ≤ t+2/t*((a-c)^2+(b-d)^2) := by
  have e : a*b-c*d = a*(b-d)+b*(a-c)-(a-c)*(b-d) := by ring
  rw [e]
  refine (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl |>.trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)) le_rfl).trans ?_
  have h : |a-c| * |b-d| ≤ ((a-c)^2+(b-d)^2)/2 := by
    nlinarith only [sq_nonneg (|a-c|-|b-d|),sq_abs (a-c),sq_abs (b-d)]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add t t,←mul_assoc t (2/t),mul_div_cancel₀ _ ht.ne']
  nlinarith only [sq_nonneg (t-|a-c|),sq_nonneg (t-|b-d|),sq_abs (a-c),sq_abs (b-d),
    sq_nonneg (a-c),sq_nonneg (b-d),h,mul_le_of_le_one_left
      (mul_nonneg (abs_nonneg (a-c)) (abs_nonneg (b-d))) hu]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltDebit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

lemma cloth_cost (z : MatSlot n N k) (S : Finset GridCS.Site) (hz : ∀ x, 0 ≤ Z x)
    (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (h₀ : wsize (omegaW n.factorial) F ≤ δ)
    (h₁ : ∀ P : Motif, wsize (clothAt n N ℓ ℓ' Z' z P.val) F ≤ ε) :
    wsize (fun x => |clothAt n N ℓ ℓ' Z z S x|) F ≤ D^4*(256*(δ+ε)) := by
  have h := screen_test (F:=fun x => F x^2) z he hd h₀ h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D^4))
  rw [wsize, Model.pair,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (screen_major z S hz hD hu x) (sq_nonneg _)

omit [DecidableEq I] in
lemma cloth_mass (z : MatSlot n N k) (P : Motif) (hz : ∀ x, 0 ≤ Z x) (he : 0 ≤ ε)
    (h₁ : ∀ S : Motif, Credit I n d k h (clothAt n N ℓ ℓ' Z z S.val) ε)
    [NeZero (span d (wheel n.factorial*N))] :
    Model.mass (clothAt n N ℓ ℓ' Z z P.val) ≤ 256*(1+ε) := by
  have h₀ : wsize (omegaW n.factorial) (1 : Dom n N → ℝ) ≤ 1 := by
    simpa only [wsize,Pi.one_apply,one_pow,mul_one] using
      (wheel_mean (N:=N) (Nat.factorial_pos n)).le
  have h₂ (S : Motif) : wsize (clothAt n N ℓ ℓ' Z z S.val) 1 ≤ ε := by
    have h₃ := h₁ S (fun _ _ => 1) (fun _ _ => abs_one.le)
      (fun _ => 1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
    simpa only [Model.pair,wsize,Pi.one_apply,one_pow,Pi.mul_apply,weave,fullTest,probeList,
      expect_const univ_nonempty,prod_const_one,mul_one] using (le_abs_self _).trans h₃
  simpa only [Model.mass,wsize,Pi.one_apply,one_pow,mul_one,one_mul] using
    cloth_cost z P.val hz le_rfl (fun _ => (one_mul _).symm.le) he zero_le_one h₀ h₂


end
end Linnik2.Cubes.Full.Half

end

/- QuiltCharge -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable [NeZero X]

lemma pin_charge {f' g' : ZMod X → ℝ} {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (hm : Model.mass v ≤ R)
    (hc : |Model.pair v (f'*g')| ≤ ε)
    (ha : wsize (fun x => |v x|) (f-f') ≤ δ)
    (hb : wsize (fun x => |v x|) (g-g') ≤ δ) :
    |Model.pair v (f*g)| ≤ ε + (t*R+2/t*(δ+δ)) := by
  refine (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)).trans
    (add_le_add hc le_rfl)
  rw [Model.pair,Model.pair,←expect_sub_distrib]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hm ht.le)
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) (show 0 ≤ 2/t by positivity))
  refine (abs_expect_le _ _).trans (le_trans ?_ hh)
  rw [Model.mass,wsize,wsize,mul_expect,←expect_add_distrib,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_sub,abs_mul]
  simp only [Pi.mul_apply,Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left (product_slip ht hu (hf x) (hg x)) (abs_nonneg _)).trans_eq
    (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- QuiltWindow -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

def gapAt (P : U → ZMod X) (z : U × U) := P z.2 - P z.1

def foldAt (v : ZMod X → ℝ) (c : ℝ) (D x : ZMod X) :=
  v x * v (x+D) / c

omit [Fintype U] [NeZero X] in
lemma fold_support (he : ∀ x i, e (x-Q i)*Ω x=e (x-Q i)*c)
    (D x : ZMod X) (i : U) :
    foldAt e c D (x-Q i)*Ω x=foldAt e c D (x-Q i)*c := by
  rw [foldAt,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_right_comm,he,mul_right_comm]

lemma fold_once (P Q : U → ZMod X) [Nonempty U]
    (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x)=1)
    (he : ∀ x i, e (x-P i)*Ω x=e (x-P i)*c)
    (hf : ∀ x, |f x| ≤ 1) (g : ZMod X → ℝ) :
    (Model.pair e (shift P f * shift Q g)) ^ 2 ≤
    𝔼 z : U × U, Model.pair (foldAt e c (gapAt P z))
      (shift Q (g * moveBy (gapAt P z) g)) := by
  have ht := along_sq Q P hc hn hm he g (u:=fun _ => f) (fun _ => hf)
  refine le_trans (le_of_eq ?_) ht
  unfold Model.pair along
  rw [expect_comm (f:=fun j x => e x*g (x+Q j)*shift P f x)]
  simp only [Pi.mul_apply,shift_at,mul_expect,mul_left_comm,mul_comm]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltRoll -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

def duple (f : ZMod X → ℝ) (D : ZMod X) := f * moveBy D f

def roll (f : ZMod X → ℝ) (D E : ZMod X) := duple (duple f D) E

omit [NeZero X] in
lemma fold_times (e f : ZMod X → ℝ) (c : ℝ) (D : ZMod X) :
    foldAt (e*f) c D=foldAt e c D * duple f D := by
  ext x
  simp only [foldAt,Pi.mul_apply,duple,moveBy]
  ring

omit [NeZero X] in
lemma duple_move (f : ZMod X → ℝ) (D R : ZMod X) :
    duple (moveBy R f) D = moveBy R (duple f D) := by
  ext x
  simp only [duple,Pi.mul_apply,moveBy,add_right_comm x D R]

omit [NeZero X] in
lemma folded_roll (e f g : ZMod X → ℝ) (c : ℝ) (D E R S : ZMod X) :
    foldAt (foldAt (e * moveBy R f * moveBy S g) c D) c E =
    foldAt (foldAt e c D) c E * moveBy R (roll f D E) * moveBy S (roll g D E) := by
  simp only [fold_times,duple_move,roll]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltScatter -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

def tapped (A : J → ZMod X) (f : ZMod X → ℝ) (u : J → ZMod X → ℝ) (x : ZMod X) :=
  𝔼 j, f (x+A j) * u j x

lemma scatter (A : J → ZMod X) (e f g : ZMod X → ℝ)
    (u v : J → ZMod X → ℝ) :
    Model.pair e (tapped A f u * tapped A g v) =
    𝔼 z : J × J, Model.pair (e * moveBy (A z.1) f * moveBy (A z.2) g)
      (u z.1 * v z.2) := by
  unfold Model.pair
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [←univ_product_univ,expect_product]
  simp only [Pi.mul_apply,tapped,moveBy,expect_mul,mul_expect]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro j _
  ring

lemma roll_mean (A : J → ZMod X) (e f g : ZMod X → ℝ) :
    (𝔼 z : J × J, 𝔼 x, (e * moveBy (A z.1) f * moveBy (A z.2) g) x) =
    Model.pair e (shift A f * shift A g) := by
  rw [expect_comm]
  unfold Model.pair
  apply expect_congr rfl
  intro x _
  rw [←univ_product_univ,expect_product]
  simp only [Pi.mul_apply,shift_at,moveBy,expect_mul,mul_expect,mul_assoc]
  rw [expect_comm]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltLimit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

omit [NeZero X] in
lemma tapped_bound [Nonempty J] (A : J → ZMod X)
    (hf : ∀ x, |f x| ≤ 1) (hu : ∀ j x, |u j x| ≤ R) (x : ZMod X) :
    |tapped A f u x| ≤ R := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hu _ _)

omit [NeZero X] in
lemma tapped_delta [Nonempty J] (A : J → ZMod X) {ψ : J → ZMod X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hψ : ∀ j x, |ψ j x| ≤ 1)
    (hu : ∀ j x, |u j x-v' j x| ≤ ε) (x : ZMod X) :
    |tapped A f (fun j => ψ j * u j) x - tapped A f (fun j => ψ j * v' j) x| ≤ ε := by
  simp only [tapped,Pi.mul_apply,←expect_sub_distrib,←mul_sub]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun j _ => ?_)
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (hψ j x)).trans (hu j x))

lemma small_pair (a b c d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (he : |a-c| ≤ ε) (he' : |b-d| ≤ ε) : |a*b-c*d| ≤ ε+ε := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans he'
  · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans he


end
end Linnik2.Cubes.Full.Half

end

/- QuiltRound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

variable {ψ ψ' : J → ZMod X → ℝ} {u' v₀ : J → ZMod X → ℝ}

lemma tapped_price [Nonempty J] (A : J → ZMod X)
    (hm : Model.mass e ≤ 3) (hf : f ∈ Cube (ZMod X) 1) (hg : g ∈ Cube (ZMod X) 1)
    (hψ : ∀ j, ψ j ∈ Cube (ZMod X) 1) (hψ' : ∀ j, ψ' j ∈ Cube (ZMod X) 1)
    (hu : ∀ j x, |u j x| ≤ 1) (hv : ∀ j x, |v₀ j x| ≤ 1)
    (h₁ : ∀ j x, |u j x-u' j x| ≤ ε) (h₂ : ∀ j x, |v' j x-v₀ j x| ≤ ε) :
    |Model.pair e (tapped A f (fun j => ψ j*u j) * tapped A g (fun j => ψ' j*v' j))| ≤
    |Model.pair e (tapped A f (fun j => ψ j*u' j) * tapped A g (fun j => ψ' j*v₀ j))| +
      3*(ε+ε) := by
  apply price_sup hm
  intro x
  simp only [Pi.mul_apply]
  refine small_pair _ _ _ _ ?_ ?_
    (tapped_delta _ (cube.mp hf) (fun j => cube.mp (hψ j)) h₁ x)
    (tapped_delta _ (cube.mp hg) (fun j => cube.mp (hψ' j)) h₂ x)
  · refine tapped_bound _ (cube.mp hf) (fun j z => ?_) _
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hψ j) _)).trans (hu _ _)
  · refine tapped_bound _ (cube.mp hg) (fun j z => ?_) _
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hψ' j) _)).trans (hv _ _)


end
end Linnik2.Cubes.Full.Half

end

/- QuiltTrial -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

def ticket (R D t δ ε σ : ℝ) :=
  R*(R*ε) + (t*(256*(1+ε)) + 2/t*((D^4*(256*(δ+4*R^2*σ))) + (D^4*(256*(δ+4*R^2*σ)))))

omit [DecidableEq I] in
theorem quilt_trial_pair [NeZero (span d (wheel n.factorial*N))]
    (z : MatSlot n N k) (P : Motif) (hz : ∀ x, 0 ≤ Z x)
    (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (hc : ∀ S : Motif, Credit (Bool × Unit) n d k h (clothAt n N ℓ ℓ' Z z S.val) ε)
    (hc' : ∀ S : Motif, Credit (Bool × I) n d k h (clothAt n N ℓ ℓ' Z' z S.val) σ)
    (hP : Projected I n N d k h R δ) (hR : 1 ≤ R) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hs : 0 ≤ σ) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : Stacked I d h k n 1 F) (hg : Stacked I d h k n 1 G) :
    |Model.pair (clothAt n N ℓ ℓ' Z z P.val) (shift (ray _ d h) F * shift (ray _ d h) G)| ≤
      ticket R D t δ ε σ := by
  have hr := zero_lt_one.trans_le hR
  let A := ray (wheel n.factorial*N) d h
  have pr {f g} (h₀ : Stacked I d h k n 1 f) (h₁ : Stacked I d h k n R g)
      (h₂ : wsize (omegaW n.factorial) (shift A (f-g)) ≤ δ) :
      wsize (fun x => |clothAt n N ℓ ℓ' Z z P.val x|) (shift A f-shift A g) ≤
        D^4*(256*(δ+4*R^2*σ)) := by
    rw [←map_sub]
    refine cloth_cost z P.val hz hD hu (by positivity) hd h₂ fun S => ?_
    exact (le_abs_self _).trans ((hc' S).square hr (h₀.grow hR) h₁ h)
  obtain ⟨F',ha,hb,hh⟩ := hP F hf
  obtain ⟨G',hc₀,hc₁,hc₂⟩ := hP G hg
  refine pin_charge ht ht' (cube.mp (cube_shift A hf.bound)) (cube.mp (cube_shift A hg.bound))
    (cloth_mass z P hz he hc) ?_ (pr hf ha hh) (pr hg hc₀ hc₂)
  have hx := (((hc P).mixed hr hb hc₁).move A).flip.move A
  have hy := hx.flip 0 0 1 zero_lt_one (fun _ => 1) (cube.mpr fun _ => abs_one.le)
    (fun _ _ => rfl)
  simpa only [Model.pair,one_mul,add_zero,Pi.mul_apply] using hy


end
end Linnik2.Cubes.Full.Half

end

/- QuiltSum -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

lemma ticket_mono (ht : 0 < t) (hr : 0 < R) {e e' s s' : ℝ}
    (he : e ≤ e') (hs : s ≤ s') (D δ : ℝ) :
    ticket R D t δ e s ≤ ticket R D t δ e' s' := by
  unfold ticket
  gcongr

lemma tickets (D : ℝ) (hR : 1 ≤ R) (ht : 0 < t) (hu : t ≤ 1) :
    ticket R D t (t^2) (t^2/(4*R^2)) (t^2/(4*R^2)) ≤ t*(513+2048*D^4) := by
  have hp := zero_lt_one.trans_le hR
  have hv := subfee hR (pow_le_one₀ ht.le hu (n:=2))
  have hm : t^2 ≤ t := pow_le_of_le_one ht.le hu (by decide : (2:ℕ) ≠ 0)
  unfold ticket
  rw [mul_div_cancel₀ _ (by positivity : 4*R^2 ≠ 0),←mul_assoc R R,
    ←sq,show R^2*(t^2/(4*R^2))=t^2/4 by field_simp]
  have hx : t*(256*(1+t^2/(4*R^2))) ≤ t*512 :=
    mul_le_mul_of_nonneg_left (by linarith only [hv]) ht.le
  refine (add_le_add (show t^2/4 ≤ t by linarith only [hm,ht])
    (add_le_add hx le_rfl)).trans_eq ?_
  field_simp
  ring

omit [NeZero N] in
lemma Priced.ticket_sum [NeZero (seats n N)]
    (hR : 1 ≤ R) (ht : 0 < t) (hu : t ≤ 1) (hρ : Priced (t^2/(4*R^2)) ρ)
    (hτ : Priced (t^2/(4*R^2)) τ) (he : t*(513+2048*D^4) ≤ ε) :
    Priced ε (fun z => ticket R D t (t^2) (ρ z) (τ z)) := by
  have hp := zero_lt_one.trans_le hR
  refine ⟨?_,?_⟩
  · intro z
    unfold ticket
    have := hρ.1 z
    have := hτ.1 z
    positivity
  simp only [ticket,expect_add_distrib,←mul_expect,expect_const univ_nonempty]
  exact (ticket_mono ht hp hρ.2 hτ.2 D (t^2)).trans ((tickets D hR ht hu).trans he)


end
end Linnik2.Cubes.Full.Half

end

/- QuiltPass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

def SquarePass (I : Type*) [Fintype I] (n N d k h : ℕ) [NeZero N]
    (ℓ ℓ' : Fin k → ℕ) (Z : Dom n N → ℝ) (ε : ℝ) :=
  ∃ ρ, Priced ε ρ ∧ ∀ z, ∀ P : Motif, ∀ F G : Dom n N → ℝ,
    Stacked I d h k n 1 F → Stacked I d h k n 1 G →
    |Model.pair (clothAt n N ℓ ℓ' Z z P.val)
      (shift (ray _ d h) F * shift (ray _ d h) G)| ≤ ρ z

abbrev TwoMore (I : Type*) := Option (Option (Bool × I))

theorem Setting.square_pass [Nonempty I] (hi : Serves (Option (Option (Bool × Unit))) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hk' : 2*exponent (Vertex (Option (Option (Bool × I)))) < k)
    (hu : 2*exponent (Vertex (Option (Option (Bool × Unit)))) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ ℓ' : Fin k → ℕ, Side n ℓ → Side n ℓ' →
      SquarePass I n N d k h ℓ ℓ' (p.narrow i n N) ε := by
  obtain ⟨j,⟨_,hB⟩,hij⟩ := ((p.arbitrary (Option (Option (Bool × I)))).and (eventually_ge_atTop i)).exists
  obtain ⟨t,ht,ht',hprice⟩ := tiny_continuous
    (f:=fun t => t*(513+2048*(fee j)^4)) (by fun_prop) (by simp) he
  have ht₂ := pow_pos ht 2
  obtain ⟨R,hR,hP⟩ := project_stack hd hh hk ht₂
  have hr := zero_lt_one.trans_le hR
  have h₀ : 0 < t^2/(4*R^2) := by positivity
  have h₁ := subfee hR (pow_le_one₀ ht.le ht' (n:=2))
  filter_upwards [hP,hi.nn,Serves.squares (k:=k) (d:=d) (ε:=t^2/(4*R^2)) (Y:=p.narrow i) (I:=Bool × Unit) hi hd hu h₀ h₁,Serves.squares (k:=k) (d:=d) (ε:=t^2/(4*R^2)) (Y:=p.narrow j) (I:=Bool × I) hB hd hk' h₀ h₁,
    eventually_ge_atTop h] with n hn hp hc hb hl
  have htX := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hp,hc,hb,p.narrow_le hij n,htX.eventually
    ((span_grows hd).eventually_ge_atTop 1),htX.eventually
    ((span_grows (Nat.factorial_pos n)).eventually_ge_atTop 1)]
      with N hN hY hC hB' hW hS hT
  intro _ ℓ ℓ' hℓ hℓ'
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (seats n N) := ⟨Nat.ne_of_gt hT⟩
  obtain ⟨ρ,hρ,H⟩ := hC ℓ ℓ' hℓ hℓ' (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl)
  obtain ⟨τ,hτ,H'⟩ := hB' ℓ ℓ' hℓ hℓ' (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl)
  refine ⟨_,Priced.ticket_sum hR ht ht' hρ hτ hprice,?_⟩
  exact fun z P F G hf hg => quilt_trial_pair z P hY (fee_ge_one j) hW (H z) (H' z)
    hN hR ht₂.le (hρ.1 z) (hτ.1 z) ht ht' hf hg


end
end Linnik2.Cubes.Full.Half

end

/- QuiltTwice -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

lemma fold_twice (P Q : U → ZMod X) [Nonempty U]
    (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x)=1)
    (hψ : ∀ x, 0 ≤ Ψ x) (hm' : (𝔼 x, Ψ x)=1)
    (he : ∀ x i, e (x-P i)*Ω x=e (x-P i)*c)
    (he' : ∀ x i, e (x-Q i)*Ψ x=e (x-Q i)*c)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    (Model.pair e (shift P f * shift Q g)) ^ 4 ≤
    𝔼 z : (U × U) × (U × U), 𝔼 x,
      foldAt (foldAt e c (gapAt P z.1)) c (gapAt Q z.2) x := by
  rw [show 4=2*2 by rfl, pow_mul, ←univ_product_univ, expect_product]
  refine (pow_le_pow_left₀ (sq_nonneg _) (fold_once P Q hc hn hm he hf g) 2).trans
    ((square_mean _).trans ?_)
  apply expect_le_expect
  intro z _
  apply back_cs Q hc hψ hm' (fold_support he' (gapAt P z))
  intro x
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hg _)


end
end Linnik2.Cubes.Full.Half

end

/- QuiltFold -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

lemma fold_tapped (A : J → ZMod X) (P Q : U → ZMod X) [Nonempty U]
    (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x)=1)
    (hψ : ∀ x, 0 ≤ Ψ x) (hm' : (𝔼 x, Ψ x)=1)
    (he : ∀ x i, e (x-P i)*Ω x=e (x-P i)*c)
    (he' : ∀ x i, e (x-Q i)*Ψ x=e (x-Q i)*c)
    (f g : ZMod X → ℝ) (hu : ∀ j x, |u j x| ≤ 1) (hv : ∀ j x, |v' j x| ≤ 1) :
    (Model.pair e (tapped A f (fun j => shift P (u j)) *
      tapped A g (fun j => shift Q (v' j))))^4 ≤
    𝔼 z : (U × U) × (U × U),
      Model.pair (foldAt (foldAt e c (gapAt P z.1)) c (gapAt Q z.2))
        (shift A (roll f (gapAt P z.1) (gapAt Q z.2)) *
         shift A (roll g (gapAt P z.1) (gapAt Q z.2))) := by
  let R (i : J × J) := e * moveBy (A i.1) f * moveBy (A i.2) g
  let H (i : J × J) (z : (U × U) × (U × U)) :=
    𝔼 x, foldAt (foldAt (R i) c (gapAt P z.1)) c (gapAt Q z.2) x
  rw [scatter]
  refine (pow_avg _ 2).trans (le_trans (b:=𝔼 i, 𝔼 z, H i z) ?_ (le_of_eq ?_))
  · apply expect_le_expect
    intro i _
    apply fold_twice P Q hc hn hm hψ hm' _ _ (hu i.1) (hv i.2)
    · intro x j
      simp only [Pi.mul_apply]
      rw [mul_right_comm, mul_right_comm (e _),he,mul_right_comm (e _),mul_right_comm]
    · intro x j
      simp only [Pi.mul_apply]
      rw [mul_right_comm, mul_right_comm (e _),he',mul_right_comm (e _),mul_right_comm]
  · rw [expect_comm]
    apply expect_congr rfl
    intro z _
    simp only [H,R,folded_roll]
    exact roll_mean _ _ _ _


end
end Linnik2.Cubes.Full.Half

end

/- QuiltIdentify -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

lemma up_sum (W : ℕ) (u v : ZMod N) : up W (u+v) = up W u + up W v :=
  (up_add W 0 u v).symm

lemma cloth_all [NeZero (wheel B)] {E : ZMod (wheel B*N) → ℝ} (hz : NeutralOn B E)
    (t u : ZMod N) :
    foldAt (foldAt (E-omegaW B) (residueMass B) (up (wheel B) t)) (residueMass B)
      (up (wheel B) u) = cloth B E t u allSites.val := by
  have hc : 0 < residueMass B := zero_lt_one.trans_le (residue_ge _)
  have hzero : up (wheel B) (0:ZMod N) = 0 := by simp [up,embed]
  ext x
  simp only [foldAt,Pi.sub_apply,omega_up,cloth,allSites,Fintype.prod_prod_type,
    Fintype.prod_bool,post,ite_true,Bool.false_eq_true,ite_false,add_zero,
    hzero,up_sum,←add_assoc]
  by_cases h : omegaW (N:=N) B x = residueMass B
  · rw [h]
    field_simp
  have hx : E x = 0 := (mul_eq_mul_left_iff.mp (hz x)).resolve_left h
  have hx' : omegaW (N:=N) B x = 0 := by
    simp only [omegaW,lift,scale] at h ⊢
    split at h
    · exact (h rfl).elim
    · rename_i he
      simp only [he,ite_false]
  simp [hx,hx']


end
end Linnik2.Cubes.Full.Half

end

/- QuiltShift -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {u v' ψ ψ' : RangeX n N d → Dom n N → ℝ}

omit [DecidableEq I] in
lemma Stacked.duple (hf : Stacked I d h k n 1 f) (D : ZMod X) :
    Stacked (Bool × I) d h k n 1 (Half.duple f D) := by
  simpa only [one_mul,Half.duple] using hf.times (hf.move D)

omit [DecidableEq I] in
lemma Stacked.roll (hf : Stacked I d h k n 1 f) (D E : ZMod X) :
    Stacked (Bool × Bool × I) d h k n 1 (Half.roll f D E) := (hf.duple D).duple E

omit [DecidableEq I] in
theorem SquarePass.drift_four [NeZero (seats n N)] [NeZero (span d (wheel n.factorial*N))]
    (hp : SquarePass (Bool × Bool × I) n N d k h ℓ ℓ' Z ε)
    (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ) (hℓ' : Side n ℓ')
    (hf : Stacked I d h k n 1 F) (hg : Stacked I d h k n 1 G)
    (hu : ∀ j x, |u j x| ≤ 1) (hv : ∀ j x, |v' j x| ≤ 1) :
    (Model.pair (Z-omegaW (N:=N) n.factorial)
      (tapped (ray _ d h) F (fun j => shift (drift n N ℓ) (u j)) *
       tapped (ray _ d h) G (fun j => shift (drift n N ℓ') (v' j))))^4 ≤ ε := by
  have ht := fold_tapped (ray _ d h) (drift n N ℓ) (drift n N ℓ')
    (zero_lt_one.trans_le (residue_ge _)) (fun _ => scale_nn _ _) (offset_mean ℓ)
    (fun _ => scale_nn _ _) (offset_mean ℓ') (offset_support hz hℓ) (offset_support hz hℓ')
    F G hu hv
  obtain ⟨ρ,hρ,hρ'⟩ := hp
  refine ht.trans ((expect_le_expect fun z _ => ?_).trans hρ.2)
  simp only [gapAt,drift_delta hℓ,drift_delta hℓ',cloth_all hz]
  exact (le_abs_self _).trans (hρ' z allSites _ _ (hf.roll _ _) (hg.roll _ _))


end
end Linnik2.Cubes.Full.Half

end

/- QuiltMask -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {u v' ψ ψ' : RangeX n N d → Dom n N → ℝ}

variable {β β' : RangeX n N d → Dom n N → ℝ}

def Masked (n N d : ℕ) [NeZero N] (ψ : RangeX n N d → Dom n N → ℝ) :=
  (∀ j, ψ j ∈ Cube (Dom n N) 1) ∧ ∀ j, Invariant (wheel n.factorial) (ψ j)

lemma Masked.absorb (hℓ : Side n ℓ) (hu : ∀ j x, |u j x| ≤ 1)
    (hv : Masked n N d ψ) :
    ∃ g : RangeX n N d → Dom n N → ℝ, (∀ j x, |g j x| ≤ 1) ∧
      (fun j => ψ j * shift (drift n N ℓ) (u j)) =
        (fun j => shift (drift n N ℓ) (g j)) := by
  refine ⟨fun j x => ψ j (x-(↑(∑ i, ℓ i) : Dom n N))*u j x,?_,?_⟩
  · intro j x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hv.1 j) _)).trans (hu j x)
  funext j x
  simp only [Pi.mul_apply,shift_at,pull_mask hℓ (hv.2 j),mul_expect]

omit [DecidableEq I] in
lemma SquarePass.small [NeZero (seats n N)] [NeZero (span d (wheel n.factorial*N))]
    (hp : SquarePass (Bool × Bool × I) n N d k h ℓ ℓ' Z (ε^4)) (he : 0 < ε)
    (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ) (hℓ' : Side n ℓ')
    (hf : Stacked I d h k n 1 F) (hg : Stacked I d h k n 1 G)
    (hu : ∀ j x, |u j x| ≤ 1) (hv : ∀ j x, |v' j x| ≤ 1)
    (hm : Masked n N d ψ) (hm' : Masked n N d ψ') :
    |Model.pair (Z-omegaW (N:=N) n.factorial)
      (tapped (ray _ d h) F (fun j => ψ j * shift (drift n N ℓ) (u j)) *
       tapped (ray _ d h) G (fun j => ψ' j * shift (drift n N ℓ') (v' j)))| ≤ ε := by
  obtain ⟨g,hg₁,hg₂⟩ := hm.absorb hℓ hu
  obtain ⟨r,hr₁,hr₂⟩ := hm'.absorb hℓ' hv
  rw [hg₂,hr₂]
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) he.le
  rw [Even.pow_abs (by decide : Even 4)]
  exact hp.drift_four hz hℓ hℓ' hf hg hg₁ hr₁


end
end Linnik2.Cubes.Full.Half

end

/- QuiltAverage -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {U : Type*} [Fintype U] {A : J → ZMod X} {P Q : U → ZMod X}
variable {c : ℝ} {e Ω Ψ : ZMod X → ℝ}
variable [NeZero X]

variable {u v' : J → ZMod X → ℝ} {D₁ D₂ : ZMod X}

omit [NeZero X] in
lemma tapped_av (A : J → ZMod X) (f : ZMod X → ℝ)
    (ψ : J → ZMod X → ℝ) (u : U → J → ZMod X → ℝ) :
    tapped A f (fun j => ψ j*(fun x => 𝔼 i, u i j x)) =
      fun x => 𝔼 i, tapped A f (fun j => ψ j*u i j) x := by
  funext x
  simp only [tapped,Pi.mul_apply,mul_expect]
  rw [expect_comm]

lemma product_av (e : ZMod X → ℝ) (F G : U → ZMod X → ℝ) :
    Model.pair e ((fun x => 𝔼 i, F i x)*(fun x => 𝔼 i, G i x)) =
      𝔼 i, 𝔼 j, Model.pair e (F i * G j) := by
  unfold Model.pair
  simp only [Pi.mul_apply,mul_expect,expect_mul]
  conv_rhs => rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  rw [expect_comm]


end
end Linnik2.Cubes.Full.Half

end

/- QuiltSplit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {u v' ψ ψ' : RangeX n N d → Dom n N → ℝ}

variable {β β' : RangeX n N d → Dom n N → ℝ}

omit [NeZero N] in
lemma probe_split [NeZero b] (hb : d*b=n.factorial) (q : ℕ) (F : Dom n N → ℝ) :
    probeList (seats n N*b) d (fun _ : Fin k => q) F =
    fun x => 𝔼 i : WordSpace b k, shift (drift n N
      (multiLabels (b:=b) (m:=k) d (fun _ => q) i)) F x := by
  funext x
  rw [split_multi,hb]
  rfl

omit [DecidableEq I] in
lemma split_tapped [NeZero b] [NeZero (seats n N)] [NeZero (span d (wheel n.factorial*N))]
    (hp : ∀ ℓ ℓ' : Fin k → ℕ, Side n ℓ → Side n ℓ' →
      SquarePass (Bool × Bool × I) n N d k h ℓ ℓ' Z (ε^4))
    (he : 0 < ε) (hz : NeutralOn n.factorial Z)
    (hf : Stacked I d h k n 1 F) (hg : Stacked I d h k n 1 G)
    (hu : ∀ j x, |u j x| ≤ 1) (hv : ∀ j x, |v' j x| ≤ 1)
    (hm : Masked n N d ψ) (hm' : Masked n N d ψ')
    (hd : 0 < d) (hb : d*b=n.factorial) (hq : 0 < q) (hn : q ≤ n)
    (hs : 0 < s) (hn' : s ≤ n) :
    |Model.pair (Z-omegaW (N:=N) n.factorial)
      (tapped (ray _ d h) F (fun j => ψ j * probeList (seats n N*b) d (fun _ : Fin k => q) (u j)) *
       tapped (ray _ d h) G (fun j => ψ' j * probeList (seats n N*b) d (fun _ : Fin k => s) (v' j)))| ≤ ε := by
  simp only [probe_split hb]
  let a := fun q : ℕ => multiLabels (b:=b) (m:=k) d (fun _ => q)
  rw [tapped_av _ _ ψ (fun i j => shift (drift n N (a q i)) (u j)),
    tapped_av _ _ ψ' (fun i j => shift (drift n N (a s i)) (v' j)),product_av]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i' _
  have hℓ := side_single hd hb hq hn i
  have hℓ' := side_single hd hb hs hn' i'
  exact (hp _ _ hℓ hℓ').small he hz hℓ hℓ' hf hg hu hv hm hm'


end
end Linnik2.Cubes.Full.Half

end

/- QuiltCompare -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {χ z₀ : ZMod X → ℝ}

variable {V : ℕ → ZMod N → ℝ} {Z Z' : Dom n N → ℝ}

variable {ℓ : Fin k → ℕ}
variable {ℓ' : Fin k → ℕ} {S : Motif}

variable {ρ τ : MatSlot n N k → ℝ} {F G : Dom n N → ℝ} {p : Setting}
variable {i : ℕ} {a₀ : I → Fin k → ℕ}
variable {z₁ : MatSlot n N k}

variable {t : ℝ}

variable {u v' ψ ψ' : RangeX n N d → Dom n N → ℝ}

variable {β β' : RangeX n N d → Dom n N → ℝ}

namespace Setting

def twoDeep (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :=
  2*exponent (Vertex (Option (Option (Bool × I)))) < k

theorem tapped_compare [Nonempty I] (hi : Serves (Option (Option (Bool × Unit))) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Bool × Bool × I)) < k)
    (hk' : twoDeep (Bool × Bool × I) k)
    (ht : 2*exponent (Vertex (Option (Option (Bool × Unit)))) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ F G : Dom n N → ℝ, Stacked I d h k n 1 F → Stacked I d h k n 1 G →
    ∀ q s : ℕ, 0 < q → q ≤ n → 0 < s → s ≤ n →
    ∀ u v : RangeX n N d → Dom n N → ℝ, (∀ j x, |u j x| ≤ 1) → (∀ j x, |v j x| ≤ 1) →
    ∀ ψ ψ' : RangeX n N d → Dom n N → ℝ, Masked n N d ψ → Masked n N d ψ' →
      |Model.pair (p.narrow i n N-omegaW n.factorial)
        (tapped (ray _ d h) F (fun j => ψ j * strideTest _ d k q (u j)) *
         tapped (ray _ d h) G (fun j => ψ' j * strideTest _ d k s (v j)))| ≤ ε := by
  unfold twoDeep at hk'
  have h₀ := half_pos he
  filter_upwards [square_pass (I:=Bool × Bool × I) hi hd hh hk hk' ht (pow_pos h₀ 4),hi.mass_bound,
    eventually_ge_atTop d] with n hn hm hl
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd hl
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos n : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  have hx := close_strides k hd hb' (show 0 < ε/12 by positivity)
  rw [←hb] at hx
  filter_upwards [hn,hm,(dilation (wheel_pos (Nat.factorial_pos n))).eventually hx] with N hN hM hX
  intro _ F G hf hg q s hq hq' hs hs' u v hu hv ψ ψ' hψ hψ'
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  let : NeZero (seats n N) := ⟨hX.1.ne'⟩
  have hz : NeutralOn n.factorial (p.narrow i n N) := neutral_rebase _
  have h₁ := split_tapped hN h₀ hz hf hg hu hv hψ hψ' hd hb.symm hq hq' hs hs'
  have h₂ := tapped_price (ray _ d h) hM hf.bound hg.bound hψ.1 hψ'.1
    (fun j => strideTest_bound k q (hu j))
    (fun j => strides_bound _ _ _ (hv j))
    (fun j => hX.2.2 q (u j) (hu j))
    (fun j => hX.2.2 s (v j) (hv j))
  exact h₂.trans ((add_le_add h₁ le_rfl).trans_eq (by ring))


end Setting

end
end Linnik2.Cubes.Full.Half

end

/- SpecHat -/
section
namespace Linnik2.Spectral
open Finset ZMod Model
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

def coeff (f : ZMod n → ℝ) (d : ZMod n) : ℂ :=
  (∑ x, (f x : ℂ) * stdAddChar (d*x)) / n

def symb (a : ι → ZMod n) (d : ZMod n) : ℂ :=
  (∑ i, stdAddChar (-(d*a i))) / Fintype.card ι

lemma char_neg (d : ZMod n) : stdAddChar (-d) = conj (stdAddChar d) := by
  rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma symb_neg (a : ι → ZMod n) (d : ZMod n) :
    symb (-a) d = conj (symb a d) := by
  simp only [symb, map_div₀, map_sum, map_natCast, Pi.neg_apply, mul_neg, char_neg]

lemma symb_bound (a : ι → ZMod n) (d : ZMod n) : ‖symb a d‖ ≤ 1 := by
  unfold symb
  rw [norm_div]
  by_cases h : Nonempty ι
  · rw [Complex.norm_natCast]
    have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ hp).mpr
    apply (norm_sum_le _ _).trans
    simp [stdAddChar_apply]
  · have : IsEmpty ι := not_nonempty_iff.mp h
    simp

lemma coeff_shift (a : ι → ZMod n) (f : ZMod n → ℝ) (d : ZMod n) :
    coeff (shift a f) d = symb a d * coeff f d := by
  simp only [coeff, symb, shift_at, expect_eq_sum_div_card, card_univ, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [div_mul_div_comm]
  simp_rw [div_mul_eq_mul_div, ←sum_div, div_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (a i)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ←AddChar.map_add_eq_mul]
  congr 2
  ring

lemma coeff_sub (f g : ZMod n → ℝ) (d : ZMod n) :
    coeff (f-g) d = coeff f d - coeff g d := by
  simp only [coeff, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, sub_div]


end
end Linnik2.Spectral

end

/- SpecParse -/
section
namespace Linnik2.Spectral
open Finset ZMod Model
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

lemma inverse (f : ZMod n → ℝ) (x : ZMod n) :
    ∑ d, coeff f d * stdAddChar (-(d*x)) = (f x : ℂ) := by
  simp only [coeff, div_mul_eq_mul_div, ←sum_div, sum_mul, mul_assoc,
    ←AddChar.map_add_eq_mul, ←sub_eq_add_neg, ←mul_sub]
  rw [sum_comm]
  simp only [←mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card,
    sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact mul_div_cancel_right₀ _ hn

lemma parseval (f g : ZMod n → ℝ) :
    (pair f g : ℂ) = ∑ d, coeff f d * conj (coeff g d) := by
  simp only [pair, expect_eq_sum_div_card, card_univ, ZMod.card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have h (d : ZMod n) : conj (coeff g d) =
      (∑ x, (g x : ℂ) * stdAddChar (-(d*x))) / n := by
    simp only [coeff, map_div₀,map_natCast,map_sum,map_mul,Complex.conj_ofReal, char_neg]
  simp only [h, ← mul_div_assoc, mul_sum, ←sum_div]
  rw [sum_comm]
  simp_rw [mul_left_comm (coeff _ _) (_ : ℂ) (stdAddChar _), ←mul_sum, inverse]
  simp only [mul_comm]

lemma parseval_size (f : ZMod n → ℝ) : size f = ∑ d, ‖coeff f d‖^2 := by
  apply Complex.ofReal_injective
  rw [show size f = pair f f by simp [size,pair,sq], parseval, Complex.ofReal_sum]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]


end
end Linnik2.Spectral

end

/- SpecIter -/
section
namespace Linnik2.Spectral
open Finset ZMod Model
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι]

def drag (a : ι → ZMod n) (f : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => f
  | m+1 => drag a f m - shift a (shift (-a) (drag a f m))

def rod (a : ι → ZMod n) (f : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => 0
  | m+1 => rod a f m + shift (-a) (drag a f m)

lemma rod_apply (a : ι → ZMod n) (f : ZMod n → ℝ) (m : ℕ) :
    shift a (rod a f m) = f - drag a f m := by
  induction m with
  | zero => simp [drag,rod]
  | succ m ih =>
    rw [rod,drag,map_add,ih]
    abel

variable [Nonempty ι] {R : ℝ} {f : ZMod n → ℝ}

lemma drag_cube (a : ι → ZMod n) (hf : f ∈ Cube _ R) (m : ℕ) :
    drag a f m ∈ Cube _ (2^m * R) := by
  induction m with
  | zero => simpa [drag]
  | succ m ih =>
    have h := cube_shift a (cube_shift (-a) ih)
    apply cube.mpr
    intro i
    rw [drag,Pi.sub_apply]
    apply (abs_sub _ _).trans
    rw [pow_succ]
    linarith only [cube.mp ih i,cube.mp h i]

lemma rod_cube (a : ι → ZMod n) (hr : 0 ≤ R) (hf : f ∈ Cube _ R) (m : ℕ) :
    rod a f m ∈ Cube _ (2^m * R) := by
  induction m with
  | zero => simpa [rod] using cube_zero (ι:=ZMod n) hr
  | succ m ih =>
    have h := cube_shift (-a) (drag_cube a hf m)
    apply cube.mpr
    intro i
    rw [rod,Pi.add_apply]
    apply (abs_add_le _ _).trans
    rw [pow_succ]
    linarith only [cube.mp ih i,cube.mp h i]


end
end Linnik2.Spectral

end

/- SpecScalar -/
section
namespace Linnik2.Spectral
open Finset ZMod Model
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

def gate (m : ℕ) (x : ℝ) := 1 - (1-x)^m

lemma gate_le {x : ℝ} (hx : x ≤ 1) (m : ℕ) : gate m x ≤ 1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr hx) _)

lemma gate_nn {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) (m : ℕ) : 0 ≤ gate m x :=
  sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

lemma gate_succ (x : ℝ) (m : ℕ) : gate (m+1) x = gate m x + x*(1-x)^m := by
  unfold gate
  rw [pow_succ]
  ring

lemma gate_upper {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) (m : ℕ) :
    gate m x ≤ m*x := by
  induction m with
  | zero => simp [gate]
  | succ m ih =>
    rw [gate_succ,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    exact mul_le_of_le_one_right h (pow_le_one₀ (by linarith) (by linarith))

lemma gate_lower {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) (m : ℕ) :
    m*x*(1-x)^m ≤ gate m x := by
  induction m with
  | zero => simp [gate]
  | succ m ih =>
    rw [gate_succ,Nat.cast_succ]
    have hm : 0 ≤ (m:ℝ)+1 := by positivity
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-x) (by linarith) (Nat.le_succ m))
      (mul_nonneg hm h))
    rw [add_mul,one_mul,add_mul]
    exact add_le_add_left ih _

lemma gate_tail {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) (m : ℕ) :
    m*x*((1-x)^m)^2 ≤ gate m x := by
  have ht := pow_le_one₀ (show 0 ≤ 1-x by linarith) (by linarith) (n:=m)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (pow_nonneg (by linarith : 0 ≤ 1-x) m) ht)
    (by positivity : 0 ≤ (m:ℝ)*x)).trans (gate_lower h hx m)

lemma gate_half {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) {m : ℕ} (hm : 1 ≤ m*x) :
    1 ≤ 2*gate m x := by
  have t := gate_lower h hx m
  have z := mul_le_mul_of_nonneg_right hm (pow_nonneg (show 0 ≤ 1-x by linarith) m)
  unfold gate at *
  linarith


end
end Linnik2.Spectral

end

/- SpecForms -/
section
namespace Linnik2.Spectral
open Finset ZMod Model
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

def amp (a : ι → ZMod n) (d : ZMod n) := ‖symb a d‖^2

lemma amp_nn (a : ι → ZMod n) (d : ZMod n) : 0 ≤ amp a d := sq_nonneg _

lemma amp_le (a : ι → ZMod n) (d : ZMod n) : amp a d ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (symb_bound _ _)

lemma amp_neg (a : ι → ZMod n) (d : ZMod n) : amp (-a) d = amp a d := by
  simp [amp, symb_neg]

lemma coeff_drag (a : ι → ZMod n) (f : ZMod n → ℝ) (d : ZMod n) (m : ℕ) :
    coeff (drag a f m) d = ((1 - amp a d)^m : ℝ) * coeff f d := by
  induction m with
  | zero => simp [drag]
  | succ m ih =>
    rw [drag, coeff_sub, coeff_shift, coeff_shift, symb_neg, ←mul_assoc (symb a d),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ih, pow_succ]
    unfold amp
    push_cast
    ring

lemma coeff_rod (a : ι → ZMod n) (f : ZMod n → ℝ) (d : ZMod n) (m : ℕ) :
    coeff (shift a (rod a f m)) d = (gate m (amp a d) : ℂ) * coeff f d := by
  rw [rod_apply, coeff_sub, coeff_drag, gate]
  push_cast
  ring

lemma norm_drag (a : ι → ZMod n) (f : ZMod n → ℝ) (d : ZMod n) (m : ℕ) :
    ‖coeff (drag a f m) d‖ = (1 - amp a d)^m * ‖coeff f d‖ := by
  rw [coeff_drag,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (amp_le _ _)) _)]


end
end Linnik2.Spectral

end

/- HighLimit -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {b δ l T : ℝ}

lemma small_mu_long {p : ℕ} (hp : p.Prime) (ht : 4000000 ≤ T) (hh : 0.001*T ≤ log p) :
    mu p ≤ T⁻¹ := by
  have ht0 : 0 < T := by linarith
  have he : T+1 ≤ (p:ℝ) := by
    calc
      _ ≤ (0.0005*T+1)^2 := by nlinarith
      _ ≤ (exp (0.0005*T))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = exp (0.001*T) := by rw [sq,← exp_add]; congr 1; ring
      _ ≤ _ := (le_log_iff_exp_le (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp hh
  rw [mu_prime hp]
  exact one_div_le_one_div_of_le ht0 (by linarith) |>.trans_eq (one_div _)

theorem Harmonic.earning_wide {C D ε : ℝ} (H : Harmonic C)
    (hb : 0 < b) (hl : 0 ≤ l) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {P : Finset ℕ}, EvenMass P (b*T) (l*T) D →
      (∀ p ∈ P, 0.001*T ≤ log p ∧ log p ≤ (b-δ)*T) →
      δ * (2*l/(b+l)) - ε ≤ earning b δ T (profit P (slope b l / T)) := by
  have ht := lower_limit (δ:=δ) (C:=C) (D:=D) hb hl
  filter_upwards [eventually_ge_atTop 4000000,loss_pos C hd,ht.eventually
    (Ici_mem_nhds (sub_lt_self _ he))] with T hT he₁ he₂
  intro P hP hp
  refine le_trans he₂ (principal H hb.le hd.le (by unfold slope; positivity)
    (by linarith) he₁ hP ?_)
  intro p hm
  have hp' := hP.primes p hm
  exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp'.pos : 0 < (p:ℝ))).mp (hp _ hm).2,
    small_mu_long hp' hT (hp _ hm).1⟩


end
end Linnik2.Skew.Band

end

/- CrownLevel -/
section
/- MassTable -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

/- Logarithmic sizes are in millionths. In the half-interval [0,b/2]
we mark (x,y] and (z,w], with the smooth factor on opposite sides. -/
def a : ℕ := 124990
def b (j : ℕ) : ℕ := 437800 + 500*j
def d (j : ℕ) : ℕ := b j + a
def lo (j : ℕ) : ℕ := 2*d j - 999700
def hi (j : ℕ) : ℕ := min (d j / 2) ((1999300 - 2*d j)/3)
def x (j : ℕ) : ℕ := max 1000 (lo j - a)
def y (j : ℕ) : ℕ := hi j - a
def z (j : ℕ) : ℕ := max (y j) (lo j)
def w (j : ℕ) : ℕ := min (hi j) (b j / 2)
def width (j : ℕ) : ℕ := 2*((y j-x j)+(w j-z j))

def good (j : ℕ) : Prop :=
  1000 ≤ x j ∧ x j < y j ∧ y j ≤ z j ∧ z j < w j ∧ 2*w j ≤ b j ∧
  2*d j ≤ x j + a + 999700 ∧ 2*d j ≤ z j + 999700 ∧
  2*(y j+a) ≤ d j ∧ 2*w j ≤ d j ∧
  2*d j + 3*(y j + a) ≤ 1999300 ∧ 2*d j + 3*w j ≤ 1999300 ∧
  2*d j + 3*(y j+a) ≤ 1999300 ∧ 2*d j + 3*w j ≤ 1999300 ∧
  d j ≤ 624500

theorem row (j : ℕ) (hj : j < 124) : good j := by
  unfold good w z y x hi lo d b a
  omega

def gain (j : ℕ) : ℕ := 1000000 * width j / (b j + width j)

theorem exact_gain : ((List.range 124).map gain).sum = 40275554 := by decide +kernel


end
end Linnik2.Skew.Band.Crown
end

/- MassPrice -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

def size (k : ℕ) : ℝ := (k:ℝ)/1000000
def credit (j : ℕ) : ℝ := 2 * size (width j) / (size (b j) + size (width j))
def level : ℝ := size 437300 + ∑ j ∈ range 124, size 500 * credit j

private lemma table (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp

theorem gain_le (j : ℕ) : (gain j : ℝ)/1000000000 ≤ size 500 * credit j := by
  have hb : 0 < b j := by unfold b; omega
  have hd : (gain j : ℝ) * ((b j:ℝ) + width j) ≤ 1000000*width j := by
    exact_mod_cast Nat.div_mul_le_self (1000000 * width j) (b j + width j)
  unfold credit size
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hd]

theorem level_lower : 0.477575554 ≤ level := by
  have ht : (∑ i ∈ range 124, gain i) = 40275554 := (table gain 124).trans exact_gain
  have hr : (∑ i ∈ range 124, (gain i:ℝ)) = 40275554 := by exact_mod_cast ht
  have hh := sum_le_sum (s:=range 124) fun i _ => gain_le i
  rw [← Finset.sum_div,hr] at hh
  unfold level
  have hs : size 437300 = 0.4373 := by norm_num [size]
  rw [hs]
  linarith only [hh]

/-- Reserve for replacing the limiting model by actual separated profiles. -/
theorem price_bound {A B : ℝ} (hA : 0.12498 ≤ A) (hB : level - 0.00005 ≤ B) :
    (1-B)/A ≤ 4.181 := by
  rw [div_le_iff₀ (by linarith)]
  linarith only [level_lower,hA,hB]


end
end Linnik2.Skew.Band.Crown
end

/- MassZone -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight

/-- The small and large factors, each enlarged by at most ten millionths,
still pass the integer energy tests. -/
theorem admissible {j : ℕ} (hj : j < 124) {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : p+v = size (d j)) (hw : p ≤ v)
    (hl : 2*size (d j) ≤ p + 0.9997) (hs : 2*size (d j)+3*p ≤ 1.9993)
    (hR : (R:ℝ) ≤ (X:ℝ)^(v+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(p+0.00001)) :
    High.Admits X h (R*S) R S := by
  have hc : size (d j) ≤ 0.6245 := by
    have h : d j ≤ 624500 := by unfold d b a; omega
    unfold size
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000000)]
    norm_num
    exact_mod_cast h
  have hx := min_eq_right (add_le_add_left hw (0.00001:ℝ))
  refine High.admissible_lengths hX hh ?_ ?_ (by norm_num) (by norm_num) hR hS ha ?_ ?_ ?_ ?_ ?_
  all_goals linarith

theorem sizes {j : ℕ} (hj : j < 124) {p : ℝ}
    (h : (size (x j)+size a ≤ p ∧ p ≤ size (y j)+size a) ∨
      (size (z j) ≤ p ∧ p ≤ size (w j))) :
    0 ≤ p ∧ p ≤ size (d j)-p ∧ 2*size (d j) ≤ p+0.9997 ∧
      2*size (d j)+3*p ≤ 1.9993 ∧ 2*size (d j)+3*p ≤ 1.9993 := by
  obtain ⟨_,_,_,_,_,hx,hz,hy,hw,sy,sw,ty,tw,_⟩ := row j hj
  have px : (0:ℝ) ≤ x j := Nat.cast_nonneg _
  have pz : (0:ℝ) ≤ z j := Nat.cast_nonneg _
  have pa : (0:ℝ) ≤ a := Nat.cast_nonneg _
  rify at hx hz hy hw sy sw ty tw
  unfold size at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨by linarith only [px,pa,h₁],by linarith only [hy,h₂],by linarith only [hx,h₁],
      by linarith only [sy,h₂],by linarith only [ty,h₂]⟩
  · exact ⟨by linarith only [pz,h₁],by linarith only [hw,h₂],by linarith only [hz,h₁],
      by linarith only [sw,h₂],by linarith only [tw,h₂]⟩


end
end Linnik2.Skew.Band.Crown
end

/- MassSelected -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

def chosen (j : ℕ) (T : ℝ) :=
  mirror (size (b j)*T) (size (x j)*T) (size (y j)*T) ∪
    mirror (size (b j)*T) (size (z j)*T) (size (w j)*T)

lemma size_nonneg (n : ℕ) : 0 ≤ size n := by unfold size; positivity

lemma size_mono : Monotone size := by
  intro i k h
  unfold size
  gcongr

lemma size_width {j : ℕ} (hj : j < 124) :
    size (width j) = 2*((size (y j)-size (x j))+(size (w j)-size (z j))) := by
  obtain ⟨_,h₁,_,h₂,_⟩ := row j hj
  simp only [size,width,Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁.le,Nat.cast_sub h₂.le]
  push_cast
  ring

theorem constraints {j : ℕ} (hj : j < 124) :
    0.001 ≤ size (x j) ∧ size (x j) ≤ size (y j) ∧ size (y j) ≤ size (z j) ∧
    size (z j) ≤ size (w j) ∧ 2*size (w j) ≤ size (b j) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := row j hj
  refine ⟨?_,size_mono h₁.le,size_mono h₂,size_mono h₃.le,?_⟩
  · exact le_trans (by norm_num [size] : (0.001:ℝ) ≤ size 1000) (size_mono h₀)
  · unfold size
    rify at h₄
    linarith

theorem Distribution.chosen_mass {C T : ℝ} (H : Distribution C) (hT : 0 < T)
    {j : ℕ} (hj : j < 124) :
    EvenMass (chosen j T) (size (b j)*T) (size (width j)*T) (12*C) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have hd := mul_le_mul_of_nonneg_right h₄ hT.le
  have hv := mul_le_mul_of_nonneg_right h₃ hT.le
  have hw := mul_le_mul_of_nonneg_right h₂ hT.le
  have hu := mul_le_mul_of_nonneg_right h₁ hT.le
  have f := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hu
    (by linarith : 2*(size (y j)*T) ≤ size (b j)*T)
  have g := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hv
    (by linarith : 2*(size (w j)*T) ≤ size (b j)*T)
  have e := f.union g (mirror_sep hw (by linarith))
  rw [size_width hj,show (12:ℝ)*C = 6*C+6*C by ring, show
    2*((size (y j)-size (x j))+(size (w j)-size (z j)))*T =
      2*(size (y j)*T-size (x j)*T)+2*(size (w j)*T-size (z j)*T) by ring]
  exact e


end
end Linnik2.Skew.Band.Crown
end

/- MassRealized -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

lemma mirror_range {B l r : ℝ} (hr : 2*r ≤ B) {p : ℕ} (hp : p ∈ mirror B l r) :
    l ≤ log p ∧ log p ≤ B-l := by
  rcases mem_union.mp hp with he|he <;>
    obtain ⟨_,a,b⟩ := in_primes.mp he <;> constructor <;> linarith

theorem chosen_size {j : ℕ} (hj : j < 124) {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p ∈ chosen j T) :
    0.001*T ≤ log p ∧ log p ≤ (size (b j) - size 500)*T := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have h := mul_le_mul_of_nonneg_right h₄ hT.le
  have v := mul_le_mul_of_nonneg_right h₃ hT.le
  have hmid := mul_le_mul_of_nonneg_right h₂ hT.le
  have u := mul_le_mul_of_nonneg_right h₁ hT.le
  have m := mul_le_mul_of_nonneg_right h₀ hT.le
  rw [show size 500 = 0.0005 by norm_num [size] ]
  rcases mem_union.mp hp with e|e
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (y j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (w j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]

def bandProfit (j : ℕ) (T : ℝ) :=
  profit (chosen j T) (slope (size (b j)) (size (width j)) / T)

def bandGain (j : ℕ) (T : ℝ) :=
  earning (size (b j)) (size 500) T (bandProfit j T)

theorem band_lower {j : ℕ} (hj : j < 124) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 500 * credit j - ε ≤ bandGain j T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  obtain ⟨D,hD⟩ := distribution_exists
  have hb : 0 < size (b j) := by unfold size b; positivity
  have hs : 0 < size 500 := by norm_num [size]
  have h := Harmonic.earning_wide hC (D:=12*D) hb (size_nonneg (width j)) hs he
  filter_upwards [h,eventually_gt_atTop 0] with T ht hT
  exact ht (Distribution.chosen_mass hD hT hj) (fun _ hp => chosen_size hj hT hp)


end
end Linnik2.Skew.Band.Crown
end

/- MassTotal -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

def baseGain (T : ℝ) := mass (exp (size 437300*T)) / T
def totalGain (T : ℝ) := baseGain T + ∑ j ∈ range 124, bandGain j T

lemma base_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 437300 - ε ≤ baseGain T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  filter_upwards [eventually_ge_atTop (C/ε),eventually_gt_atTop (0:ℝ)] with T h hT
  have hx := hC.err (one_le_exp_iff.mpr (mul_nonneg (size_nonneg 437300) hT.le))
  rw [log_exp] at hx
  rw [baseGain,le_div_iff₀ hT]
  linarith only [(abs_le.mp hx).1,(div_le_iff₀ he).mp h]

theorem total_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, level - ε ≤ totalGain T := by
  have hx : 0 < ε/125 := by positivity
  have hall : ∀ᶠ T : ℝ in atTop, ∀ j ∈ range 124, size 500 * credit j - ε/125 ≤ bandGain j T :=
    (eventually_all_finset _).mpr fun _ hj => band_lower (mem_range.mp hj) hx
  filter_upwards [hall,base_lower hx] with T ht hb
  have hh := sum_le_sum ht
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  push_cast at hh
  unfold level totalGain
  linarith only [hh,hb]

theorem lower_concrete : ∀ᶠ T : ℝ in atTop, 0.47757 ≤ totalGain T := by
  filter_upwards [total_lower (by norm_num : (0:ℝ) < 0.000005554)] with T h
  linarith only [level_lower,h]


end
end Linnik2.Skew.Band.Crown
end

end

/- CrownRows -/
section
/- MassRegion -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def inner (j : ℕ) (t : ℝ) := (size (x j) ≤ t ∧ t ≤ size (y j)) ∨
    (size (z j) ≤ t ∧ t ≤ size (w j))

lemma size_d (j : ℕ) : size (d j) = size (b j) + size a := by
  simp only [d,size,Nat.cast_add,add_div]

lemma top (hj : j < 124) : size (b j) ≤ 0.4993 := by
  have h : b j ≤ 499300 := by unfold b; omega
  exact (size_mono h).trans (by norm_num [size])

lemma inside (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    p.Prime ∧ (inner j (log p/t) ∨ inner j (size (b j)-log p/t)) := by
  rcases mem_union.mp hp with e|e <;> rcases mem_union.mp e with e|e <;>
    obtain ⟨hp,hl,hr⟩ := in_primes.mp e <;> refine ⟨hp,?_⟩
  · exact Or.inl (.inl ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; left
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith
  · exact Or.inl (.inr ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; right
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith

lemma offer_small (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : (size (x j)+size a ≤ l ∧ l ≤ size (y j)+size a) ∨
      (size (z j) ≤ l ∧ l ≤ size (w j))) (hd : l + r = size (d j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001)) :
    High.Admits X h (R*S) R S := by
  obtain ⟨hp,hw,hl,hu,_⟩ := sizes hj hs
  have e := admissible hj hX hh ha hp (show 0 ≤ r by linarith) hd (by linarith) hl hu hS hR
  rw [mul_comm] at e
  exact Or.symm e


end
end Linnik2.Skew.Band.Crown
end

/- MassOffer -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

lemma enlarge (hX : 1 ≤ X) (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    ((R*A:ℕ):ℝ) ≤ (X:ℝ)^(l+size a+0.00001) := by
  rw [Nat.cast_mul,add_right_comm,Real.rpow_add (by positivity)]
  exact mul_le_mul hR hA (by positivity) (by positivity)

lemma offer (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l) (hd : l + r = size (b j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · right
    have e := offer_small hj hX hh ha
      (Or.inl ⟨add_le_add_left hs.1 (size a),add_le_add_left hs.2 (size a)⟩)
      (by rw [size_d]; linarith : l + size a + r = size (d j)) (enlarge hX hR hA) hS
    rw [mul_comm (R*A),← mul_assoc] at e
    exact Or.symm e
  · left
    rw [mul_assoc]
    exact offer_small hj hX hh ha (Or.inr hs)
      (by rw [size_d]; linarith : l + (r + size a) = size (d j)) hR (enlarge hX hS hA)

lemma offer_both (hj : j < 124) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l ∨ inner j (size (b j) - l))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hS : (S:ℝ) ≤ (X:ℝ)^(size (b j) - l + 0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · exact offer hj hX hh ha hs (by ring) hR hS hA
  · exact Or.symm (offer hj hX hh ha hs (by ring) hS hR hA)


end
end Linnik2.Skew.Band.Crown
end

/- MassRounded -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def cutoff (t l : ℝ) := ⌊exp (l*t)⌋₊
def ceiling (t l : ℝ) := cutoff t (l + 0.000005) + 1
def cell (t : ℝ) (p : ℕ) := ⌊200000*(log p/t)⌋₊

theorem cell_close (ht : 0 < t) {p q : ℕ} (e : cell t q = cell t p) :
    log q / t ≤ log p / t + 0.000005 ∧ log p / t ≤ log q / t + 0.000005 := by
  have w (n : ℕ) : (cell t n:ℝ) ≤ 200000*(log n/t) ∧
      200000*(log n/t) < (cell t n:ℝ)+1 := by
    have ha : 0 ≤ log n := log_natCast_nonneg n
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have h := w q
  rw [e] at h
  constructor <;> linarith only [h,w p]

lemma cutoff_le (t l : ℝ) : (cutoff t l:ℝ) ≤ exp (l*t) :=
  Nat.floor_le (exp_pos _).le

lemma cutoff_size (hX : 1 ≤ X) (l : ℝ) :
    (cutoff (log X) l:ℝ) ≤ (X:ℝ)^l := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact cutoff_le _ _

theorem ceiling_bounds (ht : 200000 ≤ t) (hl : 0 ≤ l) :
    2 ≤ ceiling t l ∧ exp ((l+0.000005)*t) < (ceiling t l:ℝ) ∧
      (ceiling t l:ℝ) ≤ exp ((l+0.00001)*t) := by
  have h0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ exp ((l+0.000005)*t) := one_le_exp_iff.mpr (by positivity)
  have hp : 1 ≤ cutoff t (l+0.000005) := Nat.le_floor (by simpa using h1)
  have h2 : 2 ≤ exp (0.000005*t) := by linarith [Real.add_one_le_exp (0.000005*t)]
  refine ⟨Nat.succ_le_succ hp,?_,?_⟩
  · simp only [ceiling,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [ceiling,Nat.cast_add,Nat.cast_one,
      show (l + 0.00001)*t = (l+0.000005)*t + 0.000005*t by ring,exp_add]
    have h := mul_le_mul_of_nonneg_left h2 (exp_pos ((l+0.000005)*t)).le
    linarith [cutoff_le t (l+0.000005)]

lemma ceiling_size (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hl : 0 ≤ l) :
    (ceiling (log X) l:ℝ) ≤ (X:ℝ)^(l+0.00001) := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact (ceiling_bounds ht hl).2.2


end
end Linnik2.Skew.Band.Crown
end

/- MassCell -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

theorem compartment (ht : 200000 ≤ t) {p q : ℕ} (hq : q.Prime) (hp : log p / t ≤ l)
    (e : cell t q = cell t p) :
    q < ceiling t (log p / t) ∧ cutoff t l < q * ceiling t (l - log p / t) := by
  have ht' : 0 < t := by linarith
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨hr,hs⟩ := cell_close ht' e
  rw [div_le_iff₀ ht'] at hr
  rw [←sub_le_iff_le_add,le_div_iff₀ ht'] at hs
  constructor
  · have a := (exp_le_exp.mpr hr).trans_lt (ceiling_bounds ht hp0).2.1
    rw [exp_log hq0] at a
    exact_mod_cast a
  · have b := (ceiling_bounds ht (sub_nonneg.mpr hp)).2.1
    have a : (cutoff t l:ℝ) < (q:ℝ) * (ceiling t (l - log p / t):ℝ) := by
      refine (cutoff_le t l).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left b hq0))
      rw [←exp_log hq0,←exp_add,exp_le_exp]
      linarith
    exact_mod_cast a

theorem short (hj : j < 124) (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    log p / t ≤ size (b j) ∧ log p / t < 1 := by
  have he := (chosen_size hj ht hp).2
  have e : log p / t ≤ size (b j) :=
    (div_le_iff₀ ht).mpr (he.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht.le))
  exact ⟨e,lt_of_le_of_lt (e.trans (top hj)) (by norm_num)⟩

theorem few (hj : j < 124) (ht : 0 < t) :
    ((chosen j t).image (cell t)).card ≤ 200000 := by
  have he : (chosen j t).image (cell t) ⊆ range 200000 := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hp' := (short hj ht hp).2
    have ha : 0 ≤ log p := log_natCast_nonneg p
    rw [mem_range,cell,Nat.floor_lt (by positivity)]
    push_cast
    linarith
  simpa using card_le_card he


end
end Linnik2.Skew.Band.Crown
end

/- MassPieces -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def smoothLength (X : ℕ) := cutoff (log X) (size a)
def upper (j X : ℕ) := cutoff (log X) (size (b j))
def below (j X : ℕ) := cutoff (log X) (size (b j)-size 500)

lemma smooth_low (ht : 200000 ≤ log X) : 2 ≤ smoothLength X := by
  refine Nat.le_floor ?_
  have ha : size a = 0.12499 := by norm_num [size,a]
  rw [ha]
  push_cast
  linarith [add_one_le_exp (0.12499*log X)]

theorem cover (hj : j < 124) (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Pieces X h (smoothLength X) (upper j X) (chosen j (log X)) 200000 := by
  have ht' : 0 < log X := by linarith
  refine ⟨cell (log X),few hj ht',?_⟩
  intro p hp
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have he := (short hj ht' hp).1
  have hq0 := sub_nonneg.mpr he
  obtain ⟨hpr,hi⟩ := inside ht' hp
  obtain ⟨hR,hD⟩ := compartment ht hpr he (rfl : cell (log X) p = _)
  refine ⟨ceiling (log X) (log p/log X),ceiling (log X) (size (b j)-log p/log X),
    offer_both hj hX hh ha hi (ceiling_size hX ht hp0) (ceiling_size hX ht hq0) (cutoff_size hX _),
    (ceiling_bounds ht hp0).1,(ceiling_bounds ht hq0).1,
    hD.trans_le (Nat.mul_le_mul_right _ hR.le),?_,?_⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    have hq' := (inside ht' e).1
    exact mem_Ico.mpr ⟨hq'.pos,(compartment ht hq' he z).1⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    exact (compartment ht (inside ht' e).1 he z).2


end
end Linnik2.Skew.Band.Crown
end

/- MassGap -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def rowWt (X p : ℕ) := mark p / log X

def rowSeries (u : ℝ → ℝ) (j X : ℕ) :=
  sieve (chosen j (log X)) (rowWt X) (below j X) (upper j X) u (smoothLength X)

theorem row_bound (hj : j < 124) (ht : 0 < log X) {p : ℕ} (hp : p ∈ chosen j (log X)) :
    |rowWt X p| ≤ 1 := by
  rw [rowWt,abs_of_nonneg (div_nonneg (mark_nonneg p) ht.le)]
  exact (div_le_div_of_nonneg_right (mark_le (inside ht hp).1) ht.le).trans (short hj ht hp).2.le

lemma bounds (hj : j < 124) (hX : 1 ≤ X) : below j X ≤ upper j X ∧ upper j X ≤ X := by
  have ht : 0 ≤ log X := log_natCast_nonneg _
  constructor
  · exact Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht))
  · have h : (X:ℝ)^size (b j) ≤ X := by
      have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
        ((top hj).trans (by norm_num : (0.4993:ℝ) ≤ 1))
      rwa [Real.rpow_one] at he
    exact Nat.cast_le.mp ((cutoff_size hX _).trans h)

theorem row_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {j T : ℕ} {h : ℤ},
      j < 124 → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (rowSeries u j X) (rowSeries u j X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.glued hu W hw
  refine ⟨(200000:ℕ)*C,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  have ht' : 0 < log X := by linarith
  intro j T h hj hh ha hT hm
  obtain ⟨h₁,h₂⟩ := bounds hj hX
  exact he (cover hj hX ht hh ha) (smooth_low ht) (fun _ hp => (inside ht' hp).1)
    h₁ h₂ hT hm (fun _ hp => row_bound hj ht' hp)


end
end Linnik2.Skew.Band.Crown
end

/- MassInitial -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def firstLength (X : ℕ) := cutoff (log X) (size 437300)
def initial (u : ℝ → ℝ) (X : ℕ) :=
  tagged (pulse (Icc 1 (firstLength X)) (fun _ => 1)) u (smoothLength X)

def sharp (x : ℝ) : ℝ := if x < 1 then 1 else 0

lemma sharp_top (x : ℝ) (h : 1 ≤ x) : sharp x = 0 := by simp [sharp,h.not_gt]
lemma sharp_abs (x : ℝ) : |sharp x| ≤ 1 := by unfold sharp; split <;> norm_num

theorem initial_eq (u : ℝ → ℝ) (hR : 2 ≤ firstLength X+1) :
    initial u X = fun n : ℤ =>
      UnitHeight.mixed sharp u (firstLength X+1) (smoothLength X) n.natAbs := by
  let D := firstLength X
  have hp : Icc 1 D ⊆ Ico 1 (D+1) := fun _ hi =>
    mem_Ico.mpr ⟨(mem_Icc.mp hi).1,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
  have eq (n : ℤ) : GBLin.ShiftDisp.Bsum (pack (D+1) (Icc 1 D) (fun _ => 1)) (D+1) n.natAbs =
      GBLin.ShiftDisp.Bsum sharp (D+1) n.natAbs := by
    unfold GBLin.ShiftDisp.Bsum
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq,h⟩ := mem_Icc.mp hq
    rw [pack_at hR hp hq]
    by_cases e : q ≤ D
    · have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      have l : log q / log (↑(D+1:ℕ)) < 1 := (div_lt_one hh).mpr
        (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_of_le e))
      rw [ite_eq_left (mem_Icc.mpr ⟨hq,e⟩),sharp,ite_eq_left l]
    · have ne : q ∉ Icc 1 D := fun e' => e (mem_Icc.mp e').2
      have h' : q = D+1 := by omega
      have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      rw [ite_eq_right ne,h',div_self hh.ne',sharp_top _ le_rfl]
  funext n
  rw [initial,tagged,UnitHeight.mixed,←eq,pack_sum hR hp]

lemma initial_range (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h ((firstLength X+1)*smoothLength X) (firstLength X+1) (smoothLength X) := by
  have hs : size a = 0.12499 := by norm_num [size,a]
  have he : size 437300 = 0.4373 := by norm_num [size]
  have hl : smoothLength X ≤ firstLength X := Nat.floor_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith : size a ≤ size 437300) (log_natCast_nonneg _)))
  have hr : firstLength X + 1 ≤ ceiling (log X) (size 437300) := Nat.succ_le_succ
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith : size 437300 ≤ size 437300+0.000005) (log_natCast_nonneg _))))
  exact High.lengths hX hh (hl.trans (Nat.le_succ _)) (size_nonneg a) (by norm_num) (by norm_num)
    ((Nat.cast_le.mpr hr).trans (ceiling_size hX ht (size_nonneg 437300)))
    (cutoff_size hX _) ha (by linarith) (by linarith) (by linarith) (by linarith)


end
end Linnik2.Skew.Band.Crown
end

/- MassInitialGap -/
section
namespace Linnik2.Skew.Band.Crown
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

theorem initial_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (initial u X) (initial u X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.raw_shifted sharp u hu.smooth hu.compact
    sharp_top hu.top sharp_abs hu.abs W hw
  refine ⟨C,hC,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  intro T h hh ha hT hm
  have r := initial_range hX ht hh ha
  have hs := smooth_low ht
  have e := he r hs hT (fun d hd => hm d (Icc_subset_Icc le_rfl r.left hd))
  rw [initial_eq u (hs.trans r.short)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
      (by norm_num : (0.999998:ℝ) ≤ 0.999999)) hC.le)
  simpa only [gap,Int.natAbs_natCast] using e


end
end Linnik2.Skew.Band.Crown
end

end

/- CrownEarly -/
section
/- RowWave -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {q X : ℕ} {n : ℤ}

lemma wave_abs_one (hq : Squarefree q) (n : ℤ) : |wave q n| ≤ 1 := by
  rw [wave_factors hq,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p hp
  have he : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold aloc
  split
  · norm_num
  · rw [abs_of_nonneg (by exact div_nonneg zero_le_one (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

lemma wave_free (hq : Squarefree q) (hn : Nat.Coprime q n.natAbs) : wave q n = mu q := by
  rw [wave_factors hq,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,
    ←prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h : ¬ p ∣ n.natAbs := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  simp [aloc,h]

theorem wave_bound (q : ℕ) (n : ℤ) : |wave q n| ≤ mu (q / q.gcd n.natAbs) := by
  by_cases hs : Squarefree q
  · let g := q.gcd n.natAbs
    have he : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h : Squarefree (g*(q/g)) := by rw [he]; exact hs
    have hc := Nat.coprime_of_squarefree_mul h
    obtain ⟨hg,hr⟩ := (Nat.squarefree_mul hc).mp h
    have hw := wave_mul hc
    rw [he] at hw
    rw [hw,Pi.mul_apply,wave_free hr (Nat.coprime_div_gcd_of_squarefree hs),abs_mul,
      abs_of_nonneg (mu_nonneg _)]
    exact mul_le_of_le_one_left (mu_nonneg _) (wave_abs_one hg n)
  · rw [wave_non hs,Pi.zero_apply,abs_zero]
    exact mu_nonneg _


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowPoint -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {X : ℕ} {M : Finset ℕ} {f : ℕ → ℝ} {n : ℤ}

def splitGcd (n q : ℕ) := (q.gcd n,q/q.gcd n)

lemma unsplit (n q : ℕ) : (splitGcd n q).1 * (splitGcd n q).2 = q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma split_inj (n : ℕ) : Function.Injective (splitGcd n) :=
  Function.LeftInverse.injective (g:=fun a : ℕ × ℕ => a.1*a.2) (unsplit n)

theorem pulse_abs (hs : M ⊆ Icc 1 X) (hf : ∀ q ∈ M, |f q| ≤ 1) (hn : n ≠ 0) :
    |pulse M f n| ≤ n.natAbs.divisors.card * mass X := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ n.natAbs.divisors ×ˢ Icc 1 X, mu x.2 := by
      refine sum_le_sum_of_injOn (splitGcd n.natAbs) (split_inj n.natAbs).injOn ?_ ?_
        (fun _ _ _ => mu_nonneg _)
      · intro _ he
        obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨h,h'⟩ := mem_Icc.mp (hs hq)
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right _ _,Int.natAbs_ne_zero.mpr hn⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h),
            (Nat.div_le_self _ _).trans h'⟩⟩
      · intro q hq
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf q hq)).trans (wave_bound q n)
    _ = _ := by simp [sum_product,mass]

lemma full_B {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (hn : n ≠ 0) (X : ℕ) :
    |Bsum u X n.natAbs| ≤ n.natAbs.divisors.card * mass X := by
  have he : Bsum u X n.natAbs =
      pulse (Icc 1 X) (fun d => u (log d / log X)) n := by
    unfold Bsum pulse wave
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact pulse_abs (Subset.refl _) (fun _ _ => hu _) hn


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowTally -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X d : ℕ}

theorem score_le {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hd : 0 < d) :
    score P d ≤ log d := by
  have h : P.filter (· ∣ d) ⊆ d.primeFactors := by
    intro p e
    obtain ⟨he,hm⟩ := mem_filter.mp e
    exact Nat.mem_primeFactors.mpr ⟨hp p he,hm,hd.ne'⟩
  have he := Nat.le_of_dvd hd d.prod_primeFactors_dvd
  rw [score,←sum_filter]
  calc
    _ ≤ ∑ p ∈ P.filter (· ∣ d), log p :=
      sum_le_sum fun p e => mark_le (hp p (mem_filter.mp e).1)
    _ ≤ ∑ p ∈ d.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg h (fun p _ _ => log_natCast_nonneg p)
    _ = log (↑(∏ p ∈ d.primeFactors, p : ℕ)) := by
      rw [Nat.cast_prod,log_prod (fun p e => Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors e).ne_zero)]
    _ ≤ _ := log_le_log (by exact_mod_cast prod_pos fun p e =>
      (Nat.prime_of_mem_primeFactors e).pos) (Nat.cast_le.mpr he)

theorem tally_abs (hj : j < 124) (ht : 0 < log X) (hd : d ∈ Ioc (below j X) (upper j X)) :
    |tally (chosen j (log X)) (rowWt X) d| ≤ 1 := by
  have hx : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at ht)
  have hp (p) (e : p ∈ chosen j (log X)) := (inside ht e).1
  have h : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  have he : tally (chosen j (log X)) (rowWt X) d = score (chosen j (log X)) d / log X := by
    simp only [tally,score,rowWt,sum_div]
    exact sum_congr rfl fun p _ => by split <;> simp
  rw [he,abs_of_nonneg (div_nonneg (score_nonneg _ _) ht.le),div_le_one ht]
  exact (score_le hp h).trans
    (log_le_log (by positivity) (Nat.cast_le.mpr ((mem_Ioc.mp hd).2.trans (bounds hj hx).2)))


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowPaired -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def limit (X : ℕ) := ceiling (log X) 0.4993

def normalize (X : ℕ) (F : ℤ → ℝ) (n : ℤ) := F n / log X

def Controlled (R : ℕ) (F : ℤ → ℝ) : Prop :=
  ∃ (M : Finset ℕ) (f : ℕ → ℝ), M ⊆ Ico 1 R ∧ (∀ q ∈ M, |f q| ≤ 1) ∧ pulse M f = F

def Paired (X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ F G, Controlled (limit X) F ∧ Controlled (smoothLength X) G ∧
    normalize X (F*G) = V

lemma smooth_ok (hu : Shape u) (ht : 200000 ≤ log X) :
    Controlled (smoothLength X) (fun n => Bsum u (smoothLength X) n.natAbs) := by
  let R := smoothLength X
  refine ⟨Ico 1 R,fun q => u (log q / log R),Subset.refl _,fun _ _ => hu.abs _,?_⟩
  funext n
  have hr : 2 ≤ R := smooth_low ht
  have hR : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hm : Ico 1 R ⊆ Icc 1 R := Ico_subset_Icc_self
  change pulse (Ico 1 R) (fun q => u (log q / log R)) n = Bsum u R n.natAbs
  unfold Bsum pulse
  symm
  refine Eq.trans (sum_subset hm ?_).symm ?_
  · intro q hq hn
    have he : q = R := by rw [mem_Icc] at hq; rw [mem_Ico] at hn; omega
    rw [he,div_self (log_pos hR).ne',hu.top _ le_rfl,mul_zero,zero_div]
  · exact sum_congr rfl fun _ _ => by unfold wave; ring

lemma upper_lt (hj : j < 124) (ht : 200000 ≤ log X) : upper j X < limit X := by
  have h0 : 0 ≤ log X := log_natCast_nonneg _
  have he : (upper j X:ℝ) < (limit X:ℝ) := by
    refine (cutoff_le _ _).trans_lt (lt_of_le_of_lt ?_
      (ceiling_bounds ht (by norm_num : (0:ℝ) ≤ 0.4993)).2.1)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [top hj]) h0)
  exact_mod_cast he

theorem row_paired (hu : Shape u) (hj : j < 124) (ht : 200000 ≤ log X) :
    Paired X (normalize X (rowSeries u j X)) := by
  refine ⟨marked (chosen j (log X)) (rowWt X) (below j X) (upper j X),_,
    ⟨_,_,?_,fun _ h => tally_abs hj (by linarith) h,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d h
  rw [mem_Ioc] at h
  exact mem_Ico.mpr ⟨by omega,h.2.trans_lt (upper_lt hj ht)⟩


end
end Linnik2.Skew.Band.Crown.Mean
end

/- RowLevel -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def length (X : ℕ) := limit X * smoothLength X

theorem initial_paired (hu : Shape u) (ht : 200000 ≤ log X) :
    Paired X (normalize X (initial u X)) := by
  have h : firstLength X ≤ upper 0 X :=
    Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (size_mono (by decide : 437300 ≤ b 0)) (log_natCast_nonneg _)))
  refine ⟨pulse (Icc 1 (firstLength X)) (fun _ => 1),_,
    ⟨_,_,?_,fun _ _ => by simp,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d hd
  rw [mem_Icc] at hd
  exact mem_Ico.mpr ⟨hd.1,(hd.2.trans h).trans_lt (upper_lt (by decide : 0 < 124) ht)⟩

structure Large (X : ℕ) : Prop where
  pos : 1 ≤ X
  log : 200000 ≤ Real.log X
  lower : 2 ≤ limit X
  level : (length X:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)

theorem large : ∀ᶠ X : ℕ in atTop, Large X := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X hx ht
  change 200000 ≤ Real.log X at ht
  have h : 0 ≤ (0.4993:ℝ) := by norm_num
  refine ⟨hx,ht,(ceiling_bounds ht h).1,?_⟩
  have hy : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  rw [length,Nat.cast_mul]
  refine (mul_le_mul (ceiling_size hx ht h) (cutoff_size hx (size a)) (by positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num [size,a])

theorem Large.length_le (H : Large X) : length X ≤ X :=
  Nat.cast_le.mp (H.level.trans (Real.rpow_le_self_of_one_le
    (by exact_mod_cast H.pos : (1:ℝ) ≤ X) (by norm_num)))

theorem Large.lengths (H : Large X) :
    2 ≤ smoothLength X ∧ limit X ≤ length X ∧ smoothLength X ≤ length X := by
  have hs := smooth_low H.log
  have hl := H.lower
  exact ⟨hs,Nat.le_mul_of_pos_right _ (by omega),Nat.le_mul_of_pos_left _ (by omega)⟩


end
end Linnik2.Skew.Band.Crown.Mean
end

end

/- CrownCost -/
section
/- GramChi -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma clean_chi (h : Squarefree q) (n : ℤ) : wave q n = Ram.chi q.primeFactors n := by
  rw [wave_factors h,Ram.chi]
  refine prod_congr rfl fun p hp => ?_
  simp only [Ram.c_val (Nat.prime_of_mem_primeFactors hp),aloc,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd]

lemma good_pf (q : ℕ) : Ram.Good q.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

lemma tau_pf (h : Squarefree q) : (2:ℝ)^q.primeFactors.card ≤ tau q := by
  have hs : q.primeFactors.powerset.image Ram.mass ⊆ q.divisors := by
    intro p hp
    obtain ⟨v,e,rfl⟩ := mem_image.mp hp
    exact Nat.mem_divisors.mpr ⟨(Ram.mass_dvd (mem_powerset.mp e)).trans
      (Nat.prod_primeFactors_dvd _),h.ne_zero⟩
  have hi : Set.InjOn Ram.mass q.primeFactors.powerset :=
    fun _ he _ hf => Ram.good_inj ((good_pf q).sub (mem_powerset.mp he))
      ((good_pf q).sub (mem_powerset.mp hf))
  have ht := card_le_card hs
  rw [card_image_of_injOn hi,card_powerset] at ht
  unfold tau
  exact_mod_cast ht

lemma cross_good (ha : Ram.Good A) (hb : Ram.Good B) : Ram.Good (A∪B) :=
  fun _ hp => (mem_union.mp hp).elim (ha _) (hb _)

lemma cross_cap (ha : Ram.Good A) (x : ℤ) :
    |Ram.chi A x * Ram.chi B x| ≤ |Ram.chi (A∪B) x| := by
  simp only [Ram.chi]
  rw [←prod_union_inter,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Ram.chi_cap (ha.sub inter_subset_left) x)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramPair -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma cycle_uv (A B : Finset ℕ) :
    Ram.Cycle (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) :=
  ((Ram.chi_cycle A).extend (Ram.mass_dvd subset_union_left)).mul
    ((Ram.chi_cycle B).extend (Ram.mass_dvd subset_union_right))

lemma cross_uv (ha : Ram.Good A) (hb : Ram.Good B) :
    Ram.avg (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) =
      if A = B then Ram.wt 0 A else 0 := by
  have : NeZero (Ram.mass A*Ram.mass B) := ⟨(Nat.mul_pos ha.pos hb.pos).ne'⟩
  have h : Ram.mass (A∪B) ∣ Ram.mass A * Ram.mass B := by
    rw [Ram.mass,Ram.mass,Ram.mass,←prod_union_inter]
    exact dvd_mul_right _ _
  rw [←Ram.avg_dvd (cross_good ha hb).pos (cycle_uv A B) h,←Ram.cross ha hb 0]
  have he (i : ℤ) : Ram.chi B ((0:ℕ)-i) = Ram.chi B i := by
    simp only [Nat.cast_zero,zero_sub,Ram.chi]
    exact prod_congr rfl (fun _ e => Ram.c_sign (hb _ e) _)
  simp only [he]

theorem interval_uv (ha : Ram.Good A) (hb : Ram.Good B) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, Ram.chi A (w+i) * Ram.chi B (w+i)) -
      X * (if A = B then Ram.wt 0 A else 0)| ≤ 2 * 2^A.card * (2:ℝ)^B.card := by
  have hp := (cross_good ha hb).pos
  have : NeZero (Ram.mass (A∪B)) := ⟨hp.ne'⟩
  have h := Ram.interval_error (cycle_uv A B) X w
  rw [cross_uv ha hb] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Ram.avg_mono _
    (fun x => cross_cap (B:=B) ha x)) (by positivity)).trans ?_)
  rw [Ram.chi_abs (cross_good ha hb),mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))
    (by norm_num)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramInterval -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma ram_zero (hq : Squarefree q) : Ram.wt 0 q.primeFactors = mu q := by
  rw [Ram.wt,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,←prod_inv_distrib]
  simp only [Ram.factor,dvd_zero,↓reduceIte,one_div]

lemma factors_eq (hq : Squarefree q) (hr : Squarefree r) :
    q.primeFactors = r.primeFactors ↔ q = r := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [←Nat.prod_primeFactors_of_squarefree hq,h,Nat.prod_primeFactors_of_squarefree hr]

lemma raw_gram (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, wave q (w+i) * wave r (w+i)) -
      X * (if q=r then mu q else 0)| ≤ 2 * tau q * tau r := by
  have h := tau_nonneg q
  have h' := tau_nonneg r
  by_cases hq : Squarefree q
  · by_cases hr : Squarefree r
    · have e := interval_uv (good_pf q) (good_pf r) X w
      rw [ram_zero hq] at e
      simp only [factors_eq hq hr] at e
      simp only [clean_chi hq,clean_chi hr]
      exact e.trans (mul_le_mul (mul_le_mul_of_nonneg_left (tau_pf hq) zero_le_two)
        (tau_pf hr) (by positivity) (by positivity))
    have ne : q ≠ r := by rintro rfl; exact hr hq
    simp only [wave_non hr,ne,Pi.zero_apply,mul_zero,sum_const_zero,↓reduceIte,sub_zero,abs_zero]
    positivity
  simp only [wave_non hq,Pi.zero_apply,zero_mul,sum_const_zero,mu,ite_eq_right hq,ite_self,
    mul_zero,sub_zero,abs_zero]
  positivity

lemma term_gram (f : ℕ → ℝ) (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, f q * wave q (w+i) * (f r * wave r (w+i))) -
      (if q=r then X * (mu q * f q ^ 2) else 0)| ≤
      2 * (|f q| * tau q) * (|f r| * tau r) := by
  simp_rw [mul_mul_mul_comm (f q) _ (f r),←mul_sum]
  have e : (if q=r then X * (mu q * f q ^ 2) else 0) =
      f q * f r * (X * (if q=r then mu q else 0)) := by
    split
    · rename_i hh; rw [hh];ring
    · ring
  rw [e,←mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (raw_gram q r X w) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramPulse -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg moment)
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def worth (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q
def gram (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q^2

lemma pulse_gram (A : Finset ℕ) (f : ℕ → ℝ) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (∑ q ∈ A, |f q| * tau q)^2 := by
  have e (q) (hq : q ∈ A) :
      X * (mu q * f q ^ 2) = ∑ r ∈ A, if q=r then X * (mu q * f q ^ 2) else 0 := by
    simp [hq]
  rw [gram,mul_sum,sum_congr rfl e]
  simp only [pulse,sq (∑ _ ∈ _, _),sum_mul_sum]
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun r _ => (term_gram f q r X w).trans_eq (mul_assoc _ _ _)

theorem pulse_calc {C : ℝ} (hs : A ⊆ Icc 1 R) (hc : 0 ≤ C) (hf : ∀ q ∈ A, |f q| ≤ C)
    (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (C*(R*(1+log R)^2))^2 := by
  refine (pulse_gram _ _ _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (tau_nonneg _))) ?_ 2) zero_le_two)
  calc
    _ ≤ ∑ q ∈ A, C * tau q := sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (hf q h) (tau_nonneg q)
    _ ≤ ∑ q ∈ Icc 1 R, C * tau q :=
      sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => mul_nonneg hc (tau_nonneg q))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (by simpa using moment R 1) hc


end
end Linnik2.Skew.Band.Crown.Mean
end

/- GramTiny -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def rounding (C : ℝ) (R : ℕ) := 2 * (C*((R:ℝ)*(1+log R)^2))^2

lemma log_small : ∀ᶠ X : ℕ in atTop, (log X)^4 ≤ (X:ℝ)^(0.0001:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.0001)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hh.eventually_lt_const zero_lt_one] with X hx h
  simp only [Function.comp_apply, Real.rpow_natCast] at h
  exact ((div_lt_one (by positivity)).mp h).le

theorem tiny (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, rounding C (limit X) ≤ ε * X := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00128)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,log_small,h.eventually_ge_atTop (32*C^2/ε)] with X H hl hm
  have hp : 0 < (X:ℝ) := by exact_mod_cast H.pos
  have hr : 0 < (limit X:ℝ) := by exact_mod_cast (by have := H.lower;omega : 0 < limit X)
  have ha := log_le_log hr (Nat.cast_le.mpr (H.lengths.2.1.trans H.length_le))
  have hh : (1+log (limit X))^4 ≤ 16 * (log X)^4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
      (by linarith [H.log] : 1+log (limit X) ≤ 2*log X) 4).trans_eq (by ring)
  have hb : (limit X:ℝ) ≤ (X:ℝ)^(0.49931:ℝ) := by
    rw [show (0.49931:ℝ) = 0.4993 + 0.00001 by norm_num]
    exact ceiling_size H.pos H.log (by norm_num)
  have hc : 32*C^2 ≤ ε * (X:ℝ)^(0.00128:ℝ) := by
    rw [mul_comm ε];exact (div_le_iff₀ he).mp hm
  calc
    _ = 2*C^2*(limit X:ℝ)^2*(1+log (limit X))^4 := by unfold rounding;ring
    _ ≤ 2*C^2*((X:ℝ)^(0.49931:ℝ))^2*(16*(X:ℝ)^(0.0001:ℝ)) := by
      apply mul_le_mul _ (hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)
        (by positivity)
      gcongr
    _ = 32*C^2*((X:ℝ)^(0.99872:ℝ)) := by
      rw [← rpow_mul_natCast hp.le,show (0.99872:ℝ) = 0.49931*((2:ℕ):ℝ)+0.0001 by norm_num,
        rpow_add hp]
      ring
    _ ≤ ε * (X:ℝ)^(0.00128:ℝ) * (X:ℝ)^(0.99872:ℝ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hp,show (0.00128:ℝ)+0.99872 = 1 by norm_num,rpow_one]


end
end Linnik2.Skew.Band.Crown.Mean
end

end
