import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U16
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger017 for the common LinnikFiveUnconditional environment.

/- RailOffsets -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {U : Type*} [Fintype U] {A : J → ZMod X} {P : U → ZMod X}
variable {c : ℝ} {e Ω : ZMod X → ℝ}

lemma up_nat (W N b : ℕ) [NeZero N] : up W (b : ZMod N) = ↑(W*b) := by
  simpa only [up,zero_add,embed,ZMod.val_zero,mul_zero,Nat.cast_zero] using
    embed_add W 0 (0 : ZMod N) b

lemma up_sub (W : ℕ) (x y : ZMod N) : up W (x-y) = up W x - up W y := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [up,sub_add_cancel] using up_add W 0 (x-y) y

def drift (n N : ℕ) (ℓ : Fin k → ℕ) (t : WordSpace (seats n N) k) : Dom n N :=
  ↑(Mixed.value n.factorial ℓ t)

lemma drift_eq (hℓ : Side n ℓ) (t : WordSpace (seats n N) k) :
    drift n N ℓ t = up (wheel n.factorial) (leaps n.factorial N ℓ t) + ↑(∑ i, ℓ i) := by
  rw [drift,←step_eq n.factorial (hℓ.even ()),leaps,up_nat,Nat.cast_add]

lemma drift_delta (hℓ : Side n ℓ) (z : PairSlot n N k) :
    drift n N ℓ z.2 - drift n N ℓ z.1 = up (wheel n.factorial) (moving n ℓ z) := by
  rw [drift_eq hℓ,drift_eq hℓ,moving,spacing,up_sub]
  abel

def offsetWeight (n N : ℕ) [NeZero N] (ℓ : Fin k → ℕ) (x : Dom n N) :=
  omegaW (N:=N) n.factorial (x-(↑(∑ i, ℓ i) : Dom n N))

lemma offset_mean (ℓ : Fin k → ℕ) : (𝔼 x, offsetWeight n N ℓ x) = 1 := by
  refine (Fintype.expect_equiv (Equiv.subRight (↑(∑ i, ℓ i) : Dom n N)) _
    (omegaW (N:=N) n.factorial) (fun x => rfl)).trans ?_
  exact wheel_mean (Nat.factorial_pos n)

lemma offset_support (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ)
    (x : Dom n N) (t : WordSpace (seats n N) k) :
    (Z-omegaW (N:=N) n.factorial) (x-drift n N ℓ t) * offsetWeight n N ℓ x =
    (Z-omegaW (N:=N) n.factorial) (x-drift n N ℓ t) * residueMass n.factorial := by
  have h : offsetWeight n N ℓ x = omegaW (N:=N) n.factorial (x-drift n N ℓ t) := by
    rw [←omega_up (leaps n.factorial N ℓ t) (x-drift n N ℓ t),drift_eq hℓ,offsetWeight]
    congr 1
    abel
  rw [h,Pi.sub_apply,sub_mul,hz,sub_mul]
  congr 1
  simp only [omegaW,lift,scale]
  split <;> simp


end
end Linnik2.Cubes.Full.Half

end

/- RailTwist -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {U : Type*} [Fintype U] {A : J → ZMod X} {P : U → ZMod X}
variable {c : ℝ} {e Ω : ZMod X → ℝ}

abbrev RangeX (n N d : ℕ) := Fin (span d (wheel n.factorial*N))
variable {u : RangeX n N d → Dom n N → ℝ}

omit [DecidableEq I] in
theorem PanelPass.drift_sq [NeZero (span d (wheel n.factorial*N))]
    (hp : PanelPass (Bool × I) n N d k h ℓ Z ε)
    (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ)
    (hf : Stacked I d h k n 1 F) (hu : ∀ j x, |u j x| ≤ 1) :
    (along (Z-omegaW (N:=N) n.factorial) (ray _ d h) F
      (fun j => shift (drift n N ℓ) (u j)))^2 ≤ ε := by
  have ht := along_sq (ray _ d h) (drift n N ℓ) (zero_lt_one.trans_le (residue_ge _))
    (fun _ => scale_nn _ _) (offset_mean ℓ) (offset_support hz hℓ) F hu
  obtain ⟨ρ,hρ,hρ'⟩ := hp
  refine ht.trans ((expect_le_expect fun z _ => ?_).trans hρ.2)
  rw [drift_delta hℓ]
  have hs := hf.times (hf.move (up (wheel n.factorial) (moving n ℓ z)))
  rw [one_mul] at hs
  exact (le_abs_self _).trans (hρ' z _ hs)

lemma pull_mask (hℓ : Side n ℓ) (hv : Invariant (wheel n.factorial) G)
    (x : Dom n N) (t : WordSpace (seats n N) k) :
    G (x+drift n N ℓ t-(↑(∑ i, ℓ i) : Dom n N)) = G x := by
  rw [drift_eq hℓ,←add_assoc,add_sub_cancel_right]
  simp only [up,embed,zero_add,Nat.cast_mul]
  exact hv _ _

omit [DecidableEq I] in
theorem PanelPass.small [NeZero (span d (wheel n.factorial*N))]
    (hp : PanelPass (Bool × I) n N d k h ℓ Z (ε^2))
    (he : 0 < ε) (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ)
    (hf : Stacked I d h k n 1 F) (hu : ∀ j x, |u j x| ≤ 1)
    {v : RangeX n N d → Dom n N → ℝ} (hv : ∀ j, v j ∈ Cube (Dom n N) 1)
    (hi : ∀ j, Invariant (wheel n.factorial) (v j)) :
    |along (Z-omegaW (N:=N) n.factorial) (ray _ d h) F
      (fun j => v j * shift (drift n N ℓ) (u j))| ≤ ε := by
  let g (j : RangeX n N d) (x : Dom n N) := v j (x-(↑(∑ i, ℓ i) : Dom n N))*u j x
  have hg (j) (x) : |g j x| ≤ 1 := by
    rw [show g j x = _ from rfl,abs_mul]
    exact (mul_le_mul_of_nonneg_right (cube.mp (hv j) _) (abs_nonneg _)).trans
      ((one_mul _).le.trans (hu j x))
  have heq : (fun j => v j * shift (drift n N ℓ) (u j)) =
      (fun j => shift (drift n N ℓ) (g j)) := by
    funext j x
    simp only [Pi.mul_apply,shift_at,g,pull_mask hℓ (hi j),mul_expect]
  rw [heq]
  exact (sq_le_sq₀ (abs_nonneg _) he.le).mp (by rw [sq_abs]; exact hp.drift_sq hz hℓ hf hg)


end
end Linnik2.Cubes.Full.Half

end

/- RailBatch -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {U : Type*} [Fintype U] {A : J → ZMod X} {P : U → ZMod X}
variable {c : ℝ} {e Ω : ZMod X → ℝ}

variable {u : RangeX n N d → Dom n N → ℝ}
variable {ψ : RangeX n N d → Dom n N → ℝ}

omit [DecidableEq I] in
lemma Stacked.bound [NeZero (span d X)] (hf : Stacked I d h k n 1 f) :
    f ∈ Cube (ZMod X) 1 := by
  obtain ⟨u,hu,v,hv,_,rfl⟩ := hf
  simpa only [one_mul] using cube_mult hv
    (weave_bound (b:=d) (k:=k) (fun _ _ => h) hu)

lemma along_average [NeZero X] (e : ZMod X → ℝ) (A : J → ZMod X)
    (f : ZMod X → ℝ) (v : J → ZMod X → ℝ) (u : U → J → ZMod X → ℝ) :
    along e A f (fun j x => v j x*(𝔼 i, u i j x)) =
      (𝔼 i, along e A f (fun j => v j * u i j)) := by
  simp only [along,mul_expect,Pi.mul_apply]
  symm
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_comm _ _ _

omit [DecidableEq I] in
lemma split_along [NeZero b] [NeZero (span d (wheel n.factorial*N))]
    (hp : ∀ ℓ : Fin k → ℕ, Side n ℓ → PanelPass (Bool × I) n N d k h ℓ Z (ε^2))
    (he : 0 < ε) (hz : NeutralOn n.factorial Z)
    (hf : Stacked I d h k n 1 F) (hu : ∀ j x, |u j x| ≤ 1)
    (hv : ∀ j, ψ j ∈ Cube (Dom n N) 1) (hi : ∀ j, Invariant (wheel n.factorial) (ψ j))
    (hd : 0 < d) (hb : d*b=n.factorial) (hq : 0 < q) (hn : q ≤ n) :
    |along (Z-omegaW (N:=N) n.factorial) (ray _ d h) F
      (fun j => ψ j * probeList (seats n N*b) d (fun _ : Fin k => q) (u j))| ≤ ε := by
  let a := multiLabels (b:=b) (m:=k) d (fun _ => q)
  have ht (j) : probeList (seats n N*b) d (fun _ : Fin k => q) (u j) =
      fun x => 𝔼 i : WordSpace b k, shift (drift n N (a i)) (u j) x := by
    funext x
    rw [split_multi,hb]
    rfl
  simp only [ht]
  change |along _ _ _ (fun j x => ψ j x*(𝔼 i, shift (drift n N (a i)) (u j) x))| ≤ ε
  rw [along_average]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  have hi' := side_single hd hb hq hn i
  exact (hp _ hi').small he hz hi' hf hu hv hi


end
end Linnik2.Cubes.Full.Half

end

/- RailLength -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {U : Type*} [Fintype U] {A : J → ZMod X} {P : U → ZMod X}
variable {c : ℝ} {e Ω : ZMod X → ℝ}

variable {u : RangeX n N d → Dom n N → ℝ}
variable {ψ : RangeX n N d → Dom n N → ℝ}

lemma along_price [NeZero X] [Nonempty J] (A : J → ZMod X) (hm : Model.mass e ≤ D)
    (hf : f ∈ Cube (ZMod X) 1) {u w v : J → ZMod X → ℝ}
    (hv : ∀ j, v j ∈ Cube (ZMod X) 1) (hu : ∀ j x, |u j x-w j x| ≤ ε) :
    |along e A f (fun j => v j * u j)| ≤ |along e A f (fun j => v j * w j)| + D*ε := by
  let test (g : J → ZMod X → ℝ) (x : ZMod X) := 𝔼 j, f (x+A j) * (v j x * g j x)
  have ht (g) : along e A f (fun j => v j * g j) = 𝔼 x, e x * test g x := by
    rw [along,expect_comm]
    simp only [test,mul_expect,Pi.mul_apply,mul_assoc]
  rw [ht,ht]
  apply price_sup hm
  intro x
  dsimp only [test]
  rw [←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro j _
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (cube.mp hf _)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hv j) _)).trans (hu j x))

namespace Setting
variable {i : ℕ}

theorem along_compare [Nonempty I] (hi : Serves (Option Unit) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Bool × I)) < k)
    (hk' : 2*exponent (Vertex (Option (Bool × Bool × I))) < k)
    (ht : 2*exponent (Vertex (Option Unit)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ F : Dom n N → ℝ, Stacked I d h k n 1 F →
    ∀ q : ℕ, 0 < q → q ≤ n →
    ∀ u : RangeX n N d → Dom n N → ℝ, (∀ j x, |u j x| ≤ 1) →
    ∀ ψ : RangeX n N d → Dom n N → ℝ, (∀ j, ψ j ∈ Cube (Dom n N) 1) →
    (∀ j, Invariant (wheel n.factorial) (ψ j)) →
      |along (p.narrow i n N-omegaW n.factorial) (ray _ d h) F
        (fun j => ψ j * strideTest _ d k q (u j))| ≤ ε := by
  have h₀ := half_pos he
  filter_upwards [pair_pass hi hd hh hk hk' ht (pow_pos h₀ 2),hi.mass_bound,
    eventually_ge_atTop d] with n hn hm hl
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd hl
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos n : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  have hx := close_strides k hd hb' (show 0 < ε/6 by positivity)
  rw [←hb] at hx
  filter_upwards [hn,hm,(dilation (wheel_pos (Nat.factorial_pos n))).eventually hx] with N hN hM hX
  intro _ F hf q hq hq' u hu ψ hv hv'
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  have hz : NeutralOn n.factorial (p.narrow i n N) := neutral_rebase _
  have h₁ := split_along hN h₀ hz hf hu hv hv' hd hb.symm hq hq'
  have h₂ := along_price (ray _ d h) hM hf.bound hv (fun j => hX.2.2 q (u j) (hu j))
  exact h₂.trans ((add_le_add h₁ le_rfl).trans_eq (by ring))

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- RungExpand -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


abbrev Ends (I : Type*) [Fintype I] [DecidableEq I] := Bool × Vertex I

def branch (N : ℕ) (A : I → WordSpace M m → ℕ) (b : Bool → ℕ)
    (t v : I → WordSpace M m) (e : Ends I) : ZMod N :=
  b e.1 + vertex (shifts N A) t v e.2

def gap (N : ℕ) (b : Bool → ℕ) : ZMod N := (b true : ZMod N) - b false

lemma branch_expand (A : I → WordSpace M m → ℕ) (b : Bool → ℕ) (Z : ZMod N → ℝ) :
    volume (shifts N A) (germ (Z-1) (gap N b)) =
    𝔼 v, 𝔼 t, centered (branch N A b t v) Z := by
  unfold GridCS.volume Sieve.centered
  rw [expect_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun t _ => ?_
  apply Fintype.expect_equiv (Equiv.addRight (b true : ZMod N))
  intro x
  rw [Fintype.prod_prod_type,Fintype.prod_bool,←prod_mul_distrib]
  rw [corners,←prod_attach]
  refine prod_congr rfl fun e _ => ?_
  simp only [germ,branch,vertex,Pi.sub_apply,Pi.one_apply,Equiv.coe_addRight,gap]
  congr 3 <;> abel

def FitsBoth (N : ℕ) (A : I → WordSpace M m → ℕ) (b : Bool → ℕ) :=
  ∀ j (t : I → WordSpace M m), b j + ∑ i, A i (t i) < N

omit [NeZero N] in
lemma branch_val (h : FitsBoth N A b) (t v : I → WordSpace M m) (e : Ends I) :
    (branch N A b t v e).val = b e.1 + ∑ i, A i (mix e.2.val t v i) := by
  unfold branch vertex shifts offset
  rw [←Nat.cast_sum,←Nat.cast_add,ZMod.val_natCast_of_lt (h _ _)]


end
end Linnik2.Cubes.Words

end

/- RungLimb -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


variable (z v : I → WordSpace M m) (k : Ends I → Bool)

def spanGap (N : ℕ) (A : I → WordSpace M m → ℕ) (b : Bool → ℕ) (v z : I → WordSpace M m)
    (k : Ends I → Bool) := Sieve.Shell.diff (branch N A b z v) k

omit [NeZero N] in
lemma Frame.joint_axis (h : Frame S B N A) (h' : FitsBoth N A b) (p : Ends I) (i : I) :
    ∃ c : ℤ, ∀ l, shiftVal (branch N A b (update z i l) v) k p =
      c + if i ∈ p.2.val then 0 else (A i l:ℤ) := by
  obtain ⟨c,hc⟩ := Frame.axis_at z v (fun _ => k p) h p.2 i
  refine ⟨(↑(b p.1):ℤ)+c,fun l => ?_⟩
  rw [add_assoc,←hc,shiftVal,shiftVal,branch_val h',h.value,Nat.cast_add]
  abel

lemma Frame.limb (h : Frame S B N A) (h' : FitsBoth N A b) {p q : Ends I} (e : p ≠ q)
    {i : I} (hi : ¬(i ∈ p.2.val ↔ i ∈ q.2.val)) :
    ∃ (w r : ℤ) (a : Fin m → ℕ), Mixed.Site B S.support
      (fun l => spanGap N A b v (update z i l) k (p,q)) w r a := by
  have size (l : WordSpace M m) :
      (spanGap N A b v (update z i l) k (p,q)).natAbs ≤ 2^(M^2) :=
    (diff_bound _ _ _).trans h.room
  obtain ⟨c,hc⟩ := Frame.joint_axis z v k h h' p i
  obtain ⟨d,hd⟩ := Frame.joint_axis z v k h h' q i
  obtain ⟨w,b,a,h₀,u,r⟩ := h.axis i
  push Not at hi
  rcases hi with ⟨f,g⟩|⟨f,g⟩
  · refine ⟨-w,w*(d-c)+b,a,h₀,u,?_,size⟩
    intro l
    simp only [spanGap,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
    linear_combination r l
  refine ⟨w,w*(c-d)+b,a,h₀,u,?_,size⟩
  intro l
  simp only [spanGap,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
  linear_combination r l


end
end Linnik2.Cubes.Words

end

/- RungFlag -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


def bumpGap (N : ℕ) (b : Bool → ℕ) (i j u v : Bool) : ℤ :=
  ((if u then -(N:ℤ) else 0)+↑(b i)) - ((if v then -(N:ℤ) else 0)+↑(b j))

def RegularGap (N : ℕ) (P : Finset ℕ) (b : Bool → ℕ) (D : ℕ) (ε : ℝ) :=
  ∀ (i j u v : Bool), i ≠ j → energy D (marks P (bumpGap N b i j u v)) ≤ ε

variable [Nonempty (WordSpace M m)]

lemma Frame.flag_avg (h : Frame S B N A) (h' : FitsBoth N A b)
    (hB : RegularGap N S.support b (exponent (Ends I)) ε) (he : 0 ≤ ε)
    (hb : Safe B M m (exponent (Ends I)) S.support ε)
    (v : I → WordSpace M m) (k : Ends I → Bool) (e : Ends I × Ends I) :
    (𝔼 z, energy (exponent (Ends I)) (marks S.support (spanGap N A b v z k e))) ≤ ε := by
  obtain ⟨p,q⟩ := e
  by_cases t : p = q
  · subst q
    simpa only [spanGap,Sieve.Shell.diff,↓reduceIte,diagonal,expect_const univ_nonempty] using he
  by_cases s : p.2 = q.2
  · have hne : p.1 ≠ q.1 := fun h => t (Prod.ext h s)
    refine expect_le univ_nonempty fun z _ => ?_
    refine le_trans (le_of_eq ?_) (hB _ _ (k p) (k q) hne)
    congr 2
    simp only [spanGap,Sieve.Shell.diff,t,↓reduceIte,shiftVal,branch_val h',Nat.cast_add,s,bumpGap]
    ring
  obtain ⟨i,hi⟩ := index p.2 q.2 s
  rw [GridCS.resample i]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I → WordSpace M m)) ε]
  refine expect_le_expect fun z _ => ?_
  obtain ⟨w,b',a,g⟩ := Frame.limb z v k h h' t hi
  exact hb _ w b' a g

lemma Frame.layer_avg (h : Frame S B N A) (h' : FitsBoth N A b)
    (hB : RegularGap N S.support b (exponent (Ends I)) ε) (he : 0 ≤ ε)
    (hb : Safe B M m (exponent (Ends I)) S.support ε)
    (v : I → WordSpace M m) (k : Ends I → Bool) :
    (𝔼 z, S.loss (Ends I) (spanGap N A b v z k)) ≤
      (Fintype.card (Ends I × Ends I):ℝ) * ε := by
  rw [←card_univ,←nsmul_eq_mul,←sum_const]
  simp only [Band.loss,partial_sum]
  exact sum_le_sum fun e _ => h.flag_avg h' hB he hb v k e


end
end Linnik2.Cubes.Words

end

/- RungVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}

open Sieve.Shell.Hybrid
variable [Nonempty (WordSpace M m)]

theorem Frame.across (h : Frame S n.factorial N A) (h' : FitsBoth N A b) (he : 0 ≤ ε)
    (hB : RegularGap N S.support b (exponent (Ends I)) ε)
    (hb : Safe n.factorial M m (exponent (Ends I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support)
    (hd : drift (Ends I) n ≤ 1) (hd' : drift (Ends I) n ≤ ε)
    {D : Finset (Finset S.Idx)} (hz : D ⊆ divisors S.num z) (hD : ∅ ∈ D) (hk : 1 ≤ K)
    (hm : (∏ p, S.muler p) ≤ K * mass (Rings S.num) S.muler D)
    (hη : 0 ≤ η) (hu : ∀ p, 2 ≤ (S.num p:ℝ)^η)
    (hN : z^Fintype.card (Slot (Ends I)) ≤ N)
    (hr : roundCost (Ends I) N z η ≤ ε) (t : S.Space) :
    volume (shifts N A) (germ (S.layer t D-1) (gap N b)) ≤ K^Fintype.card (Ends I) * budget (Ends I) * ε := by
  let : Nonempty (Ends I) := ⟨false,⟨∅,by simp⟩⟩
  rw [branch_expand]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (S.wide_tilted hz hD hk hm hη hu hN t
    (branch N A b u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  let F := K^Fintype.card (Ends I)
  have hF : 1 ≤ F := one_le_pow₀ hk
  rw [partial_sum,budget,mul_left_comm, mul_assoc,←card_univ (α:=Ends I → Bool),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
  rw [mul_assoc (K^_),add_mul,one_mul,mul_add]
  refine add_le_add (hr.trans (le_mul_of_one_le_left he hF))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hF))
  apply (expect_le_expect (s:=univ) fun z' _ => S.tariff hn hs hd (spanGap N A b v z' k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (bulk _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' (h.layer_avg h' hB he hb v k))
    (by unfold bulk; positivity)


end
end Linnik2.Cubes.Words

end

/- RungStanding -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


def TwinCover (I : Type*) [Fintype I] [DecidableEq I] (B M m N y : ℕ) [NeZero N]
    (V : ℕ → ZMod N → ℝ) (δ ε : ℝ) :=
  1 ≤ M ∧ ∀ (C : ℕ), ∀ d : I → Fin m → ℕ, Forms B C d →
    Fintype.card I*((m+1)*(C*2^(B*M))) < N → ∀ b : Bool → ℕ,
    FitsBoth N (fun i => step B (d i) : I → WordSpace M m → ℕ) b →
    RegularGap N (band B y).support b (exponent (Ends I)) δ → ∀ r : ℕ,
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N)
      (germ (V r-1) (gap N b)) ≤ ε

theorem standing (I : Type*) [Fintype I] [DecidableEq I]
    (hm : 2*exponent (Ends I) < m) (he : 0 < ε) (hk : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ M₀ N₀ : ℕ, ∀ M ≥ M₀, ∀ N ≥ N₀, ∀ [NeZero N], 2*N ≤ 2^(M^2) →
      ∀ y ≤ N, ∀ z, works (Ends I) N z → ∀ D : Finset (Finset (band n.factorial y).Idx),
      D ⊆ divisors (band n.factorial y).num z → ∅ ∈ D →
      (∏ p, (band n.factorial y).muler p) ≤ K * Hybrid.price _ D →
      TwinCover I n.factorial M m N y (lattice _ _ D N) δ ε := by
  let : Nonempty (Ends I) := ⟨false,⟨∅,by simp⟩⟩
  let δ := ε / (K^Fintype.card (Ends I) * budget (Ends I))
  have hp : 0 < δ := div_pos he (mul_pos (pow_pos (zero_lt_one.trans_le hk) _) (budget_pos _))
  refine ⟨δ,hp,?_⟩
  have hx := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00004)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (rounding (Ends I) hp)
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,hx.eventually_ge_atTop 2,
    lim.eventually (eventually_ge_atTop (48*price (Ends I)/min δ 1))] with n a hn hx' b
  have hd : drift (Ends I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (a.and (eventually_ge_atTop 1))
  refine ⟨M₀,N₀,?_⟩
  intro M hM₀ N hN _ cap y hh z hw' D hz hD hmass
  obtain ⟨ha,hl⟩ := hM M hM₀
  have : NeZero M := ⟨by omega⟩
  refine ⟨hl,?_⟩
  intro C d l hs b' hfit hgap r
  have hw := hw'.le (NeZero.pos N)
  have hc : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (hh.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans cap))
  have hu (p : (band n.factorial y).Idx) : 2 ≤ ((band n.factorial y).num p:ℝ)^(0.00004:ℝ) := by
    have e := beyond_wheel _ (band_out n.factorial y) p.val p.property
    exact le_trans hx' (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr e.le) (by norm_num))
  have hf := frame y l hs cap
  refine (hf.across hfit hp.le hgap (ha _ (band_out _ _) hc) hn (band_out _ _)
    (le_min_iff.mp hd).2 (le_min_iff.mp hd).1 hz hD hk hmass
    (by norm_num : (0:ℝ) ≤ 0.00004) hu hw
    (hN₀ N hN z hw') (target n.factorial y r)).trans_eq ?_
  exact mul_div_cancel₀ ε (mul_pos (pow_pos (zero_lt_one.trans_le hk) _) (budget_pos _)).ne'

end
end Linnik2.Cubes.Words

end

/- RungDetect -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


variable {D C k : ℕ} {ℓ : Fin k → ℕ} {δ : ℝ}

def dust (N : ℕ) (S : Finset ℕ) (b : Bool → ℕ) :=
  ∑ u : Bool, ∑ v : Bool, energy 1 (marks S (bumpGap N b true false u v))

lemma dust_nn (N : ℕ) (S : Finset ℕ) (b : Bool → ℕ) : 0 ≤ dust N S b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => energy_nn _ _

omit [NeZero N] in
lemma dust_bound {P : Finset ℕ} (i j u v : Bool) (h : i ≠ j) :
    energy 1 (marks P (bumpGap N b i j u v)) ≤ dust N P b := by
  have hl (a d : Bool) : energy 1 (marks P (bumpGap N b true false a d)) ≤ dust N P b := by
    apply le_trans (single_le_sum (f:=fun v => energy 1 (marks P (bumpGap N b true false a v)))
      (fun _ _ => energy_nn _ _) (mem_univ d))
    exact single_le_sum (f:=fun u => ∑ v : Bool, energy 1 (marks P (bumpGap N b true false u v)))
      (fun _ _ => sum_nonneg fun _ _ => energy_nn _ _) (mem_univ a)
  cases i <;> cases j <;> try contradiction
  · have e : bumpGap N b false true u v = -bumpGap N b true false v u := by
      unfold bumpGap
      abel
    simpa only [e,marks,dvd_neg] using hl v u
  exact hl u v

lemma energy_one_power (P : Finset ℕ) (D : ℕ) :
    energy D P = (energy 1 P + 1)^D-1 := by
  simp only [energy,Nat.cast_one,one_mul,sub_add_cancel,Real.exp_nat_mul]

omit [NeZero N] in
lemma dust_small (D : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N (P : Finset ℕ) (b : Bool → ℕ),
      dust N P b ≤ δ → RegularGap N P b D ε := by
  obtain ⟨t,ht,_,hc⟩ := Full.Half.tiny_continuous
    (f:=fun x => (x+1)^D-1) (by fun_prop) (by simp) he
  refine ⟨t,ht,?_⟩
  intro N P b hb i j u v h
  rw [energy_one_power]
  exact (sub_le_sub (pow_le_pow_left₀ (add_nonneg (energy_nn _ _) zero_le_one)
    (add_le_add ((dust_bound i j u v h).trans hb) le_rfl) D) (le_refl (1:ℝ))).trans hc


end
end Linnik2.Cubes.Words

end

/- RungDust -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {n z r y : ℕ} {K ε η : ℝ} {b : Bool → ℕ}


variable {D C k : ℕ} {ℓ : Fin k → ℕ} {δ : ℝ}

def banks (B : ℕ) (ℓ : Fin k → ℕ) (x : WordSpace M k × WordSpace M k) (u : Bool) :=
  if u then step B ℓ x.2 else step B ℓ x.1

omit [NeZero N] in
lemma dust_site (hℓ : Forms B C (fun _ : Unit => ℓ))
    (hr : 2*N ≤ 2^(M^2)) (hh : (k+1)*(C*2^(B*M)) < N)
    (r : WordSpace M k) (u v : Bool) (y : ℕ) :
    ∃ (w z : ℤ), Mixed.Site B (band B y).support
      (fun t : WordSpace M k => bumpGap N (banks B ℓ (r,t)) true false u v) w z ℓ := by
  let c : ℤ := (if u then -(N:ℤ) else 0) -
    ((if v then -(N:ℤ) else 0)+step B ℓ r)
  refine ⟨wheel B,wheel B*c-↑(∑ i, ℓ i),hℓ.pos (),?_,?_,?_⟩
  · exact fun j q hq g => (mem_filter.mp hq).2
      (hℓ.smooth () j q ((band B y).valid _ hq) (by exact_mod_cast g))
  · intro t
    simp only [bumpGap,banks,↓reduceIte,Bool.false_eq_true,c]
    linear_combination step_int B (hℓ.even ()) t
  · intro t
    refine le_trans ?_ hr
    have ht := (step_cap B (hℓ.cap ()) t).trans_lt hh
    have hs := (step_cap B (hℓ.cap ()) r).trans_lt hh
    simp only [bumpGap,banks,↓reduceIte,Bool.false_eq_true]
    split_ifs <;> omega

omit [NeZero N] in
lemma dust_mean [NeZero M] (hℓ : Forms B C (fun _ : Unit => ℓ))
    (hr : 2*N ≤ 2^(M^2)) (hh : (k+1)*(C*2^(B*M)) < N) (y : ℕ)
    (hs : Safe B M k 1 (band B y).support (ε/4)) :
    (𝔼 x : WordSpace M k × WordSpace M k,
      dust N (band B y).support (banks B ℓ x)) ≤ ε := by
  rw [←univ_product_univ,expect_product]
  refine expect_le univ_nonempty fun r _ => ?_
  have hc (u v : Bool) : (𝔼 t : WordSpace M k, energy 1 (marks (band B y).support
      (bumpGap N (banks B ℓ (r,t)) true false u v))) ≤ ε/4 := by
    obtain ⟨w,z,h⟩ := dust_site hℓ hr hh r u v y
    exact hs _ w z ℓ h
  simp only [dust,Fintype.sum_bool,expect_add_distrib]
  linarith only [hc true true,hc true false,hc false true,hc false false]


end
end Linnik2.Cubes.Words

end

/- RailTwin -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}

def Binds (I : Type*) [Fintype I] [DecidableEq I] (Y : Stream) :=
  ∀ {m : ℕ}, 2*exponent (Ends I) < m → ∀ {e : ℝ}, 0 < e →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∃ V : ℕ → ZMod N → ℝ, Y n N = rebase n.factorial V ∧
        TwinCover I n.factorial (seats n N) m N (broadY N) V δ e

lemma twin_depth (hL : 0 ≤ L)
    (hs : 0.24996*L*Fintype.card (Slot (Ends I)) ≤ (0.99994:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      works (Ends I) N ⌊(broadY N:ℝ)^L⌋₊ := by
  filter_upwards [broad_bounds,eventually_ge_atTop 1] with N hy hn
  have hr := (Nat.floor_le (by positivity : (0:ℝ) ≤ (broadY N:ℝ)^L)).trans
    (rpow_le_rpow (Nat.cast_nonneg _) hy.2.2.1 hL)
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)
  rw [←rpow_mul (Nat.cast_nonneg _),←rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs

theorem Ready.binds (hF : Ready P L D)
    (he : 0.24996*L*Fintype.card (Slot (Ends I)) ≤ (0.99994:ℝ)) :
    Binds I (furnish P) := by
  intro m hm ε hε
  obtain ⟨δ,hδ,h⟩ := standing I hm hε hF.cost
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hg
  obtain ⟨M₀,N₀,hg⟩ := hg
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit I hw hb 1 m, (dilation hw).eventually ((span_grows hb).eventually_ge_atTop M₀),
    eventually_ge_atTop N₀,broad_grows.eventually (hF.ratio _ hb),broad_bounds,
    twin_depth hF.pos he] with N hc hM hN hh hy hv
  intro _
  have hh' : 1 ≤ broadY N := le_trans (by decide) hy.1
  refine ⟨_,rfl,hg _ hM N hN hc.1 _ hy.2.1 _ hv _ ?_ (hF.zero _ _ hh') hh⟩
  intro A ha
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Nat.le_floor
    (hF.bounds _ _ hh' (fun p => top p) _ ha)⟩

theorem Setting.twins (p : Setting) (I : Type*) [Fintype I] [DecidableEq I] :
    ∀ᶠ j : ℕ in atTop, p.first ≤ j ∧ Serves (Option Unit) (p.narrow j) ∧ Binds I (p.narrow j) := by
  have h := (((Hybrid.carry_limit p.width).const_mul (0.24996:ℝ)).mul_const
    (Fintype.card (Slot (Ends I)):ℝ))
  rw [mul_zero,zero_mul] at h
  filter_upwards [p.arbitrary (Option Unit),h.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.99994))] with j hj hv
  exact ⟨hj.1,hj.2,(p.fit_tail hj.1).binds hv⟩


end
end Linnik2.Cubes.Full.Half

end

/- RailTop -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
omit [NeZero N] in
lemma step_lower {x : Twins M k} (hℓ : Forms B C (fun _ : Unit => ℓ)) (j : Bool) :
    banks B ℓ x j ≤ (k+1)*(C*2^(B*M)) := by
  cases j <;> exact step_cap B (hℓ.cap ()) _

omit [NeZero N] [DecidableEq I] in
lemma fits_joint (x : Twins M k) (hℓ : Forms B C (fun _ : Unit => ℓ))
    {d : I → Fin m → ℕ} (ha : Forms B C d)
    (hc : (Fintype.card I+1)*((m+k+1)*(C*2^(B*M))) < N) :
    FitsBoth N (fun i => step B (d i) : I → WordSpace M m → ℕ) (banks B ℓ x) := by
  intro j t
  have g := sum_le_sum (s:=univ) fun i _ => step_cap B (ha.cap i) (t i)
  rw [sum_const,card_univ,smul_eq_mul] at g
  refine lt_of_le_of_lt ?_ hc
  rw [add_mul,one_mul,add_comm _ ((m+k+1)*_)]
  exact add_le_add ((step_lower hℓ j).trans (Nat.mul_le_mul_right _ (by omega)))
    (g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))

omit [NeZero N] in
lemma spacing_is (x : Twins M k) : spacing (N:=N) B ℓ x = gap N (banks B ℓ x) := rfl

variable [Nonempty J]

lemma panel_top (hb : 0 < B) (hs : 0 < σ)
    (hc : TwinCover I B M m N y V δ (σ ^ (2^Fintype.card I)))
    (hg : (Fintype.card I+1)*((m+k+1)*(C*2^(B*M))) < N)
    (hd : Valid B C a₀) (hℓ : Forms B C (fun _ : Unit => ℓ)) (x : Twins M k)
    (hr : RegularGap N (band B y).support (banks B ℓ x) (exponent (Ends I)) δ) :
    panelCost M B a₀ V σ (spacing B ℓ x) ≤ 2*σ := by
  have ht := (lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ (Fintype.card I))
    (Nat.mul_le_mul_right (C*2^(B*M)) (show m+1 ≤ m+k+1 by omega))) hg)
  unfold panelCost
  have he : (𝔼 r : Fin (wheel B), scale B r.val * (2*σ)) = 2*σ := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine (expect_le_expect ?_).trans_eq he
  intro r _
  apply mul_le_mul_of_nonneg_left _ (scale_nn _ _)
  refine expect_le univ_nonempty fun z _ => ?_
  rw [spacing_is,priceAt,splitCredit,two_mul]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity),←pow_succ']
  have h₀ : 0 < 2^Fintype.card I := by positivity
  rw [Nat.sub_add_cancel h₀]
  exact hc.2 C _ (hd z) ht _ (fits_joint _ hℓ (hd z) hg) hr _


end
end Linnik2.Cubes.Full.Half

end

/- RailStable -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
def TraceDust (n N : ℕ) (ℓ : Fin k → ℕ) (z : PairSlot n N k) :=
  dust N (band n.factorial (broadY N)).support (banks n.factorial ℓ z)

theorem Binds.stable [Nonempty I] (hY : Binds I Y) (hd : 0 < d)
    (hm : 2*exponent (Ends I) < m) (k : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∀ a : I → Fin m → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ z : PairSlot n N k, TraceDust n N ℓ z ≤ δ →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, twinWeight n N ℓ (Y n N) z x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ε := by
  have hs := half_pos he
  obtain ⟨δ,hδ,h⟩ := hY hm (pow_pos hs (2^Fintype.card I))
  obtain ⟨θ,hθ,hg⟩ := dust_small (exponent (Ends I)) hδ
  refine ⟨θ,hθ,?_⟩
  filter_upwards [h] with n hn
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit (Option I) hw hb (n*2^n.factorial) (m+k), hn] with N hN hvol
  intro _ ℓ hℓ a ha hc
  obtain ⟨V,eq,hh⟩ := hvol
  let : NeZero (seats n N) := ⟨(show 0 < seats n N from hh.1).ne'⟩
  let D := fun i => multiLabels (b:=b) (m:=m) d (a i)
  have hD := valid_multi hd h a ha hc
  intro z hz u hu v hv hv'
  have hf := panel_trial (V:=V) (M:=seats n N) hs hD u hu
    (fun j => v ↑j) (fun j _ => cube.mp hv _) (moving n ℓ z)
  have hN' := hN.2
  rw [Fintype.card_option] at hN'
  have he' := panel_top hb hs hh hN' hD hℓ z (hg _ _ _ hz)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he'
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) (hf.trans he')
  simp only [twinWeight,eq,duplex_eq,strideDepth,split_multi,h,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- RailMass -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
lemma traceDust_moment (hk : 2 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ ℓ : Fin k → ℕ, Side n ℓ → (𝔼 z, TraceDust n N ℓ z) ≤ ε := by
  filter_upwards [safe (D:=1) one_pos (by simpa : 2*1 < k) (show 0 < ε/4 by positivity)]
    with n hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := dilation hw
  filter_upwards [span_fit Unit hw hb (n*2^n.factorial) k,broad_bounds,ht.eventually
    ((span_grows hb).eventually_ge_atTop 1),ht.eventually ((span_grows hb).eventually hn)]
    with N hN hh hS hA ℓ hℓ
  let : NeZero (seats n N) := ⟨Nat.ne_of_gt hS⟩
  have hc : (band n.factorial (broadY N)).support.card ≤ 2^((seats n N)^2) :=
    (band_count _ _).trans (hh.2.1.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans hN.1))
  exact dust_mean hℓ hN.1 (by simpa using hN.2) _ (hA _ (band_out _ _) hc)

lemma Serves.twin_mass (hY : Serves (Option Unit) Y)
    (hk : 2*exponent (Vertex (Option Unit)) < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∃ ρ, Pays n N k ε ρ ∧ ∀ z : PairSlot n N k,
      Model.mass (twinWeight n N ℓ (Y n N) z) ≤ ρ z+16 := by
  filter_upwards [hY.rescaled one_pos hk he he', hY.nn, hY.mass_bound,
    eventually_ge_atTop 1] with n hn hnn hm hl
  filter_upwards [hn,hnn,hm,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows one_pos).eventually_ge_atTop 1)] with N hN hy hx ht
  intro _ ℓ hℓ
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨Nat.ne_of_gt ht⟩
  obtain ⟨ρ,hρ,hc⟩ := hN ℓ hℓ (fun _ _ => 1) (fun _ _ => one_pos) (fun _ _ => hl)
  refine ⟨_,hρ,?_⟩
  intro z
  exact Credit.mass (moving n ℓ z) hy (from_mass hx) (hc z)


end
end Linnik2.Cubes.Full.Half

end

/- RailTrim -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
def pairToll (ε δ ρ a : ℝ) := ε/3+ρ+16*(a/δ)

omit [NeZero N] in
lemma pairToll_pays [NeZero (seats n N)] {ρ : PairSlot n N k → ℝ}
    (hp : Pays n N k (ε/3) ρ) (he : 0 < ε) (hδ : 0 < δ)
    (hd : (𝔼 z, TraceDust n N ℓ z) ≤ δ*ε/48) :
    Pays n N k ε (fun z => pairToll ε δ (ρ z) (TraceDust n N ℓ z)) := by
  refine ⟨fun z => ?_,?_⟩
  · have h₀ := hp.1 z
    have h₁ : 0 ≤ TraceDust n N ℓ z := dust_nn ..
    unfold pairToll
    positivity
  simp only [pairToll,expect_add_distrib,expect_const univ_nonempty,←mul_expect,←expect_div]
  have hm : (𝔼 z, TraceDust n N ℓ z)/δ ≤ ε/48 :=
    (div_le_iff₀ hδ).mpr (hd.trans_eq (by ring))
  linarith only [hp.2,hm]

lemma pairToll_take [NeZero X] {ρ a : ℝ} (he : 0 < ε) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hp : 0 ≤ ρ) (hb : Model.mass v ≤ ρ + 16) (hf : ∀ x, |f x| ≤ 1)
    (hc : a ≤ δ → |Model.pair v f| ≤ ε/3) :
    |Model.pair v f| ≤ pairToll ε δ ρ a := by
  by_cases h : a ≤ δ
  · exact (hc h).trans ((le_add_of_nonneg_right hp).trans
      (le_add_of_nonneg_right (by positivity)))
  have h₀ : 1 ≤ a/δ := (one_le_div hδ).mpr (le_of_not_ge h)
  have h₁ : |Model.pair v f| ≤ Model.mass v := by
    refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf x)
  unfold pairToll
  exact h₁.trans (hb.trans (by linarith))


end
end Linnik2.Cubes.Full.Half

end

/- RailClip -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
theorem Binds.clipped [Nonempty I] (hY : Binds I Y) (hd : 0 < d)
    (hm : 2*exponent (Ends I) < m) (hZ : Serves (Option Unit) Y)
    (hk : 2*exponent (Vertex (Option Unit)) < k) (hk' : 2 < k)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∀ a : I → Fin m → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Pays n N k ε ρ ∧ ∀ z : PairSlot n N k,
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, twinWeight n N ℓ (Y n N) z x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ρ z := by
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,ht⟩ := hY.stable hd hm k h3
  filter_upwards [ht,hZ.twin_mass hk h3 (by linarith),traceDust_moment hk' (show 0 < δ*ε/48
    by positivity)] with n hn hM hD
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  have hb' := Nat.pos_of_mul_pos_left hp
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [hn b h,hM,hD,(dilation hw).eventually ((span_grows hb).eventually_ge_atTop 1)]
    with N hN hM' hD' hS
  intro _ ℓ hℓ a ha hc
  let : NeZero (seats n N) := ⟨Nat.ne_of_gt hS⟩
  let : NeZero (strideDepth b n N) := ⟨(Nat.mul_pos hS hb').ne'⟩
  obtain ⟨ρ,hρ,hρ'⟩ := hM' ℓ hℓ
  refine ⟨_,pairToll_pays hρ he hδ (hD' _ hℓ),?_⟩
  intro z u hu v hv hv'
  refine pairToll_take (f:=fun x => v x*∏ i, probeList (strideDepth b n N) d (a i) (u i) x)
    he hδ (dust_nn ..) (hρ.1 z) (hρ' z) ?_ (fun hz => hN _ hℓ a ha hc z hz u hu v hv hv')
  intro x
  rw [abs_mul,abs_prod]
  exact (mul_le_of_le_one_left (by positivity) (cube.mp hv _)).trans
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => list_cap _ _ (hu i) _))


end
end Linnik2.Cubes.Full.Half

end

/- RailRelease -/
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

variable {F G : Dom n N → ℝ} {p : Setting}


variable {i : ℕ} {a₀ : I → J → Fin m → ℕ} {P : Recipe} {δ₀ : ℝ}
theorem Binds.allow [Nonempty I] (hY : Binds I Y) (hZ : Serves (Option Unit) Y) (hd : 0 < d)
    (hm : 2*exponent (Ends I) < m)
    (hk : 2*exponent (Vertex (Option Unit)) < k) (hk' : 2 < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∀ a : I → Fin m → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Pays n N k ε ρ ∧ ∀ z : PairSlot n N k,
      Allow n d m a (twinWeight n N ℓ (Y n N) z) (ρ z) := by
  filter_upwards [hY.clipped hd hm hZ hk hk' (show 0 < ε/4 by positivity)
    (by linarith), hZ.mass_bound,
    hZ.nn,eventually_ge_atTop d] with n hn hm hp h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := (ε/40)/(Fintype.card I:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe m hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,hm,hp,(dilation (wheel_pos hb)).eventually hx] with N hN hw hy hX
  intro _ ℓ hℓ a ha hc
  let : NeZero (seats n N) := ⟨hX.1.ne'⟩
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  obtain ⟨ρ,hρ,hb''⟩ := hN ℓ hℓ a ha hc
  refine ⟨_,hρ.adjust he he',?_⟩
  intro z u hu v hv hv'
  have h₁ := hb'' z (fun _ _ => 1) (fun _ _ => abs_one.le)
    (fun _ => 1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simp only [probeList,expect_const univ_nonempty,prod_const_one,mul_one] at h₁
  have h₂ := duplex_mass (moving n ℓ z) hy (from_mass hw) ((le_abs_self _).trans h₁)
  refine (price_sup (ε:=ε/40) h₂ ?_).trans (add_le_add (hb'' z u hu v hv hv') le_rfl)
  intro x
  rw [Pi.mul_apply,←mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv x)).trans
  have hq := short_gap univ _ _ (fun i => fullTest_bound (d:=d) (a i) (hu i) x)
    (fun i => list_cap (M:=strideDepth b n N) d (a i) (hu i) x)
    (fun i => hX.2.2 (a i) (u i) (hu i) x)
  rw [card_univ,show (Fintype.card I:ℝ)*δ=ε/40 from mul_div_cancel₀ _ (by positivity)] at hq
  exact hq


end
end Linnik2.Cubes.Full.Half

end

/- JetLimit -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L K y j z : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]

def quota (K j : ℕ) (i : Fin L) := if j ≤ i.val then limits K i else 0

lemma sheet_eq (b : P → Fin L) (K j : ℕ) :
    tail b K j = sheet b (quota K j) := by
  ext A
  rw [tail,mem_filter,in_sheet,in_sheet]
  constructor
  · rintro ⟨h,g⟩ i
    unfold quota
    split
    · exact h i
    next h' =>
      have hf : (univ.filter fun p : Part b i => p.val ∈ A) = ∅ := by
        ext p
        have hp := fun hp : p.val ∈ A => h' (p.property ▸ g _ hp)
        simp
        exact hp
      rw [load,hf,card_empty]
  · intro h
    refine ⟨fun i => (h i).trans ?_,fun p hp => ?_⟩
    · unfold quota;split <;> omega
    by_contra h'
    have h₁ := h (b p)
    rw [quota,ite_eq_right h'] at h₁
    exact (Nat.not_lt.mpr h₁) (card_pos.mpr ⟨⟨p,rfl⟩,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)

def tailPrice (I : Type*) [Fintype I] [DecidableEq I] (A : ℝ) (j : ℕ) :=
    exp (Shell.price I*8*A) + j * localError I A 0

lemma tail_charge (I : Type*) [Fintype I] [DecidableEq I] (hk : 0 < K) (L j : ℕ) (A : ℝ) :
    (∑ i : Fin L, localError I A (quota K j i)) ≤ tailPrice I A j := by
  let U := univ.filter fun i : Fin L => i.val < j
  have h : U.card ≤ j := card_le_card_of_injOn (fun i : Fin L => i.val)
    (t:=range j) (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h) |>.trans_eq (card_range _)
  have hh : 0 ≤ localError I A 0 := localError_nn ..
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => show localError I A (quota K j i) ≤
    localError I A (limits K i) + if i.val < j then localError I A 0 else 0 by
      rw [quota]
      split
      next hi => rw [ite_eq_right (not_lt.mpr hi), add_zero]
      next hi => rw [ite_eq_left (lt_of_not_ge hi)];exact le_add_of_nonneg_left (localError_nn ..)))
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add (Bins.allowance I hk L A) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hh)


end
end Linnik2.Sieve.Shell.Hybrid

end

/- JetUpper -/
section
namespace Linnik2.Sieve.Shell.Bins.Jet
open Finset Real Hybrid
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {j L K : ℕ} {b : P → Fin L} {d : P → ℕ} {C : ℝ}

def bound (I : Type*) [Fintype I] [DecidableEq I] (j : ℕ) (C : ℝ) :=
  exp (tailPrice I 20 j) * C^(Fintype.card I)

theorem upper (hk : 0 < K) (h : Law Ω c) (g : light Ω b 20)
    (t : ∀ p, d p ≤ (univ.image (s p)).card)
    (h₁ : (∏ p, c p) ≤ C*mass Ω c (Hybrid.tail b K j)) :
    (𝔼 x, ∏ i, squareWeight c (Hybrid.tail b K j) (oneSite s i) x) ≤
      bound I j C * residueCost I c d := by
  have a := le_of_abs_le (binned h g t (quota K j))
  unfold localCost at a
  rw [prod_mul_distrib,prod_pow] at a
  rw [sheet_eq] at h₁ ⊢
  have m := zero_lt_one.trans_le (mass_lower h (empty_in b (quota K j)))
  have v := zero_le_one.trans (cost_one I h d)
  simp only [squareWeight,prod_div_distrib,prod_const,card_univ]
  simp only [div_eq_mul_inv,←expect_mul]
  rw [←div_eq_mul_inv]
  rw [div_le_iff₀ (pow_pos m _)]
  apply a.trans
  have z := mul_le_mul (Real.exp_le_exp.mpr (tail_charge I hk L j 20))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (prod_nonneg fun p _ => zero_le_one.trans (h.lo p)) h₁ (Fintype.card I)) v)
    (mul_nonneg (pow_nonneg (prod_nonneg fun p _ => zero_le_one.trans (h.lo p)) _) v)
    (exp_pos _).le
  exact z.trans_eq (by rw [bound,mul_pow];ring)


end
end Linnik2.Sieve.Shell.Bins.Jet

end

/- JetPoint -/
section
namespace Linnik2.Cubes.Full.Strong.Jet
open Finset Real Filter AP Sieve Sieve.Shell Half Words
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B y N z j K : ℕ} [NeZero N] {C : ℝ}
variable {D : Finset (Finset (band B y).Idx)}

def stage (D : Finset (Finset (band B y).Idx)) (v : ℤ) (x : ZMod N) :=
  (band B y).layer (site B y v) D x

omit [NeZero N] in
lemma stage_nn (hD : ∅ ∈ D) (v : ℤ) (x : ZMod N) : 0 ≤ stage D v x :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band B y).law hD))

omit [NeZero N] in
lemma stage_eq (D : Finset (Finset (band B y).Idx)) {x z : ZMod N} {v w : ℤ}
    (h : v+(wheel B:ℤ)*x.val = w+(wheel B:ℤ)*z.val) :
    stage D v x = stage D w z := by
  unfold stage Band.layer squareWeight
  congr 2
  refine sum_congr rfl fun A _ => prod_congr rfl fun p _ => ?_
  simp only [col,cent,hit,site_hit,h]

variable [NeZero (wheel B)]

lemma transport (D : Finset (Finset (band B y).Idx)) (x : ZMod N) (v : ℤ) (t : ZMod (wheel B*N))
    (h : (t.val:ℤ) = v + (wheel B:ℤ)*x.val) :
    rebase B (lattice B y D N) t = stamp (wheel B) v * stage D v x := by
  obtain ⟨⟨i,z⟩,rfl⟩ := (classes (wheel B) N).surjective t
  change ((embed (wheel B) i.val z).val:ℤ) = _ at h
  rw [embed_id i.isLt,Nat.cast_add,Nat.cast_mul] at h
  change rebase B _ (embed (wheel B) i.val z) = _
  have e : scale B i.val = stamp (wheel B) v := by
    have g : (i.val : ZMod (wheel B)) = v := by
      have b := congrArg (fun a : ℤ => (a : ZMod (wheel B))) h
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul, add_zero] using b
    rw [←stamp_cycle (wheel B) (show ((i.val:ℤ) : ZMod (wheel B)) = v by
      rw [Int.cast_natCast,g]),stamp_natural (NeZero.pos _)]
    rfl
  rw [rebase,lift_embed _ i.isLt,e,←stage_eq D h,stage,site_nat]
  rfl


end
end Linnik2.Cubes.Full.Strong.Jet

end

/- JetLocal -/
section
namespace Linnik2.Cubes.Full.Strong.Jet
open Finset Real Filter AP Sieve Sieve.Shell Half Words
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B y N z j K : ℕ} [NeZero N] {C : ℝ}
variable {D : Finset (Finset (band B y).Idx)}

structure Local (I : Type*) [Fintype I] (D : Finset (Finset (band B y).Idx))
    (N : ℕ) [NeZero N] (C : ℝ) : Prop where
  pos : 0 ≤ C
  zero : ∅ ∈ D
  test : ∀ (r : ℕ) (s : I → ℤ),
    (𝔼 x : ZMod N, ∏ i, stage D ((r:ℤ)+s i) x) ≤ C *
      ∏ p ∈ (band B y).support, penalty s p

theorem local_estimate (hK : 0 < K) (hc : 0 ≤ C)
    (hd : ∀ A ∈ D, ∏ p ∈ A, (band B y).num p ≤ z)
    (hD : D = Hybrid.rest (band B y) y K j)
    (hn : z^(4*Fintype.card I) ≤ N)
    (hm : (∏ p, (band B y).muler p) ≤ C*Hybrid.price (band B y) D) :
    Local I D N (Bins.Jet.bound I j C+2) := by
  subst D
  let S := band B y
  let E := Hybrid.rest S y K j
  have h₀ : ∅ ∈ E := Hybrid.tail_zero ..
  have ht : E ⊆ divisors S.num z := fun A ha =>
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hd _ ha⟩
  have hv := (card_le_card ht).trans (card_divisors S.pair S.two z)
  refine ⟨by unfold Bins.Jet.bound; positivity,h₀,?_⟩
  intro r s
  have hx := Bins.actual S.law S.pair hd hv h₀ hn (sites B y r s)
  have hu := Bins.Jet.upper (j:=j) hK S.law (Hybrid.light20 (S:=S) (y:=y) fun p => top p)
    (s:=sites B y r s) (d:=fun p => distinct s (S.num p)) (fun p => (site_distinct s r p).le)
    (C:=C)
  have eqt : ∀ (u v : DecidableEq S.Idx),
      @Hybrid.tail S.Idx _ u _ (Bins.partition S y) K j =
      @Hybrid.tail S.Idx _ v _ (Bins.partition S y) K j := fun u v =>
    congrArg (fun w => @Hybrid.tail S.Idx _ w _ (Bins.partition S y) K j) (Subsingleton.elim u v)
  rw [eqt _ (inferInstance : DecidableEq S.Idx)] at hu
  apply hx.trans
  rw [add_mul]
  have he : Bins.residueCost I S.muler (fun p => distinct s (S.num p)) =
      ∏ p ∈ S.support, penalty s p := prod_coe_sort _ (penalty s)
  rw [←he]
  exact add_le_add (hu hm) (le_mul_of_one_le_right zero_le_two (Bins.cost_one I S.law _))


end
end Linnik2.Cubes.Full.Strong.Jet

end

/- JetCost -/
section
namespace Linnik2.Cubes.Full.Strong.Jet
open Finset Real Filter AP Sieve Sieve.Shell Half Words
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B y N z j K : ℕ} [NeZero N] {C : ℝ}
variable {D : Finset (Finset (band B y).Idx)}

variable [NeZero (wheel B)]

def value (D : Finset (Finset (band B y).Idx)) (s : I → ℤ) (r : Fin (wheel B)) (x : ZMod N) :=
  ∏ i, stamp (wheel B) ((r.val:ℤ)+s i) * stage D ((r.val:ℤ)+s i) x

omit [DecidableEq I] [NeZero N] [NeZero (wheel B)] in
lemma value_nn (hD : ∅ ∈ D) (s : I → ℤ) (r : Fin (wheel B)) (x : ZMod N) :
    0 ≤ value D s r x :=
  prod_nonneg fun _ _ => mul_nonneg (stamp_nn ..) (stage_nn hD ..)

omit [DecidableEq I] in
lemma mean_value (hb : 0 < B) (hy : wheel B ≤ y) (hD : Local I D N C) (s : I → ℤ) :
    (𝔼 r, 𝔼 x : ZMod N, value D s r x) ≤
      C * ∏ p ∈ primes y, penalty s p := by
  simp only [value,prod_mul_distrib,←mul_expect]
  have l (r : Fin (wheel B)) : 0 ≤ ∏ i, stamp (wheel B) ((r.val:ℤ)+s i) :=
    prod_nonneg fun _ _ => stamp_nn ..
  apply (expect_le_expect (fun r _ =>
    mul_le_mul_of_nonneg_left (hD.test r.val s) (l r))).trans
  rw [←expect_mul,penalty_split hb hy,mul_left_comm C]
  have q := hD.pos
  exact mul_le_mul_of_nonneg_right (wheel_average s) (mul_nonneg (by positivity)
    (prod_nonneg fun p hp => pow_nonneg (zero_le_one.trans
      (factor_bounds ((band B y).valid p hp).two_le).1) _))

lemma boundary (hD : ∅ ∈ D) (a : I → ZMod (wheel B*N)) (r : Fin (wheel B)) (x : ZMod N) :
    (∏ i, rebase B (lattice B y D N) (embed (wheel B) r.val x-a i)) ≤
      ∑ k : I → Bool, value D (-shiftVal a k) r x := by
  let z := embed (wheel B) r.val x
  let k := wrap (fun i => (a i).val) z
  apply le_trans _ (single_le_sum (f:=fun t => value D (-shiftVal a t) r x)
    (fun _ _ => value_nn hD ..) (mem_univ k))
  apply le_of_eq
  refine prod_congr rfl fun i _ => transport D x _ _ ?_
  rw [offset,embed_id r.isLt,Nat.cast_add,Nat.cast_mul,Pi.neg_apply]
  exact add_right_comm _ _ _

theorem correlation (hb : 0 < B) (hy : wheel B ≤ y) (hD : Local I D N C) (a : I → ZMod (wheel B*N)) :
    (𝔼 t, ∏ i, rebase B (lattice B y D N) (t-a i)) ≤
      C * ∑ k : I → Bool, toll y (-shiftVal a k) := by
  rw [classes_avg,mul_sum]
  apply (expect_le_expect (fun r _ => expect_le_expect
    (fun x _ => boundary hD.zero a r x))).trans
  simp only [expect_sum_comm]
  exact sum_le_sum fun _ _ => mean_value hb hy hD _


end
end Linnik2.Cubes.Full.Strong.Jet

end

/- JetFull -/
section
namespace Linnik2.Cubes.Full.Strong.Jet
open Finset Real Filter AP Sieve Sieve.Shell Half Words
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B y N z j K : ℕ} [NeZero N] {C : ℝ}
variable {D : Finset (Finset (band B y).Idx)}

open Model
variable {M n a r d h : ℕ}

theorem full_moment [NeZero M] [NeZero (wheel B)]
    (g : Rows 16 n M) (ha : 0 < a) (hn : a ≤ n)
    (hk : 0 ≤ ampPrice) (hy : euler (primes y) / M ≤ ampPrice) (hd : 2*r ≤ 16)
    (h : a*2^M < wheel B*N) (v : 2*(wheel B*N) ≤ 2^(M^2))
    (hb : 0 < B) (hw : wheel B ≤ y) (hN : Local (Fin r) D N C) :
    (𝔼 x : ZMod (wheel B*N), shift (-(pulse a M)) (rebase B (lattice B y D N)) x ^ r) ≤
      C * (2:ℝ)^r * Strong.budget n.factorial r ampPrice := by
  rw [power_expand]
  apply (expect_le_expect fun j _ => correlation hb hw hN ((pulse (N:=wheel B*N) a M) ∘ j)).trans
  rw [←mul_expect,expect_sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hN.pos
  have e := sum_le_sum (s:=univ) fun k _ => wrapped_mean g ha hn hk hy hd h v k
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using e


end
end Linnik2.Cubes.Full.Strong.Jet

end

/- ProfileType -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable (o : Run s m l η)
variable {Y Y' : FieldAt} {T₀ : Envelope}

abbrev Sample.modulus (x : Sample) := wheel x.level.factorial * x.period
abbrev rawPrime (d h : ℕ) (l : (ZMod w)ˣ) : FieldAt := fun x => primeRay d h l x.modulus
abbrev rawTrace (d h : ℕ) (l : (ZMod w)ˣ) : FieldAt :=
  fun x => traceRay x.level d h l x.signal

def LinearImage (X d h : ℕ) [NeZero X] (T₀ : Envelope) (v : ZMod X → ℝ) (ε : ℝ) :=
  ∃ f ∈ Cube (ZMod X) T₀.radius, ∃ χ ∈ Cube (ZMod X) 1,
    Invariant (wheel T₀.index.factorial) χ ∧ Model.size (χ * shift (-(ray _ d h)) f - v) ≤ ε

def RaySmooth (d h : ℕ) (Y : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : Envelope, ∀ᶠ x in o.models, LinearImage x.modulus d h T₀ (Y x) ε

def HasMoment (Y : FieldAt) (r : ℕ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in o.models, (𝔼 z, Y x z ^ r) ≤ D

structure Profile (d h : ℕ) (Y : FieldAt) : Prop where
  pos : ∀ x z, 0 ≤ Y x z
  eighth : HasMoment o Y 8
  smooth : RaySmooth o d h Y
  error : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.models, Model.mass (rawTrace d h l x - Y x) ≤ ε
  gate : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.models,
    pair (rawPrime d h l x - Y x) (Fusion.gate θ ∘ Y x) ≤ ε

lemma Run.raw_moment (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    HasMoment o (rawPrime d h l) r := by
  obtain ⟨D,hD,hm⟩ := primeRay_moment w hd hh hr
  refine ⟨_,hD,o.sitewise (P:=fun n N [_] =>
    (𝔼 z, primeRay d h l (wheel n.factorial*N) z ^ r) ≤ D) (Eventually.of_forall ?_)⟩
  intro n
  filter_upwards [hm n] with N hN
  intro _
  exact hN l


end
end Linnik2.Cubes.Full.Half

end

/- ProfileMake -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable (o : Run s (k+1) l η)
variable {Y Y' : FieldAt} {T₀ : Envelope}

theorem Run.profile (hd : 0 < d) (hh : 0 < h) (hs : d ≤ s) :
    ∃ Y : FieldAt, Profile o d h Y := by
  obtain ⟨A,hA,hp⟩ := o.first hd hh hs
  have hR : 0 < 6+256*A := by positivity
  choose Y hY using (fun x : Sample => recover hR.le (rawTrace d h l x))
  refine ⟨Y,fun x => (hY x).pos,⟨_,hR,Eventually.of_forall fun x => (hY x).eighth⟩,?_,?_,?_⟩
  · intro ε he
    obtain ⟨δ,hd₁,hd₂,hδ⟩ := tiny_continuous
      (f:=fun t => 2*(14*t)+2*profileError w A t)
      (by unfold profileError rayCost;fun_prop) (by simp [profileError,rayCost]) he
    obtain ⟨T₀,v,hv⟩ := hp 0 le_rfl zero_le_one δ hd₁ hd₂
    refine ⟨T₀,?_⟩
    filter_upwards [hv] with x hx
    obtain ⟨f,hf,χ,hχ,hi,h⟩ := hx.smoothing (hY x)
    exact ⟨_,hf,_,hχ,hi,h.trans hδ⟩
  · intro ε he
    obtain ⟨δ,hd₁,hd₂,hδ⟩ := tiny_continuous (f:=rayCost w)
      (by unfold rayCost;fun_prop) (by simp [rayCost]) he
    obtain ⟨T₀,v,hv⟩ := hp 0 le_rfl zero_le_one δ hd₁ hd₂
    filter_upwards [hv] with x hx
    exact ((hY x).best _ hx.pos hx.eighth).trans (hx.dist.trans hδ)
  intro θ ht ht' ε he
  obtain ⟨D,_,hm⟩ := o.raw_moment hd hh (by decide : 2 ≤ 8)
  obtain ⟨δ,hd₁,hd₂,hδ⟩ := tiny_continuous
    (f:=fun t => 3*t + Real.sqrt (14*t) + Real.sqrt (A*t) +
      Real.sqrt ((2*D+2*(1+(6+256*A)))*profileError w A t) + Real.sqrt (profileError w A t))
    (by unfold profileError rayCost;fun_prop) (by simp [profileError,rayCost]) he
  obtain ⟨T₀,v,hv⟩ := hp θ ht ht' δ hd₁ hd₂
  filter_upwards [hm,hv] with x hn hx
  exact (change_gate ht ht' hn
    (small_moment (hY x).pos (hY x).eighth (by decide : 2 ≤ 8)) (hx.closeness (hY x)) hx.gate).trans hδ


end
end Linnik2.Cubes.Full.Half

end

/- ProfileProbe -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable (o : Run s (k+1) l η)
variable {Y Y' : FieldAt} {T₀ : Envelope}

def ProbeShape (X b j K : ℕ) (T₀ : Envelope) (f : ZMod X → ℝ) : Prop :=
  ∃ u ∈ Cube (ZMod X) T₀.radius, ∃ χ ∈ Cube (ZMod X) 1, Invariant (wheel T₀.index.factorial) χ ∧
    f = χ * strideTest X b K j u

lemma ProbeShape.bound [NeZero (span b X)] (hf : ProbeShape X b j K T₀ f) :
    f ∈ Cube (ZMod X) T₀.radius := by
  obtain ⟨u,hu,χ,hχ,_,rfl⟩ := hf
  simpa only [one_mul] using cube_mult hχ
    (cube.mpr (strideTest_bound (d:=b) K j (cube.mp hu)))

lemma ProbeShape.test (hf : ProbeShape (wheel n.factorial*N) b j K T₀ F)
    (hj : 0 < j) (h₁ : j ≤ n) (h₂ : T₀.index ≤ n)
    (hm : MaskedTest Unit b K d h (ε/T₀.radius) n N Z) :
    |pair Z (shift (ray _ d h) F)| ≤ ε := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  let g := T₀.radius⁻¹ • u
  have hr := T₀.pos
  have hg (x) : |g x| ≤ 1 := by
    rw [show g x = T₀.radius⁻¹*u x from rfl,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one];exact cube.mp hu _)
  have hc := hm (fun _ _ => j) (fun _ _ => hj) (fun _ _ => h₁) (fun _ => g)
    (fun _ => hg) χ hχ (inv_widen (wheel_chain h₂) hi)
  have he : weave b (fun _ : Unit => fun _ : Fin K => j) (fun _ => g) = strideTest _ b K j g := by
    funext x
    simp only [weave,Fintype.prod_unique]
    rfl
  rw [he] at hc
  rw [show u = T₀.radius • g from (smul_inv_smul₀ hr.ne' u).symm,strideTest_smul,
    mul_smul_comm,map_smul,pair_right,abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')

lemma Run.span (hb : 0 < b) : ∀ᶠ x in o.models, 0 < span b x.modulus :=
  ((span_grows hb).comp o.space_tends).eventually_ge_atTop 1


end
end Linnik2.Cubes.Full.Half

end

/- ProfileResponse -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}

lemma Profile.response (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hk : 2*exponent (Vertex (Bool × Unit)) < K) (T₀ : Envelope) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ u : x.Func, ProbeShape x.modulus b j K T₀ u →
      |pair (rawPrime d h l x - Y x) u| ≤ ε := by
  have hp := T₀.pos
  have hm := o.access (masked_test w (k+1) hb hk hd hh (div_pos (half_pos he) hp))
  filter_upwards [hm,o.tends.eventually_ge_atTop j,o.tends.eventually_ge_atTop T₀.index,
    o.span hb,hY.error _ (div_pos (half_pos he) hp)] with x hx hn hq h₀ hc
  let : NeZero (span b x.modulus) := ⟨h₀.ne'⟩
  intro u hu
  have h₁ := hu.test (N:=x.period) (n:=x.level) hj hn hq hx
  rw [Sample.err,error_adj] at h₁
  have h₂ := (physical (g:=rawTrace d h l x - Y x) hu.bound).trans
    ((mul_le_mul_of_nonneg_left hc hp.le).trans_eq (mul_div_cancel₀ _ hp.ne'))
  rw [pair_symm] at h₂
  have heq : pair (rawPrime d h l x - Y x) u =
      pair (rawPrime d h l x - rawTrace d h l x) u + pair (rawTrace d h l x - Y x) u := by
    simp only [pair_sub]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

lemma Profile.moment (hY : Profile o d h Y) (hr : r ≤ 8) : HasMoment o Y r := by
  obtain ⟨D,hD,hm⟩ := hY.eighth
  exact ⟨1+D,by positivity,hm.mono fun x hx => small_moment (hY.pos x) hx hr⟩

lemma Profile.energy (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in o.models, Model.size (rawPrime d h l x-Y x) ≤ D := by
  obtain ⟨A,hA,h₁⟩ := o.raw_moment hd hh (by decide : 2 ≤ 8)
  obtain ⟨B,hB,h₂⟩ := hY.moment (by decide : 2 ≤ 8)
  refine ⟨2*A+2*B,by positivity,?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  exact (size_minus _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two)
    (mul_le_mul_of_nonneg_left hy zero_le_two))


end
end Linnik2.Cubes.Full.Half

end

/- SleeveImaging -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {J : Type*} [Fintype J] [Fintype ι] [AddCommGroup G]
variable {a : J → ι → G}

theorem direct_image (k : ℕ) (hr : 0 < R) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι G : Type} [Fintype ι] [Nonempty ι] [Fintype G] [AddCommGroup G],
    ∀ a : ι → G, ∀ f ∈ Cube G R, ∃ u ∈ Cube G D, size (shift a f - (shift a)^[k] u) ≤ ε := by
  obtain ⟨D,hD,hd⟩ := near_iterate.{0,0} k hr he
  refine ⟨D,hD,?_⟩
  intro ι G _ _ _ _ a f hf
  obtain ⟨b,hb,hb'⟩ := hd a f hf
  refine ⟨_,cube_shift a hb,?_⟩
  rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',←map_sub,←pair_self,
    pair_adj,shift_cross (-a) a]
  rwa [←pair_self,pair_adj,neg_neg] at hb'

omit [AddCommGroup G] in
lemma bounded_near {D : ℝ} (hR : 0 < R) (hf : (𝔼 x, f x ^ 4) ≤ D) :
    ∃ g ∈ Cube G R, size (f-g) ≤ D/R^2 := by
  classical
  let g := fun x => if |f x| ≤ R then f x else 0
  refine ⟨g,cube.mpr fun x => ?_,(le_div_iff₀ (by positivity)).mpr (le_trans ?_ hf)⟩
  · unfold g
    split
    · assumption
    · simpa using hR.le
  rw [size,expect_mul]
  refine expect_le_expect fun x _ => ?_
  simp only [g,Pi.sub_apply]
  split
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  next h =>
    rw [sub_zero,show f x ^ 4 = f x ^ 2 * f x ^ 2 by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ hR.le (not_le.mp h).le 2

omit [AddCommGroup G] in
lemma pair_near {y : G → ℝ} {D A : ℝ} (hf : size f ≤ D) (hg : size (g-y) ≤ ε)
    (hy : |pair f y| ≤ A) : |pair f g| ≤ Real.sqrt (D*ε)+A := by
  have h := pair_abs_bound hf hg
  rw [pair_symm,pair_sub,pair_symm _ f,pair_symm _ f] at h
  simpa only [sub_zero] using (abs_sub_le (pair f g) (pair f y) 0).trans
    (by rw [sub_zero];exact add_le_add h hy : _ ≤ Real.sqrt (D*ε)+A)


end
end Linnik2.Model

end

/- ProfileImages -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}

structure DeepShape (o : Run s m l η) (b j : ℕ) (Y : FieldAt) : Prop where
  close : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : Envelope, ∀ᶠ x in o.models,
    ∃ f : x.Func, ProbeShape x.modulus b j K T₀ f ∧ Model.size (Y x-f) ≤ ε

abbrev forward (b j : ℕ) (Y : FieldAt) : FieldAt := fun x => shift (ray x.modulus b j) (Y x)

lemma forward_shape (hb : 0 < b) (hy : HasMoment o Y 4) (j : ℕ) :
    DeepShape o b j (forward b j Y) := by
  obtain ⟨D,hD,hd⟩ := hy
  constructor
  intro K ε he
  let L := Real.sqrt (D/(ε/4))
  have hL : 0 < L := by unfold L;positivity
  have hc : D/L^2 ≤ ε/4 := by
    rw [show L^2 = D/(ε/4) from Real.sq_sqrt (by positivity),div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hD.ne']
  obtain ⟨R,hR,hr⟩ := direct_image K hL (show 0 < ε/4 by positivity)
  refine ⟨⟨0,R,R,hR,hR⟩,?_⟩
  filter_upwards [hd,o.span hb] with x hx h₀
  let : NeZero (span b x.modulus) := ⟨h₀.ne'⟩
  let a := ray x.modulus b j
  obtain ⟨f,hf,hl⟩ := bounded_near hL hx
  obtain ⟨u,hu,hu'⟩ := hr a f hf
  refine ⟨_,⟨u,hu,1,cube.mpr (fun _ => by simp),fun _ _ => rfl,rfl⟩,?_⟩
  rw [one_mul,ray_step]
  have h := (shift_short a _).trans (hl.trans hc)
  rw [map_sub] at h
  refine (size_break _ (shift a f) _).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h zero_le_two)
    (mul_le_mul_of_nonneg_left hu' zero_le_two)).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- ProfileDeep -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}

lemma RaySmooth.deep (hY : RaySmooth o d h Y) (hd : 0 < d) :
    DeepShape o d h Y := by
  constructor
  intro K ε he
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨T₀,hT⟩ := hY _ hδ
  obtain ⟨D,hD,h₁⟩ := deep_image.{0,0} K T₀.pos hδ
  refine ⟨⟨T₀.index,D,D,hD,hD⟩,?_⟩
  filter_upwards [hT,o.span hd] with x hx h₀
  let : NeZero (span d x.modulus) := ⟨h₀.ne'⟩
  obtain ⟨f,hf,χ,hχ,hi,hc⟩ := hx
  let a := ray x.modulus d h
  obtain ⟨u,hu,h₂⟩ := h₁ a f hf
  have h₃ := wsize_damp (t:=(1 : x.Func)) (fun _ => zero_le_one) hχ
    (shift (-a) f - (shift a)^[K] u)
  rw [wsize_one,wsize_one,mul_sub] at h₃
  refine ⟨_,⟨_,hu,_,hχ,hi,rfl⟩,?_⟩
  rw [ray_step]
  have h' := (size_flip _ _).le.trans hc
  exact (size_break _ _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left h' zero_le_two)
    (mul_le_mul_of_nonneg_left (h₃.trans h₂) zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- ProfileTest -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}

def Fades (o : Run s m l η) (f : Sample → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.models, |f x| ≤ ε

theorem Profile.test (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h)
    (hb : 0 < b) (hj : 0 < j) (hZ : DeepShape o b j Y') :
    Fades o (fun x => pair (rawPrime d h l x-Y x) (Y' x)) := by
  intro ε he
  obtain ⟨D,hD,hd'⟩ := hY.energy hd hh
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous (f:=fun t => Real.sqrt (D*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨K,hK⟩ := exists_gt (2*exponent (Vertex (Bool × Unit)))
  obtain ⟨T₀,hT⟩ := hZ.close K δ hδ
  filter_upwards [hd',hT,hY.response hd hh hb hj hK T₀ (half_pos he)]
    with x hx h₀ h₁
  obtain ⟨u,hu,h₂⟩ := h₀
  exact (pair_near hx h₂ (h₁ _ hu)).trans ((add_le_add_left hc _).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- SleeveTurn -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {J : Type*} [Fintype J] [Fintype ι] [AddCommGroup G]
variable {a : J → ι → G}
variable {c : G} {z : G → ℝ}

omit [Fintype G] in
def turn (c : G) (f : G → ℝ) : G → ℝ := fun x => f (c-x)

lemma turn_moment (c : G) (f : G → ℝ) (r : ℕ) :
    (𝔼 x, turn c f x ^ r) = 𝔼 x, f x ^ r :=
  Fintype.expect_equiv (Equiv.subLeft c) _ _ fun _ => rfl

lemma turn_size (c : G) (f : G → ℝ) : size (turn c f) = size f := turn_moment c f 2

omit [Fintype G] in
lemma turn_cube (c : G) (hf : f ∈ Cube G R) : turn c f ∈ Cube G R :=
  cube.mpr fun _ => cube.mp hf _

omit [Fintype G] in
lemma turn_shift (c : G) (a : ι → G) (f : G → ℝ) :
    turn c (shift (-a) f) = shift a (turn c f) := by
  funext x
  simp only [turn,shift_at,Pi.neg_apply]
  exact expect_congr rfl fun _ _ => congrArg f (by abel)

lemma turn_pair (c : G) (f g : G → ℝ) : pair f (turn c g) = pair g (turn c f) := by
  exact Fintype.expect_equiv (Equiv.subLeft c) _ _ fun x => by
    simp only [Equiv.subLeft_apply,turn,sub_sub_cancel,mul_comm]

lemma turn_swap (c : G) (a : ι → G) (f g : G → ℝ) :
    pair f (shift a (turn c g)) = pair g (shift a (turn c f)) := by
  rw [←turn_shift,turn_pair,pair_adj,pair_symm]

lemma turn_split (c : G) (a : ι → G) (f g u : G → ℝ) :
    pair f (shift a (turn c g)) - pair f (shift a (turn c u)) =
      pair (g-u) (shift a (turn c f)) := by rw [turn_swap,turn_swap c a f u,pair_sub]


end
end Linnik2.Model

end

/- ProfileTurn -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}

abbrev Origin := ∀ x : Sample, x.Space
abbrev opposite (α : Origin) (Y : FieldAt) : FieldAt := fun x => turn (α x) (Y x)
abbrev overlap (Y Y' : FieldAt) (x : Sample) := pair (Y x) (Y' x)
abbrev triple (d j : ℕ) (α : Origin) (Y Y' : FieldAt) :=
  overlap Y (forward d j (opposite α Y'))

lemma HasMoment.opposite (hY : HasMoment o Y r) (α : Origin) :
    HasMoment o (Half.opposite α Y) r := by
  obtain ⟨D,hD,hd⟩ := hY
  exact ⟨D,hD,hd.mono fun x hx => (turn_moment (α x) (Y x) r).le.trans hx⟩

lemma Fades.swap (h : Fades o g₀) (h₁ : Fades o (fun x => g₀ x-g₁ x)) :
    Fades o g₁ := by
  intro ε he
  filter_upwards [h _ (half_pos he),h₁ _ (half_pos he)] with x hx h₁
  rw [abs_le] at *
  constructor <;> linarith only [hx,h₁]

lemma Fades.repl (h : Fades o g₀) (h₁ : Fades o (fun x => g₁ x-g₀ x)) :
    Fades o g₁ := by
  apply h.swap
  intro ε he
  filter_upwards [h₁ ε he] with x hx
  rwa [abs_sub_comm]

lemma Fades.change (h : Fades o g₀) (h₁ : ∀ x, g₀ x = g₁ x) : Fades o g₁ :=
  fun ε he => (h ε he).mono fun x hx => (congrArg abs (h₁ x)).ge.trans hx

lemma Fades.flip {α : Origin} (h : Fades o (triple d j α Y Y')) :
    Fades o (triple d j α Y' Y) := h.change fun _ => turn_swap ..


end
end Linnik2.Cubes.Full.Half

end

/- ProfileReplace -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}

variable {α₀ : Origin}

lemma Profile.replace (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h)
    (hb : 0 < b) (hj : 0 < j) (hZ : DeepShape o b j Y')
    (hf : Fades o (overlap (rawPrime d h l) Y')) :
    Fades o (overlap Y Y') := by
  apply hf.swap
  exact (hY.test hd hh hb hj hZ).change fun x => pair_sub _ _ _

lemma Profile.unshift (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h)
    (hb : 0 < b) (hj : 0 < j) (hZ : DeepShape o b j Y')
    (hf : Fades o (overlap Y Y')) :
    Fades o (overlap (rawPrime d h l) Y') := by
  apply hf.repl
  exact (hY.test hd hh hb hj hZ).change fun x => pair_sub _ _ _

theorem Profile.endpoints (hY : Profile o d h Y) (hZ : Profile o d t Y')
    (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (hj : 0 < j)
    (hf : Fades o (triple d j α₀ (rawPrime d h l) (rawPrime d t l))) :
    Fades o (triple d j α₀ Y Y') := by
  have h₁ : Fades o (triple d j α₀ Y (rawPrime d t l)) :=
    hY.replace hd hh hd hj (forward_shape hd
      ((o.raw_moment hd ht (by decide : 4 ≤ 8)).opposite α₀) j) hf
  have h₂ : Fades o (triple d j α₀ Y' Y) :=
    hZ.replace hd ht hd hj (forward_shape hd
      ((hY.moment (by decide : 4 ≤ 8)).opposite α₀) j) h₁.flip
  exact h₂.flip


end
end Linnik2.Cubes.Full.Half

end

/- MergeMask -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

lemma stride_invariant [NeZero (span d X)] (hχ : Invariant T χ) (k : ℕ) :
    strideTest X d k T χ = χ := by
  funext x
  unfold Invariant at hχ
  simp only [strideTest,strides,←Finset.mul_sum,Nat.cast_mul,hχ,expect_const univ_nonempty]

lemma masked_change (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (ZMod X) 1, Invariant T χ →
    |𝔼 x, (wheelRaw m X x-wheelRaw n X x) *
      (χ x * ∏ i, strideTest X d k (a i) (u i) x)| ≤ ε := by
  filter_upwards [change_wheel (I:=Option I) hd hk he,eventually_ge_atTop T] with n hn h₀
  intro m hm
  filter_upwards [hn m hm,(span_grows hd).eventually_ge_atTop 1] with X hX h₁
  let : NeZero (span d X) := ⟨by omega⟩
  intro _ hx a ha hc u hu χ hχ hi
  let b : Option I → ℕ := fun i => i.elim T a
  let v : Option I → ZMod X → ℝ := fun i => i.elim χ u
  have hb (i : Option I) : 0 < b i := by cases i;exact hT;exact ha _
  have hq (i : Option I) : b i ≤ n := by cases i;exact h₀;exact hc _
  have hv (i : Option I) : ∀ x, |v i x| ≤ 1 := by cases i;exact cube.mp hχ;exact hu _
  have h' := hX hx b hb hq v hv
  simpa only [Fintype.prod_option,b,v,Option.elim_none,Option.elim_some,
    stride_invariant (d:=d) hi] using h'


end
end Linnik2.Cubes.Full.Half

end

/- MergeExchange -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

def TwoTest (T d h t K : ℕ) (p : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ f ∈ Cube (ZMod X) 1, ∀ g ∈ Cube (ZMod X) 1, ∀ χ ∈ Cube (ZMod X) 1, Invariant T χ →
    |𝔼 x, p x * (χ x * (strideTest X d K h f x * strideTest X d K t g x))| ≤ ε

lemma to_two [NeZero X] (p : ZMod X → ℝ) (hh : 0 < h) (ht : 0 < t) (h₁ : h ≤ n) (h₂ : t ≤ n)
    (H : ∀ a : Bool → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
      ∀ u : Bool → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ χ ∈ Cube (ZMod X) 1, Invariant T χ →
      |𝔼 x, p x * (χ x * ∏ i, strideTest X d K (a i) (u i) x)| ≤ ε) :
    TwoTest T d h t K p ε := by
  intro f hf g hg χ hχ hi
  let a := fun i : Bool => if i then h else t
  let u := fun i : Bool => if i then f else g
  have ha : ∀ i, 0 < a i := by intro i;unfold a;split;exact hh;exact ht
  have hc : ∀ i, a i ≤ n := by intro i;unfold a;split;exact h₁;exact h₂
  have hu : ∀ i x, |u i x| ≤ 1 := by intro i;unfold u;split;exact cube.mp hf;exact cube.mp hg
  simpa only [Fintype.prod_bool,a,u,↓reduceIte,Bool.false_eq_true] using H a ha hc u hu χ hχ hi

lemma TwoTest.join [NeZero X] {p r s : ZMod X → ℝ} (h₁ : TwoTest T d h t K (p-r) (ε/2))
    (h₂ : TwoTest T d h t K (r-s) (ε/2)) :
    TwoTest T d h t K (p-s) ε := by
  intro f hf g hg χ hχ hi
  have H := h₁ f hf g hg χ hχ hi
  have H' := h₂ f hf g hg χ hχ hi
  simp only [Pi.sub_apply,sub_mul,expect_sub_distrib] at H H' ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add H H').trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- MergeShared -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

lemma shared_wheel (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hk : 2*exponent (Vertex Bool) < K) (r : ℕ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      TwoTest (wheel r.factorial) d h t K (blanket Bool n N-wheelRaw q _) ε := by
  have hp : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hk
  filter_upwards [masked_change (I:=Bool) hd hp (half_pos he) (wheel_pos (Nat.factorial_pos r)),
    eventually_ge_atTop h,eventually_ge_atTop t] with q hq h₁ h₂
  filter_upwards [adjusted_strong hd hk (half_pos he),eventually_ge_atTop q,
    eventually_ge_atTop r] with n hn h₃ h₄
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hdil.eventually (hq n h₃)] with N hN hX
  intro _
  apply TwoTest.join (r:=wheelRaw n _)
  · refine to_two _ hh ht (h₁.trans h₃) (h₂.trans h₃) ?_
    intro a ha hc u hu χ hχ hi
    have h' := hN (fun i _ => a i) (fun i _ => ha i) (fun i _ => hc i) u hu
      χ hχ (inv_widen (wheel_chain h₄) hi)
    simp only [Pi.sub_apply,wheelRaw_eq]
    exact h'
  · refine to_two _ hh ht h₁ h₂ ?_
    exact hX (dvd_mul_right ..)


end
end Linnik2.Cubes.Full.Half

end

/- MergeSlide -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

lemma ProbeShape.slide (hf : ProbeShape X d h K T₀ f) (y : ZMod X) :
    ∃ u ∈ Cube (ZMod X) 1, ∃ χ ∈ Cube (ZMod X) 1, Invariant (wheel T₀.index.factorial) χ ∧
    ∀ x, f (x+y) = T₀.radius*(χ x*strideTest X d K h u x) := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  let a := fun x => u (x+y)
  have hr := T₀.pos
  refine ⟨T₀.radius⁻¹ • a,cube.mpr ?_,fun x => χ (x+y),cube.mpr fun x => cube.mp hχ _,?_,?_⟩
  · intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one];exact cube.mp hu _)
  · intro x z
    dsimp only
    rw [add_right_comm]
    exact hi _ _
  intro x
  rw [Pi.mul_apply,strideTest_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm T₀.radius,
    mul_inv_cancel_left₀ hr.ne']
  exact congrArg (χ (x+y) * ·) (full_move (fun _ : Fin K => h) u x y d).symm

lemma TwoTest.slides [NeZero X] {p : ZMod X → ℝ}
    (hp : TwoTest (wheel (max T₀.index T₁.index).factorial) d h t K p
      (ε/(T₀.radius*T₁.radius)))
    (hf : ProbeShape X d h K T₀ f) (hg : ProbeShape X d t K T₁ g) (y z : ZMod X) :
    |𝔼 x, p x * (f (x+y)*g (x+z))| ≤ ε := by
  obtain ⟨u,hu,χ,hχ,hi,hf⟩ := hf.slide y
  obtain ⟨v,hv,ψ,hψ,hj,hg⟩ := hg.slide z
  have hs := hp u hu v hv (χ*ψ) (by simpa only [one_mul] using cube_mult hχ hψ)
    (inv_times (inv_widen (wheel_chain (le_max_left ..)) hi)
      (inv_widen (wheel_chain (le_max_right ..)) hj))
  have hr := mul_pos T₀.pos T₁.pos
  have h' := (mul_le_mul_of_nonneg_left hs hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')
  refine le_trans (le_of_eq ?_) h'
  rw [←abs_of_pos hr,←abs_mul,mul_expect]
  refine congrArg abs (expect_congr rfl ?_)
  intro x _
  rw [hf,hg,Pi.mul_apply]
  ring


end
end Linnik2.Cubes.Full.Half

end

/- MergeJoint -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

lemma TwoTest.exchange [NeZero X] [Nonempty J] {p r : ZMod X → ℝ}
    (hp : TwoTest (wheel (max T₀.index T₁.index).factorial) d h t K (p-r)
      (ε/(T₀.radius*T₁.radius)))
    (hf : ProbeShape X d h K T₀ f) (hg : ProbeShape X d t K T₁ g) (a b : J → ZMod X) :
    |joint p a b f g - joint r a b f g| ≤ ε := by
  have h₁ := expect_le_expect (s:=(univ : Finset J)) fun i _ => hp.slides hf hg (a i) (b i)
  rw [expect_const univ_nonempty] at h₁
  have h₂ := (abs_expect_le _ _).trans h₁
  rw [expect_comm] at h₂
  simpa only [joint,Pi.sub_apply,sub_mul,expect_sub_distrib] using h₂

def cover : FieldAt := fun x => blanket Bool x.level x.period
def localBase (q : ℕ) : FieldAt := fun x => wheelRaw q x.modulus

lemma Run.exchange (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hk : 2*exponent (Vertex Bool) < K) (T₀ T₁ : Envelope) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models, ∀ f g : x.Func, ProbeShape x.modulus d h K T₀ f →
      ProbeShape x.modulus d t K T₁ g → ∀ a b : Fin (Skew.Band.Mean.span d x.modulus) → x.Space,
      |joint (cover x) a b f g - joint (localBase q x) a b f g| ≤ ε := by
  filter_upwards [shared_wheel hd hh ht hk (max T₀.index T₁.index)
    (div_pos he (mul_pos T₀.pos T₁.pos))] with q hq
  filter_upwards [o.sitewise (P:=fun n N [_] => TwoTest
    (wheel (max T₀.index T₁.index).factorial) d h t K
      (blanket Bool n N-wheelRaw q _) (ε/(T₀.radius*T₁.radius))) hq,o.span hd] with x hx h₀
  let : NeZero (Skew.Band.Mean.span d x.modulus) := ⟨h₀.ne'⟩
  intro f g hf hg a b
  exact hx.exchange hf hg a b


end
end Linnik2.Cubes.Full.Half

end

/- MergeWindow -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

omit [NeZero N] in
lemma duo_power (k : ℕ) (hk : k ≤ degree Bool) (hy : 0 < smallCut Bool N) :
    smallCut Bool N ^ k ≤ N := by
  have h : smallCut Bool N ^ degree Bool ≤ N := Nat.pow_nthRoot_le (Or.inl (by unfold degree;positivity))
  exact (Nat.pow_le_pow_right hy hk).trans h

lemma duo_window (hd : 0 < d) (h : ℕ) :
    ∃ j : ℕ, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
      Window h j (d*span d (wheel n.factorial*N)) n.factorial (smallCut Bool N) N ampPrice := by
  obtain ⟨j,hj,h₀⟩ := ((Strong.rows_ready (by decide : 0 < 16)).and
    (eventually_ge_atTop h)).exists
  refine ⟨j,?_⟩
  intro n
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := dilation hw
  have hl : Tendsto (fun X => d*span d X) atTop atTop := (dilation hd).comp (span_grows hd)
  filter_upwards [ht.eventually (hl.eventually hj),amp_version hd hw Bool,
    ht.eventually (amp_inside hd h),ht.eventually (span_capacity hd),
    (cut_grows Bool).eventually_ge_atTop (wheel n.factorial)] with N h₁ h₂ h₃ h₄ h₅
  have hy := hw.trans_le h₅
  refine ⟨h₁,h₀,ampPrice_pos,h₂,h₃,h₄.trans ?_,hb,h₅,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hd) 2)
  rw [←pow_mul]
  have he : 640 * (4 * 8) ≤ degree Bool := by unfold degree;omega
  exact duo_power _ he hy


end
end Linnik2.Cubes.Full.Half

end

/- MergeMarginal -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

def marginal (d h r : ℕ) [NeZero X] (f : ZMod X → ℝ) :=
  𝔼 x, shift (-(ray X d h)) f x ^ r

lemma marginal_nn [NeZero X] (hf : ∀ x, 0 ≤ f x) (d h r : ℕ) : 0 ≤ marginal d h r f :=
  expect_nonneg fun _ _ => pow_nonneg (shift_positive _ hf _) r

lemma sparse_moment (hd : 0 < d) (hh : 0 < h) [NeZero (span d (wheel n.factorial*N))]
    (hg : Window (2*h) q (d*span d (wheel n.factorial*N)) n.factorial y N ampPrice)
    (hr : r ≤ 8) (b : Bool) :
    marginal d h r (Strong.source (N:=N) b n.factorial y) ≤
      d^r * marginalBound q.factorial r ampPrice := by
  let : NeZero (d*span d (wheel n.factorial*N)) := ⟨(Nat.mul_pos hd (NeZero.pos _)).ne'⟩
  have hz := hg.moment (Nat.mul_pos (by decide : 0 < 2) hh) le_rfl hr b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (shift_positive _ (Strong.source_nn b n.factorial y) _) (sparse_major hd
    (Strong.source_nn b n.factorial y) h x) r

theorem duo_marginal (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      marginal d h r (blanket Bool n N) ≤ D ∧
      marginal d h r (wheelRaw n (wheel n.factorial*N)) ≤ D := by
  obtain ⟨q,hq⟩ := duo_window hd (2*h)
  let D := (d:ℝ)^r * marginalBound q.factorial r ampPrice
  refine ⟨|D|+1,by positivity,?_⟩
  intro n
  have hw := wheel_pos (Nat.factorial_pos n)
  filter_upwards [hq n,(dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hl
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hu : D ≤ |D|+1 := (le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)
  rw [show wheelRaw n (wheel n.factorial*N) = omegaW n.factorial from funext wheelRaw_eq]
  exact ⟨(sparse_moment hd hh hN hr true).trans hu,(sparse_moment hd hh hN hr false).trans hu⟩


end
end Linnik2.Cubes.Full.Half

end

/- MergeUniform -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling

lemma Run.supports (o : Run s (k+1) l η) :
    ∀ᶠ x in o.models, ∀ y, 0 ≤ cover x y ∧ P x.modulus y ≤ toll Bool * cover x y := by
  exact o.sitewise (P:=fun n N [_] => ∀ y : Dom n N, 0 ≤ blanket Bool n N y ∧
    P _ y ≤ toll Bool * blanket Bool n N y) (Eventually.of_forall (prime_control Bool))

lemma Run.marginals (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, ∀ᶠ x in o.models,
      marginal d h r (cover x) ≤ D ∧ marginal d h r (localBase q x) ≤ D := by
  obtain ⟨D,hD,hm⟩ := duo_marginal hd hh hr
  refine ⟨D,hD,fun q => ?_⟩
  have h₀ := eventually_quotient (W:=wheel q.factorial)
    (P:=fun X => ∀ [NeZero X], marginal d h r (wheelRaw q X) ≤ D) (by
      filter_upwards [hm q,eventually_ge_atTop 1] with N hN hp
      let : NeZero N := ⟨by omega⟩
      intro _
      exact hN.2)
  filter_upwards [o.tends.eventually_ge_atTop q,o.space_tends.eventually h₀,
    o.sitewise (P:=fun n N [_] => marginal d h r (blanket Bool n N) ≤ D ∧
      marginal d h r (wheelRaw n (wheel n.factorial*N)) ≤ D) (Eventually.of_forall hm)]
    with x hx h₁ h₂
  exact ⟨h₂.1,h₁ ((wheel_chain hx).trans (dvd_mul_right ..))⟩


end
end Linnik2.Cubes.Full.Half

end

/- MergePrice -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling
variable {A₀ A₁ : ℝ}

def sideCost (d h t : ℕ) [NeZero X] (p f : ZMod X → ℝ) :=
  Price p (ray X d h) (ray X d t) f

lemma sideCost_le [NeZero X] {p : ZMod X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hA : 0 < A) (hB : 0 < D) (he : 0 < ε)
    (h₁ : marginal d h 2 p ≤ A) (h₂ : marginal d t 3 p ≤ D) (h₃ : (𝔼 x, f x ^ 8) ≤ ε) :
    sideCost d h t p f ≤ (1+A*ε*D^2)^8 := by
  have h₀ : 1 ≤ (1+A*ε*D^2) := le_add_of_nonneg_right (by positivity)
  refine le_trans (b:=A*ε*D^2) ?_ ((le_add_of_nonneg_left zero_le_one).trans ?_)
  · exact mul_le_mul (mul_le_mul h₁ h₃ (expect_nonneg fun _ _ => by positivity) hA.le)
      (pow_le_pow_left₀ (marginal_nn hp ..) h₂ 2) (sq_nonneg _) (by positivity)
  exact le_self_pow₀ h₀ (by decide)

lemma Run.prices (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, ∀ᶠ x in o.models, ∀ f : x.Func, (𝔼 z, f z ^ 8) ≤ ε →
    sideCost d h t (cover x) f ≤ A^8 ∧ sideCost d h t (localBase q x) f ≤ A^8 := by
  obtain ⟨B,hB,h₁⟩ := o.marginals hd hh (by decide : 2 ≤ 8)
  obtain ⟨D,hD,h₂⟩ := o.marginals hd ht (by decide : 3 ≤ 8)
  refine ⟨1+B*ε*D^2,by positivity,fun q => ?_⟩
  filter_upwards [o.supports,h₁ q,h₂ q] with x hx hy hz
  intro f hf
  exact ⟨sideCost_le (fun z => (hx z).1) hB hD he hy.1 hz.1 hf,
    sideCost_le (raw_nn q _) hB hD he hy.2 hz.2 hf⟩


end
end Linnik2.Cubes.Full.Half

end

/- MergeOpposite -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling
variable {A₀ A₁ : ℝ}

lemma ProbeShape.eighth [NeZero X] [NeZero (span d X)] (hf : ProbeShape X d h K T₀ f) :
    (𝔼 x, f x ^ 8) ≤ T₀.radius ^ 8 := by
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ZMod X)) (T₀.radius^8)]
  refine expect_le_expect fun x _ => ?_
  rw [←Even.pow_abs (show Even 8 by decide)]
  exact pow_le_pow_left₀ (abs_nonneg _) (cube.mp hf.bound x) _

lemma inv_turn {v : ZMod X → ℝ} (hv : Invariant T v) (c : ZMod X) : Invariant T (turn c v) := by
  intro x z
  simp only [turn]
  rw [show c-(x+↑T*z) = c-x+↑T*(-z) by ring]
  exact hv _ _

lemma RaySmooth.opposite_deep (hY : RaySmooth o d h Y) (hd : 0 < d) (α : Origin) :
    DeepShape o d h (opposite α Y) := by
  constructor
  intro K ε he
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨T₀,hT⟩ := hY _ hδ
  obtain ⟨D,hD,h₁⟩ := direct_image K T₀.pos hδ
  refine ⟨⟨T₀.index,D,D,hD,hD⟩,?_⟩
  filter_upwards [hT,o.span hd] with x hx h₀
  let : NeZero (span d x.modulus) := ⟨h₀.ne'⟩
  obtain ⟨f,hf,χ,hχ,hi,hc⟩ := hx
  let a := ray x.modulus d h
  obtain ⟨u,hu,h₂⟩ := h₁ a _ (turn_cube (α x) hf)
  have h₃ := wsize_damp (t:=(1 : x.Func)) (fun _ => zero_le_one) (turn_cube (α x) hχ)
    (shift a (turn (α x) f) - (shift a)^[K] u)
  rw [wsize_one,wsize_one,mul_sub] at h₃
  have h' := (turn_size (α x) _).le.trans ((size_flip _ _).le.trans hc)
  change Model.size (opposite α Y x-turn (α x) χ*turn (α x) (shift (-a) f)) ≤ ε/4 at h'
  rw [turn_shift] at h'
  refine ⟨_,⟨_,hu,_,turn_cube (α x) hχ,inv_turn hi _,rfl⟩,?_⟩
  rw [ray_step]
  exact (size_break _ _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left h' zero_le_two)
    (mul_le_mul_of_nonneg_left (h₃.trans h₂) zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- MergeTransfer -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling
variable {A₀ A₁ : ℝ}

def jointAt (d h b : ℕ) (p f g : FieldAt) (x : Sample) : ℝ :=
  joint (p x) (ray x.modulus d h) (ray x.modulus d b) (f x) (g x)

theorem double_transfer (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (hY : DeepShape o d h Y) (hm : HasMoment o Y 8) (hZ : DeepShape o d t Y')
    (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models,
      |jointAt d h b cover Y Y' x - jointAt d h b (localBase q) Y Y' x| ≤ ε := by
  obtain ⟨K,hK⟩ := exists_gt (2*exponent (Vertex Bool))
  obtain ⟨L,hL,h₀⟩ := hm
  obtain ⟨A,hA,h₁⟩ := o.prices hd hh hb hL
  let δ := (ε/8)/A
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨T₁,hT₁⟩ := hZ.close K (δ^2) (by positivity)
  obtain ⟨D,hD,h₂⟩ := o.prices hd hb hh (pow_pos T₁.pos 8)
  let κ := (ε/8)/D
  have hκ : 0 < κ := by unfold κ;positivity
  obtain ⟨T₀,hT₀⟩ := hY.close K (κ^2) (by positivity)
  filter_upwards [o.exchange hd hh ht hK T₀ T₁ (half_pos he)] with q hq
  filter_upwards [h₀,h₁ q,h₂ q,hT₀,hT₁,hq,o.supports,o.span hd] with x hm h₁ h₂ hf hg hc hp hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  obtain ⟨hf₁,hf₂⟩ := h₁ _ hm
  obtain ⟨hg₁,hg₂⟩ := h₂ _ hg.eighth
  have h' := hc f g hf hg (ray _ d h) (ray _ d b)
  refine (Coupling.transfer (f:=Y x) ⟨fun z => (hp z).1,hf₁,hg₁⟩
    ⟨raw_nn q _,hf₂,hg₂⟩ hA.le hD.le hδ.le hκ.le hf' hg' h').trans_eq ?_
  unfold δ κ
  rw [mul_div_cancel₀ _ hA.ne',mul_div_cancel₀ _ hD.ne']
  ring


end
end Linnik2.Cubes.Full.Half

end

/- MergeFade -/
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
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}
variable {L A c θ κ : ℝ} {χ₀ : Dom n N → ℝ}
variable {Ξ Ψ : Type*} {p : Ξ → Demand} {Goal : ℕ → ℕ → Prop}
variable {𝒰 : Ultrafilter Site} {P₀ : Sample → Prop}
variable {o : Run s (k+1) l η}
variable {Y Y' : FieldAt} {T₀ : Envelope}
variable {Y₀ Y₁ Y₂ : FieldAt}
variable {g₀ g₁ g₂ : Sample → ℝ}
variable {α₀ : Origin} {T₁ : Envelope}
open Coupling
variable {A₀ A₁ : ℝ}

lemma Fades.bound (hf : Fades o g₀) (h₁ : ∀ᶠ x in o.models, 0 ≤ g₁ x ∧ g₁ x ≤ R*g₀ x) :
    Fades o g₁ := by
  intro ε he
  have h := hf _ (div_pos he (show 0 < |R|+1 by positivity))
  filter_upwards [h,h₁] with x hx hy
  rw [abs_of_nonneg hy.1]
  refine hy.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity)).mp hx)

lemma Fades.vary {f : ℕ → Sample → ℝ} (hf : ∀ q, Fades o (f q))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models, |g₁ x-f q x| ≤ ε) :
    Fades o g₁ := by
  intro ε he
  obtain ⟨q,hq⟩ := (h _ (half_pos he)).exists
  filter_upwards [hq,hf q _ (half_pos he)] with x hx hy
  have h' := abs_sub_le (g₁ x) (f q x) 0
  rw [sub_zero,sub_zero] at h'
  exact h'.trans ((add_le_add hx hy).trans_eq (add_halves _))

lemma joint_pos {p f g : ZMod X → ℝ} [NeZero X] (hp : ∀ x, 0 ≤ p x)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (a b : J → ZMod X) :
    0 ≤ joint p a b f g := expect_nonneg fun x _ => expect_nonneg fun _ _ =>
      mul_nonneg (hp x) (mul_nonneg (hf _) (hg _))

lemma ray_diff (X d h j : ℕ) : ray X d (h+j) - ray X d h = ray X d j := by
  funext i
  simp only [Pi.sub_apply,ray,add_mul,Nat.cast_add,add_sub_cancel_left]


end
end Linnik2.Cubes.Full.Half

end
