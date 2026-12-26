import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U13
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger014 for the common LinnikFiveUnconditional environment.

/- StrongFull -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

/-- Full cyclic estimate with all exponents in 1,…,M n!, including repeats.
The coefficient and periodic cutoff are held fixed when the exponents are averaged. -/
theorem deep_test [Nonempty I]
    (h : Prepared I n.factorial M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Bounds I n.factorial M m N y (n*2^n.factorial))
    (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k) (hc : ∀ i k, a i k ≤ n)
    (u : I → ZMod (wheel n.factorial*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel n.factorial, |v r| ≤ 1) :
    |𝔼 x, (major n.factorial y x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, dyads (M*n.factorial) (a i) (u i) x)| ≤ R^Fintype.card I * σ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  simp only [decompose]
  exact period_test h hs hR g _ (valid_labels a ha hc) u hu v hv

theorem setup (I : Type*) [Fintype I] [DecidableEq I] (hm : 2*Sieve.Shell.exponent (Vertex I) < m)
    (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      Prepared I n.factorial M m y (σ^(2^Fintype.card I)) :=
  obtainable I hm (pow_pos hs _)


end
end Linnik2.Cubes.Full.Strong

end

/- StrongUniform -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

variable {ε : ℝ}

theorem uniformly (I : Type*) [Fintype I] [DecidableEq I] (hm : 2*exponent (Vertex I) < m)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M₀ y₀ : ℕ, ∀ M ≥ M₀, ∀ y ≥ y₀,
      Prepared I n.factorial M m y ε := by
  obtain ⟨z₀,h⟩ := Words.bounded I hm he
  filter_upwards [h] with n hn
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp (hn.and (eventually_ge_atTop (m+1)))
  obtain ⟨y₀,h₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop z₀).and (good_eventually (Nat.factorial_pos n)))
  refine ⟨M₀,y₀,?_⟩
  intro M hM₀ y hy₀
  obtain ⟨hM,hp⟩ := h₀ M hM₀
  obtain ⟨h1,h2⟩ := h₁ y hy₀
  refine ⟨h2,hp,?_⟩
  intro N _ C g d l r
  have p := h2.2.2.1
  have sz : (y^640)^(4*Fintype.card (Vertex I)+1) ≤ N := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0<y)
      (show 640 * (4 * Fintype.card (Vertex I) + 1) ≤ degree I by unfold degree;omega)).trans g.lower
  have c : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans ((Nat.le_self_pow (by unfold degree;positivity : degree I ≠ 0) y).trans
      (g.lower.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans g.room)))
  have grow (t : ℕ) (ht : t ≠ 0) : z₀ ≤ y^t := h1.trans (Nat.le_self_pow ht y)
  exact hM N y (zero_lt_one.trans p) (grow 640 (by decide)) _
    (fun v => AP.top v) (band_out _ _) c sz _ (Words.frame y l g.short g.room)
      (target n.factorial y r)


end
end Linnik2.Cubes.Full.Strong

end

/- RiverDepth -/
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

def smallCut (I : Type*) [Fintype I] (N : ℕ) := Nat.nthRoot (degree I) N

omit [DecidableEq I] in
lemma degree_floor : 3 ≤ degree I := by unfold degree;omega

lemma cut_grows (I : Type*) [Fintype I] : Tendsto (smallCut I) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_ge_atTop (A^degree I)] with N h
  exact (Nat.le_nthRoot_iff (by unfold degree;positivity : degree I ≠ 0)).mpr h

omit [DecidableEq I] [NeZero N] in
lemma cut_le (hx : 1 ≤ X) (hN : N ≤ X) : smallCut I N ≤ limit X := by
  have hD := degree_floor (I:=I)
  have h₁ : smallCut I N ^ degree I ≤ X := (Nat.pow_nthRoot_le (Or.inl (by omega))).trans hN
  by_cases h : 0 < smallCut I N
  · have h₂ := (Nat.pow_le_pow_right h hD).trans h₁
    refine Nat.le_succ_of_le (Nat.le_floor ?_)
    have h₃ : (0:ℝ) < X := by positivity
    have ha : ((smallCut I N:ℝ))^3 ≤ X := by exact_mod_cast h₂
    apply (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [←exp_nat_mul]
    refine ha.trans ?_
    conv_lhs => rw [←exp_log h₃]
    exact exp_le_exp.mpr (by push_cast;linarith only [log_natCast_nonneg X])
  exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)


end
end Linnik2.Cubes.Full.Half

end

/- RiverBound -/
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

theorem fit_strong (I : Type*) [Fintype I] (hW : 1 ≤ W) (hB : 0 < B) (C m : ℕ) :
    ∀ᶠ N : ℕ in atTop, Strong.Bounds I B (span B (W*N)) m N (smallCut I N) C := by
  let k := Fintype.card I*((m+1)*C)
  have u := power_fit (W:=W) (k:ℝ) (by norm_num : (0.05:ℝ) < 1)
  filter_upwards [(dilation hW).eventually (span_capacity hB),eventually_ge_atTop 1,u]
    with N h hn h₁
  have hx : 1 ≤ W*N := Nat.mul_pos hW hn
  have hd : degree I ≠ 0 := by unfold degree;positivity
  refine ⟨(Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hW)).trans h,?_,
    Nat.pow_nthRoot_le (Or.inl hd), Nat.lt_pow_nthRoot_add_one hd N⟩
  rw [← mul_assoc (m+1),← mul_assoc]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [rpow_one] at h₁
  exact (mul_le_mul_of_nonneg_left (span_level hB hx) (Nat.cast_nonneg k)).trans_lt h₁


end
end Linnik2.Cubes.Full.Half

end

/- RiverBudget -/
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

def blanket (I : Type*) [Fintype I] (n N : ℕ) (x : Dom n N) := major n.factorial (smallCut I N) x

def toll (I : Type*) [Fintype I] := costFactor (powerCap I)

lemma toll_nn (I : Type*) [Fintype I] : 0 ≤ toll I := factor_pos _

theorem prime_control (I : Type*) [Fintype I] (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x : Dom n N, 0 ≤ blanket I n N x ∧
      P (wheel n.factorial*N) x ≤ toll I * blanket I n N x := by
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [fit_strong I hw hb 1 1,(cut_grows I).eventually (good_eventually hb),
    eventually_ge_atTop 1] with N hN hy hn
  intro _ x
  obtain ⟨h₁,h₂⟩ := Strong.dominate hy hN x
  refine ⟨h₁,le_trans ?_ h₂⟩
  have hc := cut_le (I:=I) (Nat.mul_pos hw hn) (Nat.le_mul_of_pos_left _ hw)
  rw [P,prime,prime]
  split
  · next h => rw [ite_eq_left ⟨h.1,hc.trans_lt h.2⟩]
  split
  · exact log_natCast_nonneg _
  exact le_rfl


end
end Linnik2.Cubes.Full.Half

end

/- RiverRaw -/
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

theorem periodic_strong [Nonempty I] (hd : 0 < d) (hk : 2*exponent (Vertex I) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, (blanket I n N x-omegaW n.factorial x) * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ε := by
  filter_upwards [Strong.uniformly I hk (pow_pos he (2^Fintype.card I))] with n hn
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  obtain ⟨M₀,y₀,hh⟩ := hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [fit_strong I hw hb (n*2^n.factorial) k,
    (dilation hw).eventually ((span_grows hb).eventually_ge_atTop M₀),
    (cut_grows I).eventually_ge_atTop y₀] with N hN h₁ h₂
  intro _ a ha hc u hu v hv hv'
  have hf := Strong.period_test (hh _ h₁ _ h₂) he.le zero_lt_one hN _
    (valid_multi hd h a ha hc) u hu (fun j => v ↑j) (fun j _ => cube.mp hv _)
  rw [one_pow,one_mul] at hf
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
  simp only [blanket,strideDepth,split_multi,h,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- RiverMass -/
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

theorem blanket_mass (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (blanket I n N-omegaW n.factorial) ≤ 3 := by
  let j := 2*exponent (Vertex I)
  filter_upwards [periodic_strong (I:=I) zero_lt_one (Nat.lt_succ_self j) zero_lt_one,
    eventually_ge_atTop 1] with n hn h
  have hb := Nat.factorial_pos n
  filter_upwards [hn n.factorial (one_mul _),prime_control I n,
    (dilation (wheel_pos hb)).eventually ((span_grows hb).eventually_ge_atTop 1)] with N hN hp hl
  intro _
  let : NeZero (strideDepth n.factorial n N) := ⟨(Nat.mul_pos hl hb).ne'⟩
  have hh := hN (fun _ _ => 1) (fun _ _ => zero_lt_one) (fun _ _ => h)
    (fun _ _ => 1) (fun _ _ => abs_one.le) (fun _ => 1) (cube.mpr fun _ => abs_one.le)
    (fun _ _ => rfl)
  simp only [probeList,expect_const univ_nonempty,prod_const_one,mul_one,
    expect_sub_distrib,wheel_mean hb] at hh
  have h₁ : (𝔼 x, (blanket I n N x + omegaW n.factorial x)) ≤ 3 := by
    rw [expect_add_distrib,wheel_mean hb]
    linarith only [(abs_le.mp hh).2]
  refine le_trans (expect_le_expect fun x _ => ?_) h₁
  have h₂ : 0 ≤ omegaW n.factorial x := scale_nn _ _
  exact (abs_sub (blanket I n N x) (omegaW n.factorial x)).trans_eq (by rw [abs_of_nonneg (hp x).1,abs_of_nonneg h₂])

lemma price_sup [NeZero X] {D : ℝ} {w' z t : ZMod X → ℝ}
    (hw : Model.mass w' ≤ D) (hz : ∀ x, |z x-t x| ≤ ε) :
    |𝔼 x, w' x * z x| ≤ |𝔼 x, w' x * t x| + D*ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (hz 0)
  refine sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  rw [←expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw he)
  rw [Model.mass,expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hz x) (abs_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- RiverGlobal -/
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

theorem adjusted_strong [Nonempty I] (hd : 0 < d) (hk : 2*exponent (Vertex I) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, (blanket I n N x-omegaW n.factorial x) * (v x *
      ∏ i, fullTest (wheel n.factorial*N) d (a i) (u i) x)| ≤ ε := by
  filter_upwards [periodic_strong (I:=I) hd hk (half_pos he), blanket_mass I,
    eventually_ge_atTop d] with n hn hm h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := ε/2/(3*Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,hm,(dilation (wheel_pos hb)).eventually hx] with N hN hw hX
  intro _ a ha hc u hu v hv hv'
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (price_sup (ε:=(Fintype.card I:ℝ)*δ) hw ?_).trans
    ((add_le_add (hN a ha hc u hu v hv hv') le_rfl).trans_eq ?_)
  · intro x
    rw [←mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv x)).trans
    have hq := short_gap univ _ _ (fun i => fullTest_bound (d:=d) (a i) (hu i) x)
      (fun i => list_cap (M:=strideDepth b n N) d (a i) (hu i) x)
      (fun i => hX.2.2 (a i) (u i) (hu i) x)
    rwa [card_univ] at hq
  unfold δ
  rw [←mul_assoc,mul_div_cancel₀ _ (by positivity),add_halves]


end
end Linnik2.Cubes.Full.Half

end

/- HyInput -/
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

abbrev Stream := ∀ n N : ℕ, Dom n N → ℝ

structure Serves (I : Type*) [Fintype I] [DecidableEq I] (Y : Stream) : Prop where
  nn : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x, 0 ≤ Y n N x
  volume : ∀ k, 2*exponent (Vertex I) < k → ∀ e : ℝ, 0 < e →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∃ V : ℕ → ZMod N → ℝ, Y n N = rebase n.factorial V ∧
        Words.Covers I n.factorial (span n.factorial (wheel n.factorial*N)) k N V e

lemma span_fit (I : Type*) [Fintype I] (hW : 1 ≤ W) (hB : 0 < B) (C m : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*N ≤ 2^((span B (W*N))^2) ∧
    Fintype.card I*((m+1)*(C*2^(B*span B (W*N)))) < N := by
  let k := Fintype.card I*((m+1)*C)
  have u := power_fit (W:=W) (k:ℝ) (by norm_num : (0.05:ℝ) < 1)
  filter_upwards [(dilation hW).eventually (span_capacity hB),eventually_ge_atTop 1,u]
    with N h hn h₁
  have hx : 1 ≤ W*N := Nat.mul_pos hW hn
  refine ⟨(Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hW)).trans h,?_⟩
  rw [← mul_assoc (m+1),← mul_assoc]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [rpow_one] at h₁
  exact (mul_le_mul_of_nonneg_left (span_level hB hx) (Nat.cast_nonneg k)).trans_lt h₁


end
end Linnik2.Cubes.Full.Half

end

/- HyPeriodic -/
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

theorem Serves.periodic (hY : Serves I Y) [Nonempty I] (hd : 0 < d) (hk : 2*exponent (Vertex I) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, (Y n N x-omegaW n.factorial x) * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ε := by
  filter_upwards [hY.volume k hk _ (pow_pos he (2^Fintype.card I))] with n hn
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit I hw hb (n*2^n.factorial) k, hn] with N hN hvol
  intro _ a ha hc u hu v hv hv'
  obtain ⟨V,eq,hh⟩ := hvol
  have hf := wide_test hb hh he.le zero_lt_one hN.2 _
    (valid_multi hd h a ha hc) u hu (fun j => v ↑j) (fun j _ => cube.mp hv _)
  rw [one_pow,one_mul] at hf
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
  simp only [eq,strideDepth,split_multi,h,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- HyAdjusted -/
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

theorem Serves.mass_bound [Nonempty I] (hY : Serves I Y) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (Y n N-omegaW n.factorial) ≤ 3 := by
  let j := 2*exponent (Vertex I)
  filter_upwards [hY.periodic zero_lt_one (Nat.lt_succ_self j) zero_lt_one,
    eventually_ge_atTop 1,hY.nn] with n hn h hy
  have hb := Nat.factorial_pos n
  filter_upwards [hn n.factorial (one_mul _),hy,
    (dilation (wheel_pos hb)).eventually ((span_grows hb).eventually_ge_atTop 1)] with N hN hp hl
  intro _
  let : NeZero (strideDepth n.factorial n N) := ⟨(Nat.mul_pos hl hb).ne'⟩
  have hh := hN (fun _ _ => 1) (fun _ _ => zero_lt_one) (fun _ _ => h)
    (fun _ _ => 1) (fun _ _ => abs_one.le) (fun _ => 1) (cube.mpr fun _ => abs_one.le)
    (fun _ _ => rfl)
  simp only [probeList,expect_const univ_nonempty,prod_const_one,mul_one,
    expect_sub_distrib,wheel_mean hb] at hh
  have h₁ : (𝔼 x, (Y n N x + omegaW n.factorial x)) ≤ 3 := by
    rw [expect_add_distrib,wheel_mean hb]
    linarith only [(abs_le.mp hh).2]
  refine le_trans (expect_le_expect fun x _ => ?_) h₁
  have h₂ : 0 ≤ omegaW n.factorial x := scale_nn _ _
  exact (abs_sub (Y n N x) (omegaW n.factorial x)).trans_eq (by rw [abs_of_nonneg (hp x),abs_of_nonneg h₂])


theorem Serves.adjusted [Nonempty I] (hY : Serves I Y) (hd : 0 < d) (hk : 2*exponent (Vertex I) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, (Y n N x-omegaW n.factorial x) * (v x *
      ∏ i, fullTest (wheel n.factorial*N) d (a i) (u i) x)| ≤ ε := by
  filter_upwards [hY.periodic hd hk (half_pos he), hY.mass_bound,
    eventually_ge_atTop d] with n hn hm h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := ε/2/(3*Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,hm,(dilation (wheel_pos hb)).eventually hx] with N hN hw hX
  intro _ a ha hc u hu v hv hv'
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (price_sup (ε:=(Fintype.card I:ℝ)*δ) hw ?_).trans
    ((add_le_add (hN a ha hc u hu v hv hv') le_rfl).trans_eq ?_)
  · intro x
    rw [←mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv x)).trans
    have hq := short_gap univ _ _ (fun i => fullTest_bound (d:=d) (a i) (hu i) x)
      (fun i => list_cap (M:=strideDepth b n N) d (a i) (hu i) x)
      (fun i => hX.2.2 (a i) (u i) (hu i) x)
    rwa [card_univ] at hq
  unfold δ
  rw [←mul_assoc,mul_div_cancel₀ _ (by positivity),add_halves]



end
end Linnik2.Cubes.Full.Half

end

/- HyCut -/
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
open Sieve.Shell.Hybrid (price)
variable {L : ℝ}

def broadY (N : ℕ) := Skew.Band.ceiling (log N) 0.24995

lemma broad_bounds : ∀ᶠ N : ℕ in atTop, 2 ≤ broadY N ∧ broadY N ≤ N ∧
    (broadY N:ℝ) ≤ (N:ℝ)^(0.24996:ℝ) ∧
    0.249955*log N ≤ log (broadY N) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 200000] with N hn ht'
  change 200000 ≤ log N at ht'
  have hx : (broadY N:ℝ) ≤ (N:ℝ)^(0.24996:ℝ) := by
    rw [show (0.24996:ℝ) = 0.24995+0.00001 by norm_num]
    exact ceiling_size hn ht' (by norm_num : (0:ℝ) ≤ 0.24995)
  have hy : broadY N ≤ N := Nat.cast_le (α:=ℝ) |>.mp (hx.trans
    (rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  obtain ⟨h₁,h₂,-⟩ := ceiling_bounds ht' (by norm_num : (0:ℝ) ≤ 0.24995)
  refine ⟨h₁,hy,hx,?_⟩
  have h := log_le_log (exp_pos _) h₂.le
  rw [log_exp,show (0.24995:ℝ)+0.000005=0.249955 by norm_num] at h
  exact h

lemma broad_grows : Tendsto broadY atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by norm_num : (0:ℝ)<0.24995+0.000005)))))
  exact Eventually.of_forall fun _ => Nat.le_succ _

omit [DecidableEq I] in
lemma broad_depth (hL : 0 ≤ L)
    (hs : 0.24996*L*Fintype.card (Slot (Vertex I)) ≤ (0.99994:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      works (Vertex I) N ⌊(broadY N:ℝ)^L⌋₊ := by
  filter_upwards [broad_bounds,eventually_ge_atTop 1] with N hy hn
  have hr := (Nat.floor_le (by positivity : (0:ℝ) ≤ (broadY N:ℝ)^L)).trans
    (rpow_le_rpow (Nat.cast_nonneg _) hy.2.2.1 hL)
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)
  rw [←rpow_mul (Nat.cast_nonneg _),←rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs


end
end Linnik2.Cubes.Full.Half

end

/- HyRecipe -/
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

abbrev Recipe := ∀ S : Sieve.Shell.Band, ℕ → Finset (Finset S.Idx)

def furnish (F : Recipe) : Stream := fun n N =>
  let B := n.factorial
  let y := broadY N
  rebase B (lattice B y (F (band B y) y) N)

variable {F : Recipe}

structure Ready (F : Recipe) (L D : ℝ) : Prop where
  cost : 1 ≤ D
  pos : 0 ≤ L
  zero : ∀ S y, 1 ≤ y → ∅ ∈ F S y
  bounds : ∀ S y, 1 ≤ y → (∀ p, S.num p ≤ y) → ∀ A ∈ F S y,
    (↑(∏ p ∈ A, S.num p):ℝ) ≤ (y:ℝ)^L
  ratio : ∀ B : ℕ, 0 < B → ∀ᶠ y : ℕ in atTop,
    (∏ p, (band B y).muler p) ≤ D * Hybrid.price _ (F (band B y) y)

theorem Ready.serves (hF : Ready F L D)
    (he : 0.24996*L*Fintype.card (Slot (Vertex I)) ≤ (0.99994:ℝ)) :
    Serves I (furnish F) := by
  constructor
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [broad_bounds] with N hn
    intro _ x
    unfold furnish rebase lift
    have hh : 1 ≤ broadY N := le_trans (by decide) hn.1
    exact mul_nonneg (scale_nn _ _)
      (div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band ..).law (hF.zero _ _ hh))))
  intro m hm ε hε
  filter_upwards [general I hm hε hF.cost] with n hg
  obtain ⟨M₀,N₀,hg⟩ := hg
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit I hw hb 1 m, (dilation hw).eventually ((span_grows hb).eventually_ge_atTop M₀),
    eventually_ge_atTop N₀,broad_grows.eventually (hF.ratio _ hb),broad_bounds,
    broad_depth hF.pos he] with N hc hM hN hh hy hv
  intro _
  have hh' : 1 ≤ broadY N := le_trans (by decide) hy.1
  refine ⟨_,rfl,hg _ hM N hN hc.1 _ hy.2.1 _ hv _ ?_ (hF.zero _ _ hh') hh⟩
  intro A ha
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Nat.le_floor
    (hF.bounds _ _ hh' (fun p => top p) _ ha)⟩


end
end Linnik2.Cubes.Full.Half

end

/- HyPlan -/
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

structure Setting where
  width : ℕ
  first : ℕ
  pos : 0 < width
  cost : 20*uniformK/width ≤ 0.00001
  deep : width*Bins.carry first ≤ 0.00001

theorem choose_setting : Nonempty Setting := by
  have lim := (tendsto_const_nhds (x:=20*uniformK)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : 0 < (0.00001:ℝ) := by norm_num
  obtain ⟨K,hK,g⟩ := ((eventually_ge_atTop (1:ℕ)).and (lim.eventually (ge_mem_nhds he))).exists
  obtain ⟨k,hk⟩ := ((Hybrid.carry_limit K).eventually (ge_mem_nhds he)).exists
  exact ⟨K,k,hK,g,hk⟩

namespace Setting
variable (p : Setting) {j : ℕ}

def firstPart : Recipe := fun S y => Hybrid.total S y p.width p.first
def leftPart (j : ℕ) : Recipe := fun S y => Hybrid.rest S y p.width j

lemma fit : Ready p.firstPart (1+p.width*Bins.carry p.first) (2*uniformK) := by
  refine ⟨by linarith only [K_one],by unfold Bins.carry;positivity,
    fun S _ hy => Hybrid.include_zero S hy _ _,fun _ _ hy h _ => Hybrid.cost_of_total hy h,?_⟩
  intro B hB
  filter_upwards [sharp_mass hB] with y hy
  exact Hybrid.large_mass p.pos (fun _ => top _) (by linarith only [p.cost]) hy _

lemma fit_tail (hj : p.first ≤ j) :
    Ready (p.leftPart j) (p.width*Bins.carry j) (2*uniformK*exp (40*j)) := by
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith only [K_one]) (one_le_exp_iff.mpr
    (by positivity)),by unfold Bins.carry;positivity,fun S y _ => Hybrid.tail_zero S y _ _,
    fun _ _ hy h _ => Hybrid.cost_of_tail hy h,?_⟩
  intro B hB
  filter_upwards [p.fit.ratio _ hB] with y hy
  exact Hybrid.rest_mass (fun _ => top _) hj hy

end Setting


end
end Linnik2.Cubes.Full.Half

end

/- HyReady -/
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

namespace Setting
variable (p : Setting)

def wide := furnish p.firstPart
def narrow (j : ℕ) := furnish (p.leftPart j)

theorem linear (I : Type*) [Fintype I] [DecidableEq I] [Unique I] :
    Serves I p.wide := by
  apply p.fit.serves
  have h : Fintype.card (Slot (Vertex I)) = 4 := by
    simp only [Slot,Vertex,Fintype.card_prod,Fintype.card_coe,card_powerset,card_univ,
      Fintype.card_unique,Fintype.card_bool]
    norm_num
  rw [h]
  push_cast
  linarith only [p.deep]

theorem arbitrary (I : Type*) [Fintype I] [DecidableEq I] :
    ∀ᶠ j : ℕ in atTop, p.first ≤ j ∧ Serves I (p.narrow j) := by
  have h := (((Hybrid.carry_limit p.width).const_mul (0.24996:ℝ)).mul_const
    (Fintype.card (Slot (Vertex I)):ℝ))
  rw [mul_zero,zero_mul] at h
  filter_upwards [eventually_ge_atTop p.first,h.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.99994))] with j hj hv
  exact ⟨hj,(p.fit_tail hj).serves hv⟩

end Setting


end
end Linnik2.Cubes.Full.Half

end

/- HyHeight -/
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

namespace Setting
variable (p : Setting) {j : ℕ}

theorem height (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 ≤ broadY N ∧ wheel B ≤ broadY N ∧
    wheel B*N ≤ broadY N ^ 5 ∧ broadY N ≤ limit (wheel B*N) ∧
    log (wheel B*N : ℕ) ≤ 4.001 *
      (residueMass B * Hybrid.price _ (p.firstPart (band B (broadY N)) (broadY N))) := by
  obtain ⟨C,hC,hc⟩ := profile_approx hB
  have w₀ := wheel_pos hB
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,broad_bounds,broad_grows.eventually_ge_atTop (wheel B),
    broad_grows.eventually (sharp_mass hB),
    hl.eventually_ge_atTop (200000*(1+C+log (wheel B)))] with N hn hy hw hs hm
  have hlog : log (↑(wheel B*N : ℕ)) = log (wheel B)+log N := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change 200000*(1+C+log (wheel B)) ≤ log N at hm
  have hnn := log_natCast_nonneg (wheel B)
  have hw' := hy.2.2.2
  refine ⟨hn,hy.1,hw,?_,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply (log_le_log_iff (by positivity) (by have := hy.1;positivity)).mp
    rw [hlog,Nat.cast_pow,log_pow]
    push_cast
    linarith only [hm,hw',hC,hnn]
  · have h := (ceiling_bounds (show 200000 ≤ log (↑(wheel B*N : ℕ)) by
      linarith only [hm,hC,hlog,hnn]) (by norm_num : (0:ℝ) ≤ 0.4748)).2.1
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ h.le
    apply hy.2.2.1.trans
    rw [rpow_def_of_pos (by positivity),exp_le_exp]
    linarith only [hm,hC,hlog,hnn]
  · have he := Hybrid.strong_price p.pos (fun _ => top _) p.cost hs p.first
    rw [Hybrid.price,mass_id] at he
    have t := mul_le_mul_of_nonneg_left he (zero_le_one.trans (residue_ge B))
    rw [mul_left_comm (residueMass B)] at t
    have q := (abs_le.mp (hc _ (w₀.trans_le hw))).1
    unfold firstPart Hybrid.price
    linarith only [t,q,hlog,hm,hC,hw',hnn]

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- HyPrime -/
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

namespace Setting
variable (p : Setting) {j : ℕ}
omit [NeZero N] in
lemma prime_lattice (F : Recipe) {x : ZMod N} (hp : (r+wheel B*x.val).Prime)
    (hy : y < r+wheel B*x.val) :
    lattice B y (F (band B y) y) N r x = Hybrid.price _ (F (band B y) y) := by
  let S := band B y
  have t : poly S.muler (F S y) (AP.target B y r) (sample S.num x) =
      Shell.mass (Rings S.num) S.muler (F S y) :=
    sum_congr rfl fun _ _ => prod_congr rfl fun p _ =>
      col_off (S.muler p) (AP.off hp hy p)
  rw [Words.lattice,Sieve.Shell.Band.layer,squareWeight,t,sq,mul_self_div_self]

theorem prime_dom (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      P (wheel n.factorial*N) x ≤ 4.001 * p.wide n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  filter_upwards [p.height hb] with N h
  obtain ⟨_,hy,hb',_,hl,hv⟩ := h
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := broadY N
  change P _ (embed (wheel B) r.val t) ≤ 4.001 *
    rebase B (lattice B y (p.firstPart (band B y) y) N) (embed (wheel B) r.val t)
  rw [rebase,lift_embed _ r.isLt,P,prime,embed_id r.isLt]
  split
  next hp =>
    have hs : y < r.val+wheel B*t.val := hl.trans_lt hp.2
    have hc : (wheel B).Coprime (r.val+wheel B*t.val) :=
      (hp.1.coprime_iff_not_dvd.mpr fun h =>
        (hb'.trans_lt hs).not_ge (Nat.le_of_dvd hw h)).symm
    have hc' : (wheel B).Coprime r.val := by simpa using hc
    rw [prime_lattice p.firstPart hp.1 hs,scale,ite_eq_left hc']
    apply le_trans _ hv
    have e := (embed (wheel B) r.val t).val_lt
    rw [embed_id r.isLt] at e
    exact log_le_log (Nat.cast_pos.mpr hp.1.pos) (Nat.cast_le.mpr e.le)
  exact mul_nonneg (by norm_num) (mul_nonneg (scale_nn ..) (div_nonneg (sq_nonneg _)
    (zero_le_one.trans (mass_lower (band ..).law (p.fit.zero _ y ((by decide : 1 ≤ 2).trans hy))))))

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- HyTail -/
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

namespace Setting
variable (p : Setting) {j : ℕ}

def fee (j : ℕ) := exp (40*(j:ℝ)+(↑(5*2^j:ℕ):ℝ))^2

lemma fee_pos (j : ℕ) : 0 < fee j := by unfold fee; positivity

lemma wide_le (hj : p.first ≤ j) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      p.wide n N x ≤ fee j * p.narrow j n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  filter_upwards [p.height hb] with N h
  obtain ⟨_,hy,_,hw',-⟩ := h
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := broadY N
  change rebase B (lattice B y (p.firstPart (band B y) y) N) (embed (wheel B) r.val t) ≤
    fee j * rebase B (lattice B y (p.leftPart j (band B y) y) N) (embed (wheel B) r.val t)
  rw [rebase,lift_embed _ r.isLt,rebase,lift_embed _ r.isLt,mul_left_comm (fee j)]
  by_cases h₀ : 0 < r.val+wheel B*t.val
  · apply mul_le_mul_of_nonneg_left _ (scale_nn _ _)
    have e := (embed (wheel B) r.val t).val_lt
    rw [embed_id r.isLt] at e
    exact Hybrid.dominate (band B y).law (Hybrid.light20 fun _ => top _)
      (Nat.le_of_lt hy) hj p.width _ _ _ (Hybrid.hit_bound hy h₀ (e.le.trans hw') j)
  have hr : r.val = 0 := by omega
  have hu : ¬(wheel B).Coprime r.val := by
    rw [hr,Nat.coprime_zero_right]
    have := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) hb.ne')
    unfold wheel B
    omega
  simp [scale,hu]

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- RiverDamped -/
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
variable {ι : Type*} [Fintype ι] {z₀ : ZMod X → ℝ} {A : ι → ZMod X}

variable [NeZero X]

def Damped (W : ℕ) (z f g : ZMod X → ℝ) (ε : ℝ) : Prop :=
  ∀ s t : ZMod X, ∀ D : ℝ, 0 < D → ∀ v ∈ Cube (ZMod X) D, Invariant W v →
    |𝔼 x, z x * (v x * (f (x+s)*g (x+t)))| ≤ D*ε

theorem damped_of_unit (h : ∀ s t : ZMod X, ∀ v ∈ Cube (ZMod X) 1, Invariant W v →
    |𝔼 x, z₀ x * (v x * (f (x+s)*g (x+t)))| ≤ ε) : Damped W z₀ f g ε := by
  intro s t D hD v hv hv'
  let u := fun x => (D⁻¹:ℝ) * v x
  have hu : u ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    unfold u
    rw [abs_mul,abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hv _)
  have hi : Invariant W u := fun x y => congrArg (D⁻¹ * ·) (hv' x y)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h s t u hu hi) hD.le)
  rw [←abs_of_pos hD,←abs_mul,mul_expect]
  refine congrArg abs (expect_congr rfl fun x _ => ?_)
  unfold u
  rw [mul_left_comm D,mul_assoc D⁻¹, mul_inv_cancel_left₀ hD.ne']

theorem Damped.flip (h : Damped W z₀ f g ε) : Damped W z₀ g f ε := by
  intro s t D hD v hv hv'
  simp only [mul_comm (g _)]
  exact h t s D hD v hv hv'

theorem Damped.sub (h : Damped W z₀ f g ε) (h' : Damped W z₀ v g η) :
    Damped W z₀ (f-v) g (ε+η) := by
  intro s t D hD b hb hb'
  simp only [Pi.sub_apply,sub_mul,mul_sub,expect_sub_distrib,mul_add D]
  exact (abs_sub _ _).trans (add_le_add (h s t D hD b hb hb') (h' s t D hD b hb hb'))


end
end Linnik2.Cubes.Full.Half

end

/- RiverLeft -/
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
variable {ι : Type*} [Fintype ι] {z₀ : ZMod X → ℝ} {A : ι → ZMod X}
variable [NeZero X]

theorem Damped.move [Nonempty ι] (A : ι → ZMod X) (h : Damped W z₀ f g ε) :
    Damped W z₀ (shift A f) g ε := by
  intro s t D hD v hv hv'
  simp only [shift_at,expect_mul,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => ?_)
  simp only [add_assoc _ s (A i)]
  exact h (s+A i) t D hD v hv hv'

theorem Damped.product (h : Damped W z₀ f g ε) (hv : v ∈ Cube (ZMod X) R)
    (hi : Invariant W v) (hr : 0 < R) : Damped W z₀ (v*f) g (R*ε) := by
  intro s t D hD b hb hb'
  let V := fun x => v (x+s)
  have hV : Invariant W V := by
    intro x y
    unfold V
    rw [add_right_comm]
    exact hi _ _
  have hC : V ∈ Cube (ZMod X) R := cube.mpr fun _ => cube.mp hv _
  have hh := h s t _ (mul_pos hD hr) _ (cube_mult hb hC) (inv_times hb' hV)
  simpa only [V,Pi.mul_apply,mul_assoc] using hh

theorem Damped.diagonal (h : Damped W z₀ f f ε) : |wsize z₀ f| ≤ ε := by
  have hh := h 0 0 1 zero_lt_one (fun _ => 1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [one_mul,wsize,sq,add_zero] using hh


end
end Linnik2.Cubes.Full.Half

end

/- RiverRepeat -/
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
variable {ι : Type*} [Fintype ι] {z₀ : ZMod X → ℝ} {A : ι → ZMod X}
variable [NeZero X]

def tollStep (q : ℕ) := 1 + residueMass q.factorial

variable [NeZero (span d X)]

lemma ridge_inverse_period (hx : wheel q.factorial ∣ X) (d h : ℕ) :
    Invariant (wheel q.factorial) (ridge q X d h)⁻¹ :=
  fun x y => congrArg Inv.inv (ridge_inv hx d h x y)

theorem Damped.loop (hh : Damped W z₀ f g ε) (hj : wheel q.factorial ∣ W) (hw : W ∣ X)
    (h : ℕ) : Damped W z₀ (residue (ray X d h) (wheelRaw q X) f) g (tollStep q * ε) := by
  have hh' := (hh.move (ray X d h)).product (raw_cap q X)
    (inv_widen hj (raw_inv (hj.trans hw))) (zero_lt_one.trans_le (residue_ge _))
  have hh'' := (hh'.move (-(ray X d h))).product (ridge_contraction q X d h)
    (inv_widen hj (ridge_inverse_period (hj.trans hw) d h)) zero_lt_one
  rw [one_mul] at hh''
  rw [tollStep,add_mul,one_mul]
  exact hh.sub hh''

theorem Damped.repeated (hh : Damped W z₀ f g ε) (hj : wheel q.factorial ∣ W) (hw : W ∣ X)
    (h i : ℕ) :
    Damped W z₀ (Model.round (ray X d h) (wheelRaw q X) i f) g (tollStep q ^ i * ε) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact hh
  | succ i ih =>
    rw [round_succ,pow_succ',mul_assoc]
    exact ih.loop hj hw h

theorem Damped.after (hh : Damped W z₀ f f ε) (hj : wheel q.factorial ∣ W) (hw : W ∣ X)
    (h i : ℕ) :
    |wsize z₀ (shift (ray X d h) (Model.round (ray X d h) (wheelRaw q X) i f))| ≤
      tollStep q ^ i * (tollStep q ^ i * ε) :=
  ((((hh.repeated (d:=d) hj hw h i).move (ray X d h)).flip.repeated (d:=d)
    hj hw h i).move (ray X d h)).diagonal


end
end Linnik2.Cubes.Full.Half

end

/- RiverBundle -/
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

def weave (b : ℕ) (a : I → Fin k → ℕ) (u : I → ZMod X → ℝ) (x : ZMod X) :=
  ∏ i, fullTest X b (a i) (u i) x

omit [DecidableEq I] in
lemma weave_bound [NeZero (span b X)] (a : I → Fin k → ℕ) {u : I → ZMod X → ℝ}
    (hu : ∀ i x, |u i x| ≤ 1) : weave b a u ∈ Cube (ZMod X) 1 := by
  refine cube.mpr fun x => ?_
  rw [weave,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => fullTest_bound _ (hu i) x)

lemma full_move (h : Fin k → ℕ) (u : ZMod X → ℝ) (x y : ZMod X) (b : ℕ) :
    fullTest X b h (fun z => u (z+y)) x = fullTest X b h u (x+y) := by
  simp only [fullTest,probeList]
  exact expect_congr rfl fun _ _ => congrArg u (add_right_comm _ _ _)

theorem damp_weave [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    Damped (wheel n.factorial) (blanket (Bool × I) n N-omegaW n.factorial) (weave b a u)
      (weave b a u) ε := by
  filter_upwards [adjusted_strong hb hk he] with n hn
  filter_upwards [hn] with N hN
  intro _ a ha h₁ u hu
  apply damped_of_unit
  intro s t v hv hv'
  let z (p : Bool × I) (x : Dom n N) := u p.2 (x + if p.1 then s else t)
  have h₂ := hN (fun p => a p.2) (fun p => ha p.2) (fun p => h₁ p.2) z
    (fun p _ => hu p.2 _) v hv hv'
  simpa only [weave,Pi.sub_apply,Fintype.prod_prod_type,Fintype.prod_bool,z,↓reduceIte,Bool.false_eq_true,
    full_move] using h₂


end
end Linnik2.Cubes.Full.Half

end

/- RiverCost -/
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

lemma wsize_diff [NeZero X] (f g v : ZMod X → ℝ) :
    wsize (f-g) v = wsize f v - wsize g v := by
  simp only [wsize,Pi.sub_apply,sub_mul,expect_sub_distrib]

omit [DecidableEq I] in
lemma within_toll
    (hp : ∀ x, 0 ≤ blanket I n N x ∧ P (wheel n.factorial*N) x ≤ toll I*blanket I n N x)
    {v : Dom n N → ℝ} (he : 0 < ε)
    (hv : wsize (omegaW n.factorial) v ≤ 2*(ε/(3*(1+toll I))))
    (ht : |wsize (blanket I n N-omegaW n.factorial) v| ≤ ε/(3*(1+toll I))) :
    wsize (omegaW n.factorial) v ≤ ε ∧ wsize (P (wheel n.factorial*N)) v ≤ ε := by
  have hn := toll_nn I
  have hh : 0 < ε/(3*(1+toll I)) := by positivity
  have hz : 3*(1+toll I)*(ε/(3*(1+toll I))) = ε := mul_div_cancel₀ _ (by positivity)
  rw [wsize_diff] at ht
  constructor
  · linarith only [hv,hz,hh,mul_nonneg hn hh.le]
  have hu : wsize (P (wheel n.factorial*N)) v ≤ toll I*wsize (blanket I n N) v := by
    rw [wsize,wsize,mul_expect]
    refine expect_le_expect fun x _ => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp x).2 (sq_nonneg _)
  linarith only [hu,hz,hh,mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hn,
    mul_le_mul_of_nonneg_left hv hn]

lemma overhead (q : ℕ) : 1 ≤ tollStep q := le_add_of_nonneg_right (zero_le_one.trans (residue_ge _))

lemma ample (q L : ℕ) (he : 0 < ε) {i : ℕ} (hi : i < L) :
    tollStep q ^ i * (tollStep q ^ i * (ε/(tollStep q ^ L)^2)) ≤ ε := by
  have h := overhead q
  have hp : 0 < tollStep q := zero_lt_one.trans_le h
  rw [←mul_assoc,←sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ h hi.le) 2) (by positivity)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- RiverRound -/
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

theorem cheap_step [NeZero X] [NeZero (span d X)] {L : ℕ} (hq : wheel q.factorial ∣ X)
    (h : ℕ) (hf : f ∈ Cube (ZMod X) 1)
    (hl : 2 < L*δ)
    (hc : ∀ g ∈ Cube (ZMod X) ((2:ℝ)^L),
      wsize (wheelRaw n X) (shift (ray X d h) g) ≤ wsize (wheelRaw q X) (shift (ray X d h) g) + δ) :
    ∃ i < L, wsize (wheelRaw n X)
      (shift (ray X d h) (Model.round (ray X d h) (wheelRaw q X) i f)) ≤ 2*δ := by
  obtain ⟨i,hi,hi'⟩ := cheap (ray X d h) (raw_nn q X) (raw_mean hq).le hf
    (show 2*1^2 < L*δ by simpa using hl)
  refine ⟨i,hi,?_⟩
  have hv := round_cap (ray X d h) (raw_nn q X) hf i
  rw [mul_one] at hv
  have hv' := hc _ (cube_bigger hv (pow_le_pow_right₀ (by norm_num) hi.le))
  exact hv'.trans ((add_le_add hi' le_rfl).trans_eq (two_mul _).symm)

def Twin (n N : ℕ) [NeZero N] (f : Dom n N → ℝ) (ε : ℝ) : Prop :=
  wsize (omegaW n.factorial) f ≤ ε ∧ wsize (P (wheel n.factorial*N)) f ≤ ε

lemma round_budget (q L : ℕ) (h : ℕ) {i : ℕ} (hi : i < L)
    [NeZero (span d X)] (hf : f ∈ Cube (ZMod X) 1) :
    ∃ b ∈ Cube (ZMod X) ((2:ℝ)^L*tollStep q),
    f-Model.round (ray X d h) (wheelRaw q X) i f =
      (ridge q X d h)⁻¹ * shift (-(ray X d h)) b := by
  obtain ⟨b,hb,he⟩ := round_repr (ray X d h) (raw_nn q X) (raw_cap q X) hf i
  refine ⟨b,cube_bigger hb ?_,he⟩
  rw [mul_one]
  exact mul_le_mul ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hi.le))
    (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans (residue_ge _)) (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- RiverCheap -/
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

theorem reduced_weave [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∃ q : ℕ, ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∃ f ∈ Cube (Dom n N) R,
      Twin n N (shift (ray _ d h) (weave b a u-(ridge q _ d h)⁻¹ * shift (-(ray _ d h)) f)) ε := by
  let δ := ε/(3*(1+toll (Bool × I)))
  have hδ : 0 < δ := by have ht := toll_nn (Bool × I);unfold δ;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  have hl := (div_lt_iff₀ hδ).mp hL
  obtain ⟨q,hq⟩ := (power_change hd hh (by positivity : 0 < (2:ℝ)^L) hδ).exists
  have ht : 0 < tollStep q := zero_lt_one.trans_le (overhead q)
  have hη : 0 < δ/(tollStep q ^ L)^2 := by positivity
  refine ⟨q,2^L*tollStep q,by positivity,?_⟩
  filter_upwards [damp_weave hb hk hη,eventually_ge_atTop q] with n hn hqn
  have hw := wheel_chain hqn
  have ht' := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,prime_control (Bool × I) n,ht'.eventually (hq n hqn),
    ht'.eventually ((span_grows hd).eventually_ge_atTop 1),
    ht'.eventually ((span_grows hb).eventually_ge_atTop 1)] with N hN hp hc h₁ h₂
  intro _ a ha ha' u hu
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span b (wheel n.factorial*N)) := ⟨by omega⟩
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hf := weave_bound (b:=b) a hu
  obtain ⟨i,hi,hi'⟩ := cheap_step (hw.trans hx) h hf hl (hc hx)
  obtain ⟨f,hf',he'⟩ := round_budget (d:=d) q L h hi hf
  refine ⟨f,hf',?_⟩
  rw [←he',sub_sub_cancel]
  have ho : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  rw [ho] at hi'
  exact within_toll hp he hi'
    (((hN a ha ha' u hu).after (d:=d) hw hx h i).trans (ample q L hδ hi))


end
end Linnik2.Cubes.Full.Half

end

/- GuardStamp -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

def localUnit (p : ℕ) (x : ℤ) := if (x:ZMod p) = 0 then 0 else factor p

def stamp (W : ℕ) (x : ℤ) := ∏ p ∈ W.primeFactors, localUnit p x

lemma stamp_nn (W : ℕ) (x : ℤ) : 0 ≤ stamp W x := by
  apply prod_nonneg
  intro p hp
  unfold localUnit
  split
  · exact le_rfl
  exact zero_le_one.trans (factor_bounds (Nat.prime_of_mem_primeFactors hp).two_le).1

lemma stamp_natural (h : 0 < W) (m : ℕ) :
    stamp W m = if W.Coprime m then euler W.primeFactors else 0 := by
  unfold stamp euler localUnit
  simp only [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
  split
  next q =>
    refine prod_congr rfl fun p hp => ?_
    exact ite_eq_right ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) q))
  next q =>
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp q
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,h.ne'⟩) (ite_eq_left he)

lemma stamp_cycle (W : ℕ) : Ram.Cycle W (stamp W) := by
  intro x y h
  apply prod_congr rfl
  intro p hp
  exact Ram.Cycle.extend (f:=fun z => localUnit p z) (n:=p)
    (by intro a b ha;dsimp only [localUnit];rw [ha]) (Nat.dvd_of_mem_primeFactors hp) h


end
end Linnik2.Cubes.Full.Strong

end

/- GuardSite -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

def site (B y : ℕ) (v : ℤ) : (band B y).Space :=
  fun p => (wheel B : ZMod ((band B y).num p))⁻¹ * -(v:ZMod ((band B y).num p))

lemma site_nat (B y r : ℕ) : site B y r = target B y r := by
  funext p
  simp only [site,AP.target,Int.cast_natCast]

lemma site_hit (x : ZMod N) (v : ℤ) (p : (band B y).Idx) :
    sample (band B y).num x p = site B y v p ↔
    ((v+(wheel B:ℤ)*x.val:ℤ) : ZMod ((band B y).num p)) = 0 := by
  let q := (band B y).num p
  have hc : Nat.Coprime (wheel B) q :=
    ((band B y).prime p |>.coprime_iff_not_dvd.mpr (factor_clear p)).symm
  change (x.val:ZMod q) = (wheel B : ZMod q)⁻¹ * -(v:ZMod q) ↔ _
  rw [←((ZMod.isUnit_iff_coprime (wheel B) q).mpr hc).mul_right_inj,
    ←mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,eq_neg_iff_add_eq_zero,add_comm]

def layer (B y : ℕ) (v : ℤ) (x : ZMod N) :=
  Bins.weight (band B y) y (site B y v) x

lemma layer_nn (B y : ℕ) (v : ℤ) (x : ZMod N) : 0 ≤ layer B y v x :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band B y).law
    (Bins.empty_in (Bins.partition (band B y) y) (Bins.limits 40))))

lemma layer_eq {x z : ZMod N} {v w : ℤ}
    (h : v+(wheel B:ℤ)*x.val = w+(wheel B:ℤ)*z.val) :
    layer B y v x = layer B y w z := by
  unfold layer Bins.weight squareWeight
  congr 2
  refine sum_congr rfl fun A _ => prod_congr rfl fun p _ => ?_
  simp only [col,cent,hit,site_hit,h]


end
end Linnik2.Cubes.Full.Strong

end

/- GuardLocal -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

def distinct (s : I → ℤ) (p : ℕ) : ℕ := (univ.image (fun i => (s i : ZMod p))).card

def penalty (s : I → ℤ) (p : ℕ) := factor p^(Fintype.card I-distinct s p)

def block (s : I → ℤ) (p : ℕ) (x : ℤ) := ∏ i, localUnit p (x+s i)

omit [DecidableEq I] in
lemma block_cycle (s : I → ℤ) (p : ℕ) : Ram.Cycle p (block s p) := by
  intro x y h
  unfold block localUnit
  simp only [Int.cast_add,h]

omit [DecidableEq I] in
lemma block_eq [NeZero p] (s : I → ℤ) :
    Ram.avg p (block s p) = factor p^Fintype.card I *
      (1-(distinct s p:ℝ)*rate (ZMod p)) := by
  let S := univ.image fun i => (s i : ZMod p)
  have e : Ram.avg p (block s p) = 𝔼 x : ZMod p, if x ∈ S then 0 else factor p^Fintype.card I := by
    have t : Ram.avg p (block s p) = 𝔼 x : ZMod p, block s p x.val := by
      rw [Ram.avg_residue,expect_eq_sum_div_card,card_univ,ZMod.card]
    rw [t]
    refine Fintype.expect_equiv (Equiv.neg _) _ _ ?_
    intro x
    change block s p x.val = if -x ∈ S then 0 else _
    simp only [block,localUnit,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
    split
    next h =>
      obtain ⟨i,hi,j⟩ := mem_image.mp h
      exact prod_eq_zero hi (ite_eq_left (by rw [j,add_neg_cancel]))
    next h =>
      have g (i : I) : x+(s i:ZMod p) ≠ 0 :=
        fun he => h (mem_image.mpr ⟨i,mem_univ _,eq_neg_of_add_eq_zero_right he⟩)
      simp only [g,↓reduceIte,prod_const,card_univ]
  rw [e,Bins.mean_away]
  rfl

omit [DecidableEq I] in
lemma block_upper (hp : p.Prime) (s : I → ℤ) : Ram.avg p (block s p) ≤ penalty s p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have a := factor_bounds hp.two_le
  have w : factor p * (1-rate (ZMod p)) = 1 := by
    rw [rate,ZMod.card,←one_div]
    exact a.2.2
  have v := Bins.line_upper w a.1 (fun i => (s i : ZMod p)) le_rfl
  rw [Bins.line_total w,two_mul,pow_add,mul_assoc] at v
  rw [block_eq]
  exact (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le a.1) _)).mp v


end
end Linnik2.Cubes.Full.Strong

end

/- GuardWheel -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

omit [DecidableEq I] in
theorem wheel_average [NeZero W] (s : I → ℤ) :
    (𝔼 r : Fin W, ∏ i, stamp W ((r.val:ℤ)+s i)) ≤
      ∏ q ∈ W.primeFactors, penalty s q := by
  have e : (𝔼 r : Fin W, ∏ i, stamp W ((r.val:ℤ)+s i)) =
      Ram.avg W (fun x => ∏ p ∈ W.primeFactors, block s p x) := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j => ∏ i, stamp W ((j:ℤ)+s i)) W,
      Ram.avg]
    congr 1
    exact sum_congr rfl fun _ _ => prod_comm
  have a : Ram.Good W.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
  have v (p : ℕ) (_ : p ∈ W.primeFactors) := block_cycle s p
  rw [e,Ram.avg_dvd a.pos (Ram.prod_cycle v) (Nat.prod_primeFactors_dvd W),
    Ram.product_mean _ a v]
  refine prod_le_prod₀ ?_ fun p hp => block_upper (a p hp) s
  intro p hp
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x _
  apply prod_nonneg
  intro i _
  unfold localUnit
  split
  · exact le_rfl
  exact zero_le_one.trans (factor_bounds (a p hp).two_le).1

omit [DecidableEq I] in
lemma penalty_split (h : 0 < B) (g : wheel B ≤ y) (s : I → ℤ) :
    (∏ p ∈ primes y, penalty s p) = (∏ p ∈ (wheel B).primeFactors, penalty s p) *
      ∏ p ∈ (band B y).support, penalty s p := by
  have e : (primes y).filter (fun p => p ∣ wheel B) = (wheel B).primeFactors := by
    ext q
    rw [mem_filter,in_primes,Nat.mem_primeFactors]
    constructor
    · exact fun x => ⟨x.1.1,x.2,(wheel_pos h).ne'⟩
    exact fun x => ⟨⟨x.1,Nat.cast_le.mpr ((Nat.le_of_dvd (wheel_pos h) x.2.1).trans g)⟩,x.2.1⟩
  rw [←e]
  exact (prod_filter_mul_prod_filter_not (primes y) (fun p => p ∣ wheel B) (penalty s)).symm


end
end Linnik2.Cubes.Full.Strong

end

/- GuardTranslate -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

def sites (B y r : ℕ) (s : I → ℤ) : Sites I (Rings (band B y).num) :=
  fun p i => site B y ((r:ℤ)+s i) p

omit [DecidableEq I] in
lemma site_distinct (s : I → ℤ) (r : ℕ) (p : (band B y).Idx) :
    distinct s ((band B y).num p) = (univ.image (sites B y r s p)).card := by
  let q := (band B y).num p
  let f := fun a : ZMod q => (wheel B:ZMod q)⁻¹ * -((r:ZMod q)+a)
  have hc : Nat.Coprime (wheel B) q :=
    ((band B y).prime p |>.coprime_iff_not_dvd.mpr (factor_clear p)).symm
  have g : Function.Injective f := by
    intro x z h
    unfold f at h
    have h' := congrArg (fun a => (wheel B:ZMod q)*a) h
    simp only [←mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul,neg_inj,add_right_inj] at h'
    exact h'
  have j : sites B y r s p = f ∘ (fun i => (s i:ZMod q)) := by
    funext i
    simp only [f,Function.comp_apply,sites,site,Int.cast_add,Int.cast_natCast]
  rw [j,←image_image,card_image_of_injective _ g]
  rfl

lemma site_mean [NeZero N] (hy : 0 < y) (hn : (y^640)^(4*Fintype.card I) ≤ N)
    (r : ℕ) (s : I → ℤ) :
    (𝔼 x : ZMod N, ∏ i, layer B y ((r:ℤ)+s i) x) ≤ (Bins.const I 40+2) *
      ∏ p ∈ (band B y).support, penalty s p := by
  have a := Bins.joint hy (fun p => top p) hn (sites B y r s)
    (fun p => (site_distinct s r p).le)
  exact a.trans_eq (congrArg _ (prod_coe_sort (band B y).support (penalty s)))


end
end Linnik2.Cubes.Full.Strong

end

/- GuardPoint -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}

variable [NeZero N] [NeZero (wheel B)]

lemma layer_transport (x : ZMod N) (v : ℤ) (t : ZMod (wheel B*N))
    (h : (t.val:ℤ) = v + (wheel B:ℤ)*x.val) :
    major B y t = stamp (wheel B) v * layer B y v x ∧ omegaW B t = stamp (wheel B) v := by
  obtain ⟨⟨i,z⟩,rfl⟩ := (classes (wheel B) N).surjective t
  change ((embed (wheel B) i.val z).val:ℤ) = _ at h
  rw [embed_id i.isLt,Nat.cast_add,Nat.cast_mul] at h
  change major B y (embed (wheel B) i.val z) = _ ∧ omegaW B (embed (wheel B) i.val z) = _
  have e : scale B i.val = stamp (wheel B) v := by
    have g : (i.val : ZMod (wheel B)) = v := by
      have b := congrArg (fun a : ℤ => (a : ZMod (wheel B))) h
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul, add_zero] using b
    rw [←stamp_cycle (wheel B) (show ((i.val:ℤ) : ZMod (wheel B)) = v by
      rw [Int.cast_natCast,g]),stamp_natural (NeZero.pos _)]
    rfl
  rw [major,omegaW,lift_embed _ i.isLt,lift_embed _ i.isLt,e,←layer_eq (y:=y) h,layer,site_nat]
  exact ⟨rfl,rfl⟩

omit [Fintype I] [DecidableEq I] [NeZero (wheel B)] in
lemma offset (a : I → ZMod N) (t : ZMod N) (i : I) :
    ((t-a i).val:ℤ) = (t.val:ℤ) + (-shiftVal a (wrap (fun j => (a j).val) t) i) := by
  unfold shiftVal wrap
  by_cases h : t.val < (a i).val
  · have p := (a i).val_lt
    rw [wrap_val t (a i) h,ite_eq_left (decide_eq_true h)]
    omega
  rw [ite_eq_right (by simpa using h),ZMod.val_sub (not_lt.mp h)]
  omega


end
end Linnik2.Cubes.Full.Strong

end

/- GuardType -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}
variable [NeZero N] [NeZero (wheel B)]

def source (b : Bool) (B y : ℕ) : ZMod (wheel B*N) → ℝ :=
  if b then major B y else omegaW B

def stage (b : Bool) (B y : ℕ) (v : ℤ) (x : ZMod N) :=
  if b then layer B y v x else 1

omit [NeZero N] in
lemma stage_nn (b : Bool) (B y : ℕ) (v : ℤ) (x : ZMod N) : 0 ≤ stage b B y v x := by
  unfold stage
  split
  · exact layer_nn ..
  exact zero_le_one

lemma transport (b : Bool) (x : ZMod N) (v : ℤ) (t : ZMod (wheel B*N))
    (h : (t.val:ℤ) = v + (wheel B:ℤ)*x.val) :
    source b B y t = stamp (wheel B) v * stage b B y v x := by
  have a := layer_transport (y:=y) x v t h
  cases b
  · exact a.2.trans (mul_one _).symm
  exact a.1

omit [NeZero (wheel B)] in
lemma stage_mean (hy : 0 < y) (hn : (y^640)^(4*Fintype.card I) ≤ N)
    (b : Bool) (r : ℕ) (s : I → ℤ) :
    (𝔼 x : ZMod N, ∏ i, stage b B y ((r:ℤ)+s i) x) ≤ (Bins.const I 40+2) *
      ∏ p ∈ (band B y).support, penalty s p := by
  cases b
  · simp only [stage,Bool.false_eq_true,↓reduceIte,prod_const_one,expect_const univ_nonempty]
    have a : 0 ≤ Bins.const I 40 := by unfold Bins.const; positivity
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_prod₀ (fun p hp =>
      one_le_pow₀ (factor_bounds ((band B y).valid p hp).two_le).1))
  exact site_mean hy hn r s


end
end Linnik2.Cubes.Full.Strong

end

/- GuardMean -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}
variable [NeZero N] [NeZero (wheel B)]

def value (b : Bool) (B y : ℕ) (s : I → ℤ) (r : Fin (wheel B)) (x : ZMod N) :=
  ∏ i, stamp (wheel B) ((r.val:ℤ)+s i) * stage b B y ((r.val:ℤ)+s i) x

omit [DecidableEq I] [NeZero N] [NeZero (wheel B)] in
lemma value_nn (b : Bool) (s : I → ℤ) (r : Fin (wheel B)) (x : ZMod N) :
    0 ≤ value b B y s r x :=
  prod_nonneg fun _ _ => mul_nonneg (stamp_nn ..) (stage_nn ..)

lemma mean_value (hb : 0 < B) (hy : wheel B ≤ y) (hn : (y^640)^(4*Fintype.card I) ≤ N)
    (b : Bool) (s : I → ℤ) :
    (𝔼 r, 𝔼 x : ZMod N, value b B y s r x) ≤
      (Bins.const I 40+2) * ∏ p ∈ primes y, penalty s p := by
  have h := (wheel_pos hb).trans_le hy
  simp only [value,prod_mul_distrib,←mul_expect]
  have l (r : Fin (wheel B)) : 0 ≤ ∏ i, stamp (wheel B) ((r.val:ℤ)+s i) :=
    prod_nonneg fun _ _ => stamp_nn ..
  apply (expect_le_expect (fun r _ =>
    mul_le_mul_of_nonneg_left (stage_mean (B:=B) h hn b r.val s) (l r))).trans
  rw [←expect_mul,penalty_split hb hy,mul_left_comm (Bins.const I 40+2)]
  have q : 0 ≤ Bins.const I 40 := by unfold Bins.const; positivity
  exact mul_le_mul_of_nonneg_right (wheel_average s) (mul_nonneg (by positivity)
    (prod_nonneg fun p hp => pow_nonneg (zero_le_one.trans
      (factor_bounds ((band B y).valid p hp).two_le).1) _))


end
end Linnik2.Cubes.Full.Strong

end

/- GuardFinal -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p W B y N : ℕ}
variable [NeZero N] [NeZero (wheel B)]

def toll (y : ℕ) (s : I → ℤ) := ∏ p ∈ primes y, penalty s p

lemma boundary (b : Bool) (a : I → ZMod (wheel B*N)) (r : Fin (wheel B)) (x : ZMod N) :
    (∏ i, source b B y (embed (wheel B) r.val x-a i)) ≤
      ∑ k : I → Bool, value b B y (-shiftVal a k) r x := by
  let z := embed (wheel B) r.val x
  let k := wrap (fun i => (a i).val) z
  apply le_trans _ (single_le_sum (f:=fun t => value b B y (-shiftVal a t) r x)
    (fun _ _ => value_nn ..) (mem_univ k))
  apply le_of_eq
  refine prod_congr rfl fun i _ => transport b x _ _ ?_
  rw [offset,embed_id r.isLt,Nat.cast_add,Nat.cast_mul,Pi.neg_apply]
  exact add_right_comm _ _ _

/-- A joint estimate for shifts of the full prime majorant and for shifts
of the periodic density. It includes the cyclic seams and all repeats. -/
theorem correlation (hb : 0 < B) (hy : wheel B ≤ y) (hn : (y^640)^(4*Fintype.card I) ≤ N)
    (b : Bool) (a : I → ZMod (wheel B*N)) :
    (𝔼 t, ∏ i, source b B y (t-a i)) ≤
      (Bins.const I 40+2) * ∑ k : I → Bool, toll y (-shiftVal a k) := by
  rw [classes_avg,mul_sum]
  apply (expect_le_expect (fun r _ => expect_le_expect
    (fun x _ => boundary (y:=y) b a r x))).trans
  simp only [expect_sum_comm]
  exact sum_le_sum fun _ _ => mean_value hb hy hn b _


end
end Linnik2.Cubes.Full.Strong

end

/- FreshRow -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Wheel Filter
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

lemma clear_factor (ha : 0 < a) (hn : a ≤ n) (h : Outside n.factorial S) (hp : p ∈ S) :
    ¬ (p:ℤ) ∣ (a:ℤ) := by
  intro hd
  have hp' : p ≤ n := (Nat.le_of_dvd ha (by exact_mod_cast hd : p ∣ a)).trans hn
  obtain ⟨v,z,k⟩ := h p hp
  let : Fact p.Prime := ⟨v⟩
  have e : (2 : ZMod p) ≠ 0 := by
    have t : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) z
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp t
  exact k ((mersenne_iff _ _).mpr ((ZMod.orderOf_dvd_card_sub_one e).trans
    (Nat.dvd_factorial (by omega) (by omega))))

def away (S : Finset ℕ) (x : ℤ) := if x = 0 then ∅ else marks S x

def row (w : ℤ) (a i : ℕ) := w - (a:ℤ)*2^i

lemma row_line (ha : 0 < a) (hn : a ≤ n) (h : Outside n.factorial S) (M : ℕ) (w : ℤ) :
    Line n.factorial M S (fun i => away S (row w a i)) := by
  have g (i q : ℕ) (u : q ∈ away S (row w a i)) :
      q ∈ S ∧ (q:ℤ) ∣ row w a i := by
    unfold away at u
    split at u
    · simp at u
    exact mem_filter.mp u
  refine ⟨fun i _ q u => (g i q u).1,?_⟩
  intro i _ j _ hij q u v
  obtain ⟨t,b⟩ := g i q u
  have e := dvd_sub b (g j q v).2
  have d : (q:ℤ) ∣ (a:ℤ) * ((2:ℤ)^(1*j) - 2^(1*i)) := by
    simp only [row] at e
    convert e using 1
    ring
  have k := power_divide (h q t).1 (h q t).2.1 (clear_factor ha hn h t) hij d
  rw [one_mul] at k
  exact k.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left ..))


end
end Linnik2.Cubes.Full.Strong

end

/- FreshNew -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Wheel Filter
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

def addSite (x : ℤ) (s : Fin r → ℤ) : Fin (r+1) → ℤ := Fin.cons x s

def residues (s : Fin r → ℤ) (p : ℕ) := univ.image (fun i => (s i : ZMod p))

def exposed (U : Finset ℕ) (x : ℤ) (s : Fin r → ℤ) :=
  U.filter fun p => (x:ZMod p) ∈ residues s p

lemma add_residues (x : ℤ) (s : Fin r → ℤ) (p : ℕ) :
    residues (addSite x s) p = insert (x:ZMod p) (residues s p) := by
  ext v
  simp only [residues,mem_insert,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl (by simp [addSite])
    exact Or.inr ⟨j,by simp [addSite]⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,by simp [addSite]⟩
  exact ⟨j.succ,by simp [addSite]⟩

lemma add_penalty (x : ℤ) (s : Fin r → ℤ) (p : ℕ) :
    penalty (addSite x s) p =
      (if (x:ZMod p) ∈ residues s p then factor p else 1) * penalty s p := by
  have a : (residues s p).card ≤ r := card_image_le.trans_eq (card_univ.trans (Fintype.card_fin r))
  unfold penalty
  simp only [Fintype.card_fin,show distinct (addSite x s) p = (residues (addSite x s) p).card from rfl,
    show distinct s p = (residues s p).card from rfl,add_residues]
  split
  next h =>
    rw [insert_eq_of_mem h,show r+1-(residues s p).card = r-(residues s p).card+1 by omega,
      pow_succ']
  next h => rw [card_insert_of_notMem h,Nat.add_sub_add_right,one_mul]

lemma add_toll (x : ℤ) (s : Fin r → ℤ) (y : ℕ) :
    toll y (addSite x s) = euler (exposed (primes y) x s) * toll y s := by
  simp only [toll,add_penalty,prod_mul_distrib,exposed,Shell.euler,prod_filter]


end
end Linnik2.Cubes.Full.Strong

end

/- ShellSelect -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

namespace Band

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} [NeZero n]
variable {l : ι → ZMod n} {η : ℝ} {S T : Band}

def omitSet (S : Band) (l : ι → ZMod n) (η : ℝ) :=
  (univ.filter fun p => (η^3)^2 < agreement (reduce S.num l p)).image S.num

omit [NeZero n] [Nonempty ι] in
lemma omit_sub : S.omitSet l η ⊆ S.support := by
  intro m hm
  obtain ⟨p,_,rfl⟩ := mem_image.mp hm
  exact p.property

def select (S : Band) (l : ι → ZMod n) (η : ℝ) : Band :=
  ⟨S.support \ S.omitSet l η,fun _ hp => S.valid _ (mem_sdiff.mp hp).1⟩

omit [NeZero n] [Nonempty ι] in
lemma select_sub : (S.select l η).support ⊆ S.support := sdiff_subset

lemma omit_card (S : Band) (hl : Function.Injective l) (η : ℝ) :
    ((S.omitSet l η).card:ℝ)*(η^3)^2 ≤
    (Nat.log 2 n:ℝ) + rate ι * S.support.card := by
  have e : Function.Injective S.num := fun _ _ h => Subtype.ext h
  rw [omitSet,card_image_of_injective _ e]
  simpa only [Idx,Fintype.card_coe] using sparse_bad S.pair S.two hl (η^3)

omit [NeZero n] [Nonempty ι] in
lemma good (S : Band) (l : ι → ZMod n) (h : 0 ≤ η) (p : (S.select l η).Idx) :
    Diffuse (reduce (S.select l η).num l p) (η^3) := by
  apply diffuse_of_agree _ (by positivity)
  have t := mem_sdiff.mp p.property
  by_contra! g
  exact t.2 (mem_image.mpr ⟨⟨p.val,t.1⟩,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩)

end Band


end
end Linnik2.Sieve.Shell

end

/- ShellStrip -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {x y t : ℝ}

lemma primes_mono (h : y ≤ x) : primes y ⊆ primes x := by
  intro p hp
  obtain ⟨w,z⟩ := in_primes.mp hp
  exact in_primes.mpr ⟨w,z.trans h⟩

def strip (y x : ℝ) : Band := ⟨primes x \ primes y,fun _ hp =>
  (in_primes.mp (mem_sdiff.mp hp).1).1⟩

lemma strip_in : (strip y x).support ⊆ primes x := sdiff_subset

lemma strip_low {p : ℕ} (h : p ∈ (strip y x).support) : y < (p:ℝ) := by
  obtain ⟨w,z⟩ := mem_sdiff.mp h
  exact lt_of_not_ge fun e => z (in_primes.mpr ⟨(in_primes.mp w).1,e⟩)

lemma strip_ratio (e : y ≤ x) :
    euler (strip y x).support * euler (primes y) = euler (primes x) :=
  prod_sdiff (primes_mono e)

lemma strip_bill (hx : 1 ≤ x) :
    (∑ p, log ((strip y x).num p)/((strip y x).num p : ℝ)) ≤ log x + (log 4 + 4) := by
  rw [Band.bill_id]
  apply le_trans _ (log_sum hx)
  refine sum_le_sum_of_subset_of_nonneg strip_in ?_
  intro p hp _
  exact div_nonneg (log_nonneg (by exact_mod_cast (in_primes.mp hp).1.one_le)) (by positivity)

lemma factor_cap {m : ℕ} (h : 2 ≤ m) (g : y ≤ m) (hy : 0 < y) :
    factor m ≤ exp (2/y) := by
  obtain ⟨_,l,f⟩ := factor_bounds h
  apply le_trans _ (Real.add_one_le_exp _)
  have j := mul_le_mul l (one_div_le_one_div_of_le hy g)
    (by positivity) (by norm_num)
  rw [mul_sub,mul_one] at f
  rw [show (2:ℝ)*(1/y)=2/y by ring] at j
  exact (show factor m = factor m * (1/m:ℝ) + 1 by linarith only [f]).le.trans (add_le_add j le_rfl)


end
end Linnik2.Sieve.Shell

end

/- FreshPeel -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

lemma euler_nn_on (h : ∀ p ∈ S, Nat.Prime p) : 0 ≤ euler S :=
  prod_nonneg (fun p hp => zero_le_one.trans (factor_bounds (h p hp).two_le).1)

lemma euler_mono_on {U : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) (e : U ⊆ S) : euler U ≤ euler S :=
  prod_le_prod_of_subset_of_one_le₀ e (fun p hp => zero_le_one.trans
    (factor_bounds (h p (e hp)).two_le).1) (fun p hp _ => (factor_bounds (h p hp).two_le).1)

lemma euler_exp (h : ∀ p ∈ S, Nat.Prime p) :
    euler S ≤ exp (2*∑ q ∈ S, (q:ℝ)⁻¹) := by
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => zero_le_one.trans (factor_bounds (h p hp).two_le).1)
    fun p hp => ?_
  rw [←div_eq_mul_inv]
  exact factor_cap (h p hp).two_le le_rfl (Nat.cast_pos.mpr (h p hp).pos)

lemma peel (hb : 0 < B) (x : ℤ) (s : Fin r → ℤ) (y : ℕ) :
    euler (exposed (primes y) x s) ≤ residueMass B * euler (exposed (band B y).support x s) := by
  let S := exposed (primes y) x s
  have e : S.filter (fun p => ¬p ∣ wheel B) = exposed (band B y).support x s := by
    ext p
    simp only [S,exposed,band,mem_filter,and_right_comm]
  have g : S.filter (fun p => p ∣ wheel B) ⊆ (wheel B).primeFactors := by
    intro p hp
    obtain ⟨v,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(in_primes.mp (mem_filter.mp v).1).1,d,(wheel_pos hb).ne'⟩
  rw [←e,show euler (exposed (primes y) x s) = euler (S.filter (fun p => p ∣ wheel B)) *
    euler (S.filter (fun p => ¬p ∣ wheel B)) from
      (prod_filter_mul_prod_filter_not S (fun p => p ∣ wheel B) factor).symm]
  exact mul_le_mul_of_nonneg_right (euler_mono_on (fun _ hp => Nat.prime_of_mem_primeFactors hp) g)
    (euler_nn_on fun _ hp => (in_primes.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshLines -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Wheel Filter
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

def Rows (D n M : ℕ) := D ≤ M ∧
  ∀ U : Finset ℕ, Outside n.factorial U → U.card ≤ M^3 →
    ∀ f, Line n.factorial M U f → (∑ j ∈ range M, energy D (f j)) ≤ M*(1:ℝ)

lemma rows_ready (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, Rows D n M := by
  filter_upwards [line_small hd zero_lt_one] with n hn
  filter_upwards [hn,eventually_ge_atTop D] with M hM hD
  exact ⟨hD,hM⟩

lemma cropped [NeZero M] (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (h : Outside n.factorial S) (w : ℤ) :
    (𝔼 i : Fin M, energy D (cut M (away S (row w a i.val)))) ≤ 1 := by
  have l := row_line ha hn h M w
  have b : Line n.factorial M (cut M S) (fun i => cut M (away S (row w a i))) := by
    refine ⟨fun i hi p hp => ?_,fun i hi j hj a p u v => ?_⟩
    · exact mem_filter.mpr ⟨l.sub i hi (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    exact l.gap i hi j hj a p (mem_filter.mp u).1 (mem_filter.mp v).1
  have v := g.2 _ (cut_out h M) (cut_bound h M) _ b
  rw [←Fin.sum_univ_eq_sum_range] at v
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  exact (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos _))).mpr v

lemma energy_mean [NeZero M] (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (h : Outside n.factorial S)
    (hw : ∀ i : Fin M, (row w a i.val).natAbs ≤ 2^(M^2)) :
    (𝔼 i : Fin M, energy D (away S (row w a i.val))) ≤ exp 1 * (1+1) := by
  have b (i : Fin M) : (away S (row w a i.val)).card ≤ M^2 := by
    unfold away
    split
    · simp
    next e => exact few_marks h e (hw i)
  apply (expect_le_expect fun i _ => cut_energy (NeZero.pos _) g.1 (b i)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  exact mul_le_mul_of_nonneg_left (add_le_add (cropped g ha hn h w)
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos M))).mpr (Nat.cast_le.mpr g.1))) (exp_pos 1).le


end
end Linnik2.Cubes.Full.Strong

end

/- FreshOff -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

def rateAt (S : Finset ℕ) (z : ℤ) := ∑ p ∈ away S z, (p:ℝ)⁻¹

lemma cost_sum (S : Finset ℕ) (x : ℤ) (s : Fin r → ℤ) (h : ∀ i, x ≠ s i) :
    (∑ p ∈ exposed S x s, (p:ℝ)⁻¹) ≤ ∑ i, rateAt S (x-s i) := by
  have a (i : Fin r) : rateAt S (x-s i) =
      ∑ p ∈ S, if (p:ℤ) ∣ x-s i then (p:ℝ)⁻¹ else 0 := by
    rw [rateAt,away,ite_eq_right (sub_ne_zero.mpr (h i)),marks,sum_filter]
  simp only [exposed,sum_filter,a]
  rw [sum_comm (s:=univ)]
  apply sum_le_sum
  intro p _
  split
  next e =>
    obtain ⟨i,hi,g⟩ := mem_image.mp e
    have t : (p:ℤ) ∣ x-s i := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,g,sub_self]
    apply le_trans _ (single_le_sum (f:=fun j =>
      if (p:ℤ) ∣ x-s j then (p:ℝ)⁻¹ else 0) (fun _ _ => by split <;> positivity) hi)
    exact (ite_eq_left t).symm.le
  exact sum_nonneg fun _ _ => by split <;> positivity

lemma cost_energy (hS : ∀ p ∈ S, Nat.Prime p) (x : ℤ) (s : Fin r → ℤ)
    (h : ∀ i, x ≠ s i) (hd : 2*r ≤ D) :
    euler (exposed S x s) ≤ 1 + ∑ i, energy D (away S (x-s i)) := by
  apply (euler_exp fun _ hp => hS _ (mem_filter.mp hp).1).trans
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cost_sum S x s h)
    (by norm_num : (0:ℝ) ≤ 2))).trans
  by_cases j : r = 0
  · subst r
    simp [Finset.univ_eq_empty]
  have : NeZero r := ⟨j⟩
  obtain ⟨i,hi,t⟩ := exists_max_image (univ : Finset (Fin r))
    (fun i => rateAt S (x-s i)) univ_nonempty
  have e := sum_le_sum (s:=univ) t
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have z : 0 ≤ rateAt S (x-s i) := sum_nonneg fun _ _ => by positivity
  have q : (2:ℝ)*r ≤ D := by exact_mod_cast hd
  have l := mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤2)
  rw [←mul_assoc] at l
  apply (exp_le_exp.mpr (l.trans (mul_le_mul_of_nonneg_right q z))).trans
  apply le_trans _ (add_le_add (le_refl (1:ℝ)) (single_le_sum
    (f:=fun j => energy D (away S (x-s j))) (fun _ _ => energy_nn _ _) hi))
  unfold rateAt energy
  linarith


end
end Linnik2.Cubes.Full.Strong

end

/- FreshCost -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

lemma combined (B y : ℕ) (hb : 0 < B) (x : ℤ) (s : Fin r → ℤ) (hd : 2*r ≤ D) :
    euler (exposed (primes y) x s) ≤
      residueMass B * (1 + ∑ i, energy D (away (band B y).support (x-s i))) +
        ∑ i, if x = s i then euler (primes y) else 0 := by
  have a : 0 ≤ residueMass B := zero_le_one.trans (residue_ge B)
  have u := show ∀ p ∈ primes y, Nat.Prime p from fun _ hp => (in_primes.mp hp).1
  have b (i : Fin r) (_ : i ∈ univ) :
      (0:ℝ) ≤ if x = s i then euler (primes y) else 0 := by
    split
    · exact euler_nn_on u
    exact le_rfl
  by_cases h : ∀ i, x ≠ s i
  · exact le_add_of_le_of_nonneg ((peel hb x s y).trans
      (mul_le_mul_of_nonneg_left (cost_energy (band B y).valid x s h hd) a)) (sum_nonneg b)
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply le_add_of_nonneg_of_le (mul_nonneg a (add_nonneg zero_le_one
    (sum_nonneg fun _ _ => energy_nn ..)))
  apply le_trans _ (single_le_sum b (mem_univ i))
  rw [ite_eq_left hi]
  exact euler_mono_on u (filter_subset ..)

def limit (B r : ℕ) (K : ℝ) :=
  residueMass B * (1 + (r:ℝ)*(exp 1 * (1+1))) + r*K

lemma limit_nn {K : ℝ} (h : 0 ≤ K) (B r : ℕ) : 0 ≤ limit B r K := by
  have a : 0 ≤ residueMass B := zero_le_one.trans (residue_ge B)
  unfold limit
  positivity


end
end Linnik2.Cubes.Full.Strong

end

/- FreshDiagonal -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}

lemma injective_row (ha : 0 < a) (w : ℤ) : Function.Injective (row w a) := by
  intro i j h
  unfold row at h
  have t := mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega) (sub_right_inj.mp h)
  exact (pow_right_strictMono₀ (by norm_num : (1:ℤ)<2)).injective t

lemma diagonal [NeZero M] (ha : 0 < a) (w v : ℤ) (y : ℕ) :
    (𝔼 i : Fin M, if row w a i.val = v then euler (primes y) else 0) ≤ euler (primes y)/M := by
  have g : (univ.filter fun i : Fin M => row w a i.val = v).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => Fin.ext (injective_row ha w ?_)
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,←sum_filter,sum_const,nsmul_eq_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left
    (euler_nn_on fun _ hp => (in_primes.mp hp).1) (Nat.cast_le_one.mpr g)) (Nat.cast_nonneg _)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshAverage -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]

lemma average_cost (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (hy : euler (primes y) / M ≤ K) (s : Fin r → ℤ) (hd : 2*r ≤ D)
    (hw : ∀ j, ∀ i : Fin M, (row w a i.val - s j).natAbs ≤ 2^(M^2)) :
    (𝔼 i : Fin M, euler (exposed (primes y) (row w a i.val) s)) ≤
      limit n.factorial r K := by
  apply (expect_le_expect fun i _ => combined n.factorial y (Nat.factorial_pos n)
    (row w a i.val) s hd).trans
  simp only [expect_add_distrib,←mul_expect,expect_const univ_nonempty,expect_sum_comm]
  unfold limit
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (residue_ge _))
    apply add_le_add le_rfl
    have t (j : Fin r) (_ : j ∈ univ) :
        (𝔼 i : Fin M, energy D (away (band n.factorial y).support (row w a i.val - s j))) ≤
          exp 1 * (1+1) := by
      have h (i : Fin M) : row w a i.val - s j = row (w-s j) a i.val := sub_right_comm ..
      simp_rw [h]
      exact energy_mean g ha hn (band_out _ _) (fun i => by rw [←h];exact hw j i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum t
  have l := sum_le_sum (s:=univ) fun j _ => (diagonal (M:=M) ha w (s j) y).trans hy
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using l

lemma toll_nn (s : Fin r → ℤ) (y : ℕ) : 0 ≤ toll y s :=
  prod_nonneg fun _ hp => pow_nonneg (zero_le_one.trans (factor_bounds
    (in_primes.mp hp).1.two_le).1) _

lemma average_toll (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (hy : euler (primes y) / M ≤ K) (s : Fin r → ℤ) (hd : 2*r ≤ D)
    (hw : ∀ j, ∀ i : Fin M, (row w a i.val - s j).natAbs ≤ 2^(M^2)) :
    (𝔼 i : Fin M, toll y (addSite (row w a i.val) s)) ≤
      limit n.factorial r K * toll y s := by
  simp only [add_toll,←expect_mul]
  exact mul_le_mul_of_nonneg_right (average_cost g ha hn hy s hd hw) (toll_nn _ _)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshList -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]

def seqAt (v : Fin r → ℤ) (a : ℕ) (j : Fin r → Fin M) (i : Fin r) := row (v i) a (j i).val

def Room (v : Fin r → ℤ) (a M : ℕ) := ∀ i j, ∀ u z : Fin M,
  (row (v i) a u.val - row (v j) a z.val).natAbs ≤ 2^(M^2)

def budget (B r : ℕ) (K : ℝ) := ∏ j ∈ range r, limit B j K

omit [NeZero M] in
lemma cons_at (v : Fin (r+1) → ℤ) (a : ℕ) (j : Fin r → Fin M) (u : Fin M) :
    seqAt v a ((Fin.consEquiv (fun _ : Fin (r+1) => Fin M)) (u,j)) =
      addSite (row (v 0) a u.val) (seqAt (fun i => v i.succ) a j) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [seqAt,Fin.consEquiv_apply,addSite]

omit [NeZero M] in
lemma peel_mean (f : (Fin (r+1) → Fin M) → ℝ) :
    (𝔼 i, f i) = 𝔼 j, 𝔼 u, f ((Fin.consEquiv (fun _ : Fin (r+1) => Fin M)) (u,j)) := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Fin M)
  apply Eq.trans (Fintype.expect_equiv e.symm f (fun x => f (e x))
    (fun i => by rw [e.apply_symm_apply]))
  rw [pair_average,expect_comm]

lemma empty_toll (s : Fin 0 → ℤ) (y : ℕ) : toll y s = 1 := by
  simp [toll,penalty]

lemma list_mean (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (hk : 0 ≤ K) (hy : euler (primes y) / M ≤ K)
    (v : Fin r → ℤ) (hd : 2*r ≤ D) (hw : Room v a M) :
    (𝔼 j : Fin r → Fin M, toll y (seqAt v a j)) ≤ budget n.factorial r K := by
  induction r with
  | zero =>
    simp only [empty_toll,expect_const univ_nonempty,budget,range_zero,prod_empty,le_refl]
  | succ r ih =>
    let z : Fin r → ℤ := fun i => v i.succ
    have t := ih z (by omega) (fun i j => hw i.succ j.succ)
    rw [peel_mean]
    simp only [cons_at]
    apply (expect_le_expect fun j _ => average_toll g ha hn hy (seqAt z a j)
      (by omega) (fun i u => hw 0 i.succ u (j i))).trans
    rw [←mul_expect,budget,prod_range_succ,mul_comm _ (limit ..)]
    exact mul_le_mul_of_nonneg_left t (limit_nn hk _ _)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshWrap -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]

def pulse (a M : ℕ) (i : Fin M) : ZMod N := ↑(a*2^i.val:ℕ)

def pad (N : ℕ) (k : Fin r → Bool) (i : Fin r) : ℤ := if k i then N else 0

omit [NeZero M] in
lemma pulse_lt (h : a*2^M < N) (i : Fin M) : a*2^i.val < N :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) i.isLt.le)) h

omit [NeZero M] in
lemma pad_room (h : a*2^M < N) (g : 2*N ≤ 2^(M^2)) (k : Fin r → Bool) :
    Room (pad N k) a M := by
  intro i j u v
  have t (i : Fin r) : 0 ≤ pad N k i ∧ pad N k i ≤ N := by unfold pad; split <;> omega
  have l (z : Fin M) : (a:ℤ)*2^z.val < N := by exact_mod_cast pulse_lt h z
  have : 0 ≤ (a:ℤ)*2^u.val := by positivity
  have : 0 ≤ (a:ℤ)*2^v.val := by positivity
  unfold row
  have := t i
  have := t j
  have := l u
  have := l v
  omega

omit [NeZero M] in
lemma pad_eq [NeZero N] (h : a*2^M < N) (k : Fin r → Bool) (j : Fin r → Fin M) :
    -shiftVal ((pulse (N:=N) a M) ∘ j) k = seqAt (pad N k) a j := by
  funext i
  simp only [Pi.neg_apply,shiftVal,Function.comp_apply,pulse,seqAt,pad,row]
  rw [ZMod.val_natCast_of_lt (pulse_lt h _),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  split <;> ring

lemma wrapped_mean [NeZero N] (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (hk : 0 ≤ K) (hy : euler (primes y) / M ≤ K) (hd : 2*r ≤ D)
    (h : a*2^M < N) (v : 2*N ≤ 2^(M^2)) (k : Fin r → Bool) :
    (𝔼 j : Fin r → Fin M, toll y (-shiftVal ((pulse (N:=N) a M) ∘ j) k)) ≤
      budget n.factorial r K := by
  simp only [pad_eq h]
  exact list_mean g ha hn hk hy _ hd (pad_room h v k)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshFull -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]

variable [NeZero N]
open Model

omit [NeZero M] in
lemma power_expand (a M r : ℕ) (P : ZMod N → ℝ) :
    (𝔼 x, shift (-(pulse a M)) P x ^ r) =
      𝔼 j : Fin r → Fin M, 𝔼 t, ∏ i, P (t - pulse a M (j i)) := by
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  have h := prod_average (I:=Fin r) (J:=Fin M) (fun _ i => P (x-pulse a M i))
  simp only [prod_const,card_univ,Fintype.card_fin,sub_eq_add_neg] at h
  simpa only [shift_at,Pi.neg_apply,sub_eq_add_neg] using h

def marginalBound (B r : ℕ) (K : ℝ) :=
  (Bins.const (Fin r) 40+2) * (2:ℝ)^r * budget B r K

/-- All fixed dyadic marginal moments of both arithmetic weights.
The constant is independent of the arithmetic wheel B and its progression length N.
Only the auxiliary factorial n! and K occur in the bound. -/
theorem full_moment [NeZero (wheel B)]
    (g : Rows D n M) (ha : 0 < a) (hn : a ≤ n)
    (hk : 0 ≤ K) (hy : euler (primes y) / M ≤ K) (hd : 2*r ≤ D)
    (h : a*2^M < wheel B*N) (v : 2*(wheel B*N) ≤ 2^(M^2))
    (hb : 0 < B) (hw : wheel B ≤ y) (hN : (y^640)^(4*r) ≤ N) (b : Bool) :
    (𝔼 x : ZMod (wheel B*N), shift (-(pulse a M)) (source b B y) x ^ r) ≤
      marginalBound n.factorial r K := by
  rw [power_expand]
  have t : (y^640)^(4*Fintype.card (Fin r)) ≤ N := by simpa only [Fintype.card_fin] using hN
  apply (expect_le_expect fun j _ => correlation hb hw t b ((pulse (N:=wheel B*N) a M) ∘ j)).trans
  rw [←mul_expect,expect_sum_comm,marginalBound,mul_assoc]
  have l : 0 ≤ Bins.const (Fin r) 40 := by unfold Bins.const;positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := sum_le_sum (s:=univ) fun k _ => wrapped_mean g ha hn hk hy hd h v k
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using e


end
end Linnik2.Cubes.Full.Strong

end

/- FreshUniform -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]

variable {c : ℕ} [NeZero N] [NeZero (wheel B)]
open Model

structure Window (c n M B y N : ℕ) (K : ℝ) : Prop where
  steps : Rows 16 n M
  fixed : c ≤ n
  cost : 0 ≤ K
  cutoff : euler (primes y) / M ≤ K
  inside : c*2^M < wheel B*N
  space : 2*(wheel B*N) ≤ 2^(M^2)
  nonzero : 0 < B
  base : wheel B ≤ y
  power : (y^640)^(4*8) ≤ N

lemma Window.moment (g : Window c n M B y N K) (ha : 0 < a) (hc : a ≤ c)
    (hr : r ≤ 8) (b : Bool) :
    (𝔼 x : ZMod (wheel B*N), shift (-(pulse a M)) (source b B y) x ^ r) ≤
      marginalBound n.factorial r K :=
  full_moment g.steps ha (hc.trans g.fixed) g.cost g.cutoff
    (by omega) ((Nat.mul_le_mul_right _ hc).trans_lt g.inside) g.space g.nonzero g.base
    ((Nat.pow_le_pow_right (pow_pos ((wheel_pos g.nonzero).trans_le g.base) _)
      (Nat.mul_le_mul_left 4 hr)).trans g.power) b

omit [NeZero N] in
lemma source_nn (b : Bool) (B y : ℕ) (x : ZMod (wheel B*N)) : 0 ≤ source b B y x := by
  cases b
  · exact scale_nn ..
  exact mul_nonneg (scale_nn ..) (thick_nn ..)

lemma moment_mono {P U : ZMod N → ℝ} {C : ℝ} (hp : ∀ x, 0 ≤ P x)
    (hu : ∀ x, P x ≤ C*U x) (a M r : ℕ) :
    (𝔼 x, shift (-(pulse a M)) P x ^ r) ≤ C^r * 𝔼 x, shift (-(pulse a M)) U x ^ r := by
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  apply pow_le_pow_left₀ (expect_nonneg fun _ _ => hp _)
  rw [shift_at,mul_expect]
  exact expect_le_expect fun _ _ => hu _


end
end Linnik2.Cubes.Full.Strong

end

/- FreshControl -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]
variable {c d : ℕ} [NeZero N] [NeZero (wheel B)]
open Model Coupling

def allowance (n : ℕ) (K F : ℝ) :=
  marginalBound n.factorial 2 K * F * marginalBound n.factorial 3 K ^ 2

lemma Window.price (g : Window c n M B y N K) (ha : 0 < a) (hc : a ≤ c)
    (hd : 0 < d) (hD : d ≤ c) (b : Bool) {f : ZMod (wheel B*N) → ℝ} {F : ℝ}
    (hf : (𝔼 x, f x ^ 8) ≤ F) :
    Price (source b B y) (pulse a M) (pulse d M) f ≤ allowance n K F := by
  have e : 0 ≤ (𝔼 x, f x ^ 8) := expect_nonneg fun _ _ => by positivity
  have t : 0 ≤ marginalBound n.factorial 2 K := (size_nn _).trans
    (g.moment ha hc (by decide : 2 ≤ 8) b)
  have v (x : ZMod (wheel B*N)) : 0 ≤ shift (-(pulse d M)) (source b B y) x :=
    expect_nonneg fun _ _ => source_nn ..
  apply mul_le_mul (mul_le_mul (g.moment ha hc (by decide : 2 ≤ 8) b) hf e t)
    _ (sq_nonneg _) (mul_nonneg t (e.trans hf))
  exact pow_le_pow_left₀ (expect_nonneg fun x _ => pow_nonneg (v x) _)
    (g.moment hd hD (by decide : 3 ≤ 8) b) 2

theorem Window.control (g : Window c n M B y N K) (ha : 0 < a) (hc : a ≤ c)
    (hd : 0 < d) (hD : d ≤ c) (b : Bool) {f t : ZMod (wheel B*N) → ℝ} {F T A H : ℝ}
    (hf : (𝔼 x, f x ^ 8) ≤ F) (ht : (𝔼 x, t x ^ 8) ≤ T)
    (hu : allowance n K F ≤ A^8) (hv : allowance n K T ≤ H^8) :
    Controlled (source b B y) (pulse a M) (pulse d M) f t A H :=
  ⟨fun _ => source_nn .., (g.price ha hc hd hD b hf).trans hu, (g.price hd hD ha hc b ht).trans hv⟩


end
end Linnik2.Cubes.Full.Strong

end

/- FreshPrime -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a p y r L N B M n D : ℕ} {S : Finset ℕ} {w : ℤ}
variable {K : ℝ} [NeZero M]
variable {c d : ℕ} [NeZero N] [NeZero (wheel B)]
open Model Coupling

variable {I : Type*} [Fintype I] {L' m C : ℕ}

omit [NeZero N] in
lemma positive_prime (y : ℕ) (x : ZMod N) : 0 ≤ prime y x := by
  unfold prime
  split
  · exact log_natCast_nonneg _
  exact le_rfl

theorem Window.prime_moment (g : Window c n M B y N K)
    (h : Good B y) (u : Bounds I B L' m N y C)
    (ha : 0 < a) (hc : a ≤ c) (hr : r ≤ 8) :
    (𝔼 x : ZMod (wheel B*N), shift (-(pulse a M)) (prime y) x ^ r) ≤
      costFactor (powerCap I)^r * marginalBound n.factorial r K := by
  have t (x : ZMod (wheel B*N)) : prime y x ≤ costFactor (powerCap I) * major B y x :=
    (dominate h u x).2
  apply (moment_mono (positive_prime y) t a M r).trans
  exact mul_le_mul_of_nonneg_left (g.moment ha hc hr true) (pow_nonneg (factor_pos _) _)

theorem Window.mixed_square (g : Window c n M B y N K)
    (h : Good B y) (u : Bounds I B L' m N y C)
    (ha : 0 < a) (hc : a ≤ c) {f : ZMod (wheel B*N) → ℝ} {F : ℝ}
    (hf : (𝔼 x, f x ^ 4) ≤ F) :
    pair (shift (-(pulse a M)) (prime y)) (fun x => f x^2) ≤
      sqrt (costFactor (powerCap I)^2 * marginalBound n.factorial 2 K * F) := by
  have p := g.prime_moment h u ha hc (by decide : 2 ≤ 8)
  apply le_sqrt_of_sq_le
  apply (expect_mul_sq_le_sq_mul_sq univ _ _).trans
  simp only [←pow_mul]
  exact mul_le_mul p hf (expect_nonneg fun x _ => (show Even 4 by decide).pow_nonneg (f x))
    ((expect_nonneg fun _ _ => sq_nonneg _).trans p)


end
end Linnik2.Cubes.Full.Strong

end

/- StrongDuo -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

theorem two_tests (h : Prepared Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Bounds Bool n.factorial M m N y (n*2^n.factorial))
    (s t : Input n N m R) (a b : Dom n N) :
    |𝔼 x, (major n.factorial y x - omegaW n.factorial x) *
      (s.run M (x+a) * t.run M (x+b))| ≤ R^2 * σ := by
  let d := fun i : Bool => if i then t.a else s.a
  let u := fun i : Bool => if i then translate b t.u else translate a s.u
  have p : ∀ i k, 0 < d i k := by intro i k;unfold d;split;exact t.pos k;exact s.pos k
  have c : ∀ i k, d i k ≤ n := by intro i k;unfold d;split;exact t.cap k;exact s.cap k
  have q : ∀ i x, |u i x| ≤ R := by intro i x;unfold u;split;exact t.bnd _;exact s.bnd _
  have l := deep_test h hs hR g d p c u q (fun _ => 1) (fun _ _ => by simp)
  simp only [one_mul,d,u,Fintype.card_bool] at l
  simp only [Input.run,shift_dyads]
  exact (show _ by
    simpa only [Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm] using l)

open Coupling
variable [Nonempty J]

theorem joint_bound (h : Prepared Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Bounds Bool n.factorial M m N y (n*2^n.factorial))
    (s t : Input n N m R) (a b : J → Dom n N) :
    |joint (major n.factorial y) a b (s.run M) (t.run M) -
      joint (omegaW n.factorial) a b (s.run M) (t.run M)| ≤ R^2 * σ := by
  simp only [joint,←expect_sub_distrib,←sub_mul]
  rw [expect_comm]
  exact (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun i _ => two_tests h hs hR g s t (a i) (b i))


end
end Linnik2.Cubes.Full.Strong

end

/- StrongFusion -/
section
namespace Linnik2.Cubes.Full.Strong
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {k : ℕ}

open Coupling
variable [Nonempty J] {a b : J → Dom n N} {s t : Input n N m R}
open Model
variable {f g : Dom n N → ℝ} {θ e L A D δ η : ℝ}

/-- Fusion with exact arithmetic weights and two independent-word approximants.
The marginal bounds and the gate error are explicit hypotheses. -/
theorem fusion (h : Prepared Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hσ : 0 ≤ σ) (hR : 0 < R) (q : Bounds Bool n.factorial M m N y (n*2^n.factorial))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-a) (prime y)-f) (Fusion.gate θ ∘ f) ≤ e)
    (hm : pair (shift (-b) (prime y)) (fun x => (g x)^2) ≤ L)
    (h₁ : Controlled (major n.factorial y) a b f (t.run M) A D)
    (h₂ : Controlled (omegaW n.factorial) a b f (t.run M) A D)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hs : size (f-s.run M) ≤ η^2) (ht : size (g-t.run M) ≤ δ^2) :
    θ * pair (prime y) (shift b g) ≤ sqrt (θ*(θ^2/4+e)*L) +
      costFactor (powerCap Bool)*(residueMass n.factorial * pair f (shift (b-a) g) +
        (2*(A*δ+D*η) + R^2*σ)) := by
  have hp (x : Dom n N) : 0 ≤ prime y x := by
    unfold prime
    split
    · exact log_natCast_nonneg _
    exact le_rfl
  exact Coupling.fuse hp hf hg hθ hgate hm (factor_pos _) (fun x => (dominate h.1 q x).2)
    (omegaW_cap _) h₁ h₂ ha hd hδ hη hs ht (joint_bound h hσ hR q s t a b)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshMixture -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a c d m B M n l y N : ℕ} [NeZero N] {σ R K : ℝ}
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
open Model Coupling

def sampleMix (s : I → Input n N m R) (M : ℕ) (x : Dom n N) := 𝔼 i, (s i).run M x

omit [Nonempty I] in
lemma expect_ceil {f : I → ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ univ, f i ≤ R) : (𝔼 i, f i) ≤ R := by
  by_cases j : (univ : Finset I).Nonempty
  · exact expect_le j h
  rw [not_nonempty_iff_eq_empty.mp j,expect_empty]
  exact hR

omit [NeZero N] [Nonempty I] in
lemma mix_bound (s : I → Input n N m R) (M : ℕ) (x : Dom n N) (hR : 0 < R) :
    |sampleMix s M x| ≤ R := by
  apply (abs_expect_le _ _).trans
  refine expect_ceil hR.le fun i _ => ?_
  exact (abs_expect_le _ _).trans (expect_ceil hR.le fun _ _ => (s i).bnd _)

omit [Nonempty I] in
lemma mix_eighth (s : I → Input n N m R) (M : ℕ) (hR : 0 < R) :
    (𝔼 x, sampleMix s M x ^ 8) ≤ R^8 := by
  apply expect_le univ_nonempty
  intro x _
  simpa only [Even.pow_abs (show Even 8 by decide)] using
    pow_le_pow_left₀ (abs_nonneg _) (mix_bound s M x hR) 8

variable {G L : Type*} [AddCommGroup G] [Fintype G] [Fintype L]

omit [Nonempty I] in
lemma mix_left (p : G → ℝ) (a b : L → G) (s : I → G → ℝ) (t : G → ℝ) :
    joint p a b (fun x => 𝔼 i, s i x) t = 𝔼 i, joint p a b (s i) t := by
  simp only [joint,expect_mul,mul_expect]
  rw [expect_comm (f:=fun i x => 𝔼 l, p x * (s i (x+a l) * t (x+b l)))]
  exact expect_congr rfl fun _ _ => expect_comm ..

omit [Nonempty I] [Nonempty J] in
lemma mix_both (p : G → ℝ) (a b : L → G) (s : I → G → ℝ) (t : J → G → ℝ) :
    joint p a b (fun x => 𝔼 i, s i x) (fun x => 𝔼 j, t j x) =
      𝔼 i, 𝔼 j, joint p a b (s i) (t j) := by
  rw [mix_left]
  refine expect_congr rfl fun i _ => ?_
  rw [Coupling.swap,mix_left]
  exact expect_congr rfl fun _ _ => Coupling.swap ..


end
end Linnik2.Cubes.Full.Strong

end

/- FreshPair -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a c d m B M n l y N : ℕ} [NeZero N] {σ R K : ℝ}
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
open Model Coupling

variable {L : Type*} [Fintype L] [Nonempty L]

theorem mix_pair (h : Prepared Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hs : 0 ≤ σ) (hR : 0 < R) (q : Bounds Bool n.factorial M m N y (n*2^n.factorial))
    (s : I → Input n N m R) (t : J → Input n N m R) (a b : L → Dom n N) :
    |joint (major n.factorial y) a b (sampleMix s M) (sampleMix t M) -
      joint (omegaW n.factorial) a b (sampleMix s M) (sampleMix t M)| ≤ R^2 * σ := by
  unfold sampleMix
  simp only [mix_both,←expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  refine expect_le univ_nonempty fun i _ => ?_
  exact (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun j _ => joint_bound h hs hR q (s i) (t j) a b)

def tariff (n : ℕ) (K F : ℝ) := 1 + |allowance n K F|

lemma tariff_nn (n : ℕ) (K F : ℝ) : 0 ≤ tariff n K F := by unfold tariff; positivity

lemma tariff_le (n : ℕ) (K F : ℝ) : allowance n K F ≤ tariff n K F ^ 8 := by
  have e : 1 ≤ tariff n K F := le_add_of_nonneg_right (abs_nonneg _)
  apply le_trans _ (le_self_pow₀ e (by decide : (8:ℕ) ≠ 0))
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)


end
end Linnik2.Cubes.Full.Strong

end

/- FreshFusion -/
section
namespace Linnik2.Cubes.Full.Strong
open Finset Real AP Sieve Sieve.Shell Filter
open Wheel hiding euler
open scoped BigOperators
noncomputable section

variable {a c d m B M n l y N : ℕ} [NeZero N] {σ R K : ℝ}
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
open Model Coupling

variable [NeZero M] {s : I → Input n N m R} {t : J → Input n N m R}
variable {f g : Dom n N → ℝ} {θ e F G T δ η : ℝ}

abbrev track (n N M a : ℕ) : Fin (M*n.factorial) → Dom n N := pulse a (M*n.factorial)

/-- A finite conditional comparison. Neither the majorant nor periodic
endpoint moments are assumed. Both approximants can be signed mixtures. -/
theorem compare (h : Prepared Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hσ : 0 ≤ σ) (hR : 0 < R) (q : Bounds Bool n.factorial M m N y (n*2^n.factorial))
    (w : Window c l (M*n.factorial) n.factorial y N K)
    (ha : 0 < a) (hac : a ≤ c) (hd : 0 < d) (hdc : d ≤ c)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-(track n N M a)) (prime y)-f) (Fusion.gate θ ∘ f) ≤ e)
    (hf8 : (𝔼 x, f x ^ 8) ≤ F) (hg4 : (𝔼 x, g x ^ 4) ≤ G)
    (ht8 : (𝔼 x, sampleMix t M x ^ 8) ≤ T) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hs : size (f-sampleMix s M) ≤ η^2) (ht : size (g-sampleMix t M) ≤ δ^2) :
    θ * pair (prime y) (shift (track n N M d) g) ≤
      sqrt (θ*(θ^2/4+e)*sqrt (costFactor (powerCap Bool)^2 * marginalBound l.factorial 2 K * G)) +
      costFactor (powerCap Bool)*(residueMass n.factorial *
        pair f (shift (track n N M d-track n N M a) g) +
        (2*(tariff l K F*δ+tariff l K T*η) + R^2*σ)) := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  have c₁ := w.control ha hac hd hdc true hf8 ht8 (tariff_le ..) (tariff_le ..)
  have c₂ := w.control ha hac hd hdc false hf8 ht8 (tariff_le ..) (tariff_le ..)
  exact Coupling.fuse (positive_prime y) hf hg hθ hgate
    (w.mixed_square h.1 q hd hdc hg4) (factor_pos _) (fun x => (dominate h.1 q x).2)
    (omegaW_cap _) c₁ c₂ (tariff_nn ..) (tariff_nn ..) hδ hη hs ht (mix_pair h hσ hR q s t _ _)


end
end Linnik2.Cubes.Full.Strong

end

/- StreamSparse -/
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

lemma sparse_mean (hd : 0 < d) [NeZero M] (u : Fin (d*M) → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (𝔼 i : Fin M, u ⟨d*i.val,Nat.mul_lt_mul_of_pos_left i.isLt hd⟩) ≤ (d:ℝ) * 𝔼 i, u i := by
  let e (i : Fin M) : Fin (d*M) := ⟨d*i.val,Nat.mul_lt_mul_of_pos_left i.isLt hd⟩
  have hi : Injective e := fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Fin.val h))
  have h : (∑ i : Fin M, u (e i)) ≤ ∑ i, u i := by
    rw [←sum_image (f:=u) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu i)
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_mul]
  rw [show (d:ℝ) * ((∑ i, u i) / (d * (M:ℝ))) = (∑ i, u i)/(M:ℝ) by field_simp]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma sparse_major (hd : 0 < d) [NeZero (span d X)] (hf : ∀ x, 0 ≤ f x) (h : ℕ) (x : ZMod X) :
    shift (-(ray X d h)) f x ≤ d*shift (-(pulse (2*h) (d*span d X))) f x := by
  have hs := sparse_mean (M:=span d X) hd (fun i => f (x-pulse (2*h) _ i)) (fun _ => hf _)
  have hh (i : Fin (span d X)) : h*2^(d*i.val+1)=2*h*2^(d*i.val) := by rw [pow_succ];ring
  simpa only [shift_at,ray,pulse,Pi.neg_apply,sub_eq_add_neg,hh] using hs


end
end Linnik2.Cubes.Full.Half

end

/- StreamLevel -/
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

def ampPrice := exp (eulerMascheroniConstant+1)*2000000

lemma ampPrice_pos : 0 ≤ ampPrice := by unfold ampPrice;positivity

lemma amp_inside (hd : 0 < d) (h : ℕ) :
    ∀ᶠ X : ℕ in atTop, h*2^(d*span d X) < X := by
  have ht := power_fit (W:=1) h (show (0.05:ℝ)<1 by norm_num)
  filter_upwards [ht,eventually_ge_atTop 1] with X hX hx
  rw [one_mul,rpow_one] at hX
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (span_level hd hx) (Nat.cast_nonneg h)).trans_lt hX

lemma amp_version (hd : 0 < d) (hW : 0 < W) (I : Type*) [Fintype I] :
    ∀ᶠ N : ℕ in atTop, Shell.euler (primes (smallCut I N))/(↑(d*span d (W*N):ℕ):ℝ) ≤ ampPrice := by
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (cut_grows I)
  filter_upwards [h₁.eventually euler_range, (cut_grows I).eventually_ge_atTop 1,
    (dilation hW).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hy h
  have hh : smallCut I N ≤ W*N :=
    (Nat.le_self_pow (by unfold degree;positivity : degree I ≠ 0) _).trans
      ((Nat.pow_nthRoot_le (Or.inl (by unfold degree;positivity))).trans (Nat.le_mul_of_pos_left N hW))
  have hx := (log_le_log (by positivity) (Nat.cast_le.mpr hh :
    (smallCut I N:ℝ) ≤ (↑(W*N:ℕ):ℝ))).trans (span_lower d (W*N) hd h)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hd h)),Nat.cast_mul]
  exact hN.2.trans ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq (by unfold ampPrice;ring))


end
end Linnik2.Cubes.Full.Half

end

/- StreamRoom -/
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

omit [NeZero N] in
lemma cut_power (k : ℕ) (hk : k ≤ degree Unit) (hy : 0 < smallCut Unit N) :
    smallCut Unit N ^ k ≤ N := by
  have h : smallCut Unit N ^ degree Unit ≤ N := Nat.pow_nthRoot_le (Or.inl (by unfold degree;positivity))
  exact (Nat.pow_le_pow_right hy hk).trans h

lemma amp_window (hd : 0 < d) (h : ℕ) :
    ∃ j : ℕ, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
      Window h j (d*span d (wheel n.factorial*N)) n.factorial (smallCut Unit N) N ampPrice := by
  obtain ⟨j,hj,h₀⟩ := ((Strong.rows_ready (by decide : 0 < 16)).and
    (eventually_ge_atTop h)).exists
  refine ⟨j,?_⟩
  intro n
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := dilation hw
  have hl : Tendsto (fun X => d*span d X) atTop atTop := (dilation hd).comp (span_grows hd)
  filter_upwards [ht.eventually (hl.eventually hj),amp_version hd hw Unit,
    ht.eventually (amp_inside hd h),ht.eventually (span_capacity hd),
    (cut_grows Unit).eventually_ge_atTop (wheel n.factorial)] with N h₁ h₂ h₃ h₄ h₅
  have hy := hw.trans_le h₅
  refine ⟨h₁,h₀,ampPrice_pos,h₂,h₃,h₄.trans ?_,hb,h₅,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hd) 2)
  rw [←pow_mul]
  have he : 640 * (4 * 8) ≤ degree Unit := by unfold degree;omega
  exact cut_power _ he hy


end
end Linnik2.Cubes.Full.Half

end

/- StreamActual -/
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

lemma shifted_mono {ι : Type*} [Fintype ι] (a : ι → ZMod X) (hf : ∀ x, f x ≤ g x) (x : ZMod X) :
    shift a f x ≤ shift a g x := expect_le_expect fun _ _ => hf _

variable [NeZero (span d (wheel n.factorial*N))]

lemma amp_prime (hd : 0 < d) (hh : 0 < h)
    (hg : Window (2*h) q (d*span d (wheel n.factorial*N)) n.factorial (smallCut Unit N) N ampPrice)
    (hy : Good n.factorial (smallCut Unit N))
    (hN : Strong.Bounds Unit n.factorial M m N (smallCut Unit N) C) (hr : r ≤ 8) :
    (𝔼 x, shift (-(ray _ d h)) (P (wheel n.factorial*N)) x ^ r) ≤
      d^r * (toll Unit ^ r * marginalBound q.factorial r ampPrice) := by
  let X := wheel n.factorial*N
  have hw := wheel_pos (Nat.factorial_pos n)
  have hx := Nat.mul_pos hw (NeZero.pos N)
  have hl := cut_le (I:=Unit) hx (Nat.le_mul_of_pos_left N hw)
  have hc : ∀ x : Dom n N, P X x ≤ prime (smallCut Unit N) x := by
    intro x
    rw [P,prime,prime]
    split
    · next hy => rw [ite_eq_left ⟨hy.1,hl.trans_lt hy.2⟩]
    exact Strong.positive_prime _ x
  let : NeZero (d*span d (wheel n.factorial*N)) := ⟨(Nat.mul_pos hd (NeZero.pos _)).ne'⟩
  have hz := hg.prime_moment hy hN (Nat.mul_pos (by decide : 0 < 2) hh) le_rfl hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  apply pow_le_pow_left₀ (shift_positive _ (fun y => (P_range y).1) _)
  exact (shifted_mono _ hc x).trans (sparse_major hd (Strong.positive_prime _) h x)


end
end Linnik2.Cubes.Full.Half

end

/- StreamMoment -/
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

theorem prime_marginal (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (𝔼 x, shift (-(ray _ d h)) (P (wheel n.factorial*N)) x ^ r) ≤ D := by
  obtain ⟨q,hq⟩ := amp_window hd (2*h)
  let D := (d:ℝ)^r * (toll Unit ^ r * marginalBound q.factorial r ampPrice)
  refine ⟨|D|+1,by positivity,?_⟩
  intro n
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [hq n,fit_strong Unit hw hb 1 1,(cut_grows Unit).eventually (good_eventually hb),
    (dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hy hY hl
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  exact (amp_prime hd hh hN hY hy hr).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))


end
end Linnik2.Cubes.Full.Half

end

/- ModelCovariance -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}

lemma wcs (hw : ∀ x, 0 ≤ w x) (f g : G → ℝ) :
    pair (w*f) g ^ 2 ≤ wsize w f * wsize w g := by
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun x => Real.sqrt (w x)*f x) (fun x => Real.sqrt (w x)*g x)
  simp only [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),Real.mul_self_sqrt (hw _),
    mul_pow,Real.sq_sqrt (hw _)] at h
  simpa only [pair,Pi.mul_apply,wsize,mul_assoc] using h

lemma wmono (hw : ∀ x, w x ≤ R*p x) (f : G → ℝ) :
    wsize w f ≤ R*wsize p f := by
  rw [wsize,wsize,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw x) (sq_nonneg _)

lemma wsize_bounded (hw : ∀ x, 0 ≤ w x) (hf : f ∈ Cube G R) :
    wsize w f ≤ (𝔼 x, w x) * R^2 := by
  rw [expect_mul]
  refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cube.mp hf _) _

omit [Fintype G] in
lemma triple_abs {x y z C L : ℝ} (hx : x^2 ≤ R*L) (hy : y^2 ≤ U*L) (hz : z^2 ≤ C*L) :
    (x-y-z)^2 ≤ 3*(R+U+C)*L := by
  linarith only [hx,hy,hz,sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]


end
end Linnik2.Model

end

/- StreamDual -/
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

structure Tempered (n N d h : ℕ) [NeZero N] (Z : Dom n N → ℝ) (R : ℝ) : Prop where
  base : ∀ f, pair Z f ^ 2 ≤ R*(wsize (omegaW n.factorial) f + wsize (P (wheel n.factorial*N)) f)
  moved : ∀ f, pair Z (shift (ray _ d h) f) ^ 2 ≤ R*wsize (ridge n _ d h) f

lemma color_cube (l : (ZMod w)ˣ) : color l ∈ Cube (ZMod X) w.totient :=
  cube.mpr fun x => (abs_of_nonneg (color_nn l x)).le.trans (color_le l x)

lemma local_mass (l : (ZMod w)ˣ) : (𝔼 x : Dom n N, localWheel n N l x) ≤ w.totient := by
  have he := wheel_mean (N:=N) (Nat.factorial_pos n)
  refine le_trans ?_ (show (w.totient:ℝ)*(𝔼 x : Dom n N, omegaW n.factorial x) ≤ w.totient by rw [he,mul_one])
  rw [mul_expect]
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (color_le l x) (scale_nn _ _)

lemma local_abs (l : (ZMod w)ˣ) (hF : wsize (localWheel n N l) F ≤ 5)
    (f : Dom n N → ℝ) {e c : ℝ}
    (hu : pair (P (wheel n.factorial*N)*color l) f ^ 2 ≤ c*e)
    (he : wsize (omegaW n.factorial) f ≤ e) :
    pair (localPrime n N l-localWheel n N l*F) f ^ 2 ≤
      3*(c+(w.totient:ℝ)^2+5*w.totient)*e := by
  have hp : localPrime n N l = P (wheel n.factorial*N)*color l - localWheel n N l := by
    funext x
    rw [localPrime,Pi.sub_apply,Pi.mul_apply,localWheel,mul_sub,mul_comm (P _ x)]
  have hy' : ∀ x, 0 ≤ localWheel n N l x := fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  have hv : wsize (localWheel n N l) f ≤ (w.totient:ℝ)*e :=
    (wmono (p:=omegaW n.factorial) (fun x =>
      mul_le_mul_of_nonneg_right (color_le l x) (scale_nn _ _)) f).trans
      (mul_le_mul_of_nonneg_left he (by positivity))
  rw [hp,pair_sub,pair_sub]
  refine triple_abs hu ?_ ?_
  · have h₁ := wcs hy' 1 f
    rw [mul_one] at h₁
    refine h₁.trans ?_
    rw [show wsize (localWheel n N l) 1 = 𝔼 x, localWheel n N l x by simp [wsize],sq,mul_assoc]
    exact mul_le_mul (local_mass l) hv (wsize_nn hy' _) (by positivity)
  · rw [mul_assoc]
    exact (wcs hy' _ f).trans (mul_le_mul hF hv (wsize_nn hy' _) (by norm_num))


end
end Linnik2.Cubes.Full.Half

end
