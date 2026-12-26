import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U15
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger016 for the common LinnikFiveUnconditional environment.

/- TrimFinish -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

open Fusion

structure TrimTests (y z s χ : G → ℝ) (C θ ε : ℝ) : Prop where
  diff : |pair (y-z) (discrepancy C χ s)| ≤ ε
  moment : |pair (y-z) ((trimmed C χ s)^7)| ≤ ε
  gate : |pair (y-z) (insideGate C θ χ s)| ≤ ε

structure TrimmedResult (y s χ v : G → ℝ) (A θ ε : ℝ) : Prop where
  pos : ∀ x, 0 ≤ v x
  eighth : (𝔼 x, v x ^ 8) ≤ 6+256*A
  small : size (χ*s-v) ≤ 14*ε
  gate : pair (y-v) (Fusion.gate θ ∘ v) ≤
    3*ε + Real.sqrt (14*ε) + Real.sqrt (A*ε)

lemma Compared.mild (h : Compared s u z t η δ) (he : 0 < ε) (ht : ∀ x, 0 ≤ t x)
    (ht' : (𝔼 x, t x) ≤ 2) (hd : 0 ≤ δ)
    (hB : 0 ≤ B) (hn : B*η ≤ ε) (hδ : δ*(2*B^2) ≤ ε^2)
    (hf : f ∈ Cube G B) (hf' : |pair (y-z) f| ≤ ε) : |pair (y-s) f| ≤ 3*ε := by
  have hv := (wsize_bounded ht hf).trans (mul_le_mul_of_nonneg_right ht' (sq_nonneg _))
  exact (h.error hf hB hn ((mul_le_mul_of_nonneg_left hv hd).trans hδ) he.le hf').trans_eq (by ring)

theorem Compared.trimmed (h : Compared s u z t η δ) (hc : 0 < C) (he : 0 < ε)
    (he' : ε ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hm : BinaryMask χ) (hy : ∀ x, 0 ≤ y x) (h₂ : size y ≤ A) (h₈ : (𝔼 x, y x^8) ≤ A)
    (hA : A/C^6 ≤ ε) (hs : χ*s ∈ Cube G B) (hb : 0 ≤ B) (hn : (B+C)*η ≤ ε)
    (ht : δ*wsize t (discrepancy C χ s) ≤ ε*(size (discrepancy C χ s)/2 + ε))
    (ht₀ : ∀ x, 0 ≤ t x) (ht' : (𝔼 x, t x) ≤ 2) (hδ : 0 ≤ δ)
    (hn' : (1+C^7)*η ≤ ε) (hδ' : δ*(2*(1+C^7)^2) ≤ ε^2) (hχ : size (1-χ) ≤ ε)
    (hf : TrimTests y z s χ C θ ε) :
    TrimmedResult y s χ (Model.trimmed C χ s) A θ ε := by
  have h₀ := h.small hc he hm hy ((div_le_div_of_nonneg_right h₈ (by positivity)).trans hA)
    hs hb hn ht hf.diff
  have hh : ∀ f ∈ Cube G (1+C^7), |pair (y-z) f| ≤ ε → |pair (y-s) f| ≤ 3*ε :=
    fun _ => h.mild he ht₀ ht' hδ (by positivity) hn' hδ'
  refine ⟨fun x => (hm.trimmed_range hc.le s x).1,?_,h₀,hm.gate_bound hθ hθ' h₂ hχ ?_ h₀⟩
  · have hv : (Model.trimmed C χ s)^7 ∈ Cube G (1+C^7) := by
      refine cube.mpr fun x => ?_
      rw [Pi.pow_apply,abs_pow,abs_of_nonneg (hm.trimmed_range hc.le s x).1]
      exact (pow_le_pow_left₀ (hm.trimmed_range hc.le s x).1 (hm.trimmed_range hc.le s x).2 _).trans
        (le_add_of_nonneg_left zero_le_one)
    have hu := hh _ hv hf.moment
    have H := hm.eighth hc.le hy s
    rw [pair_sub,abs_le] at hu
    rw [pair_sub] at H
    linarith only [H,hu.1,he',h₈]
  have hc' : χ ∈ Cube G 1 := cube.mpr fun x => by rcases hm x with a|a <;> simp [a]
  have hg : insideGate C θ χ s ∈ Cube G 1 := by
    simpa only [one_mul,insideGate,Function.comp_def] using
      cube_mult hc' (gate_cube hθ hθ' (trim C ∘ s))
  exact (le_abs_self _).trans (hh _ (cube_bigger hg (le_add_of_nonneg_right (by positivity))) hf.gate)


end
end Linnik2.Model

end

/- TrimZone -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

structure Region (t y : G → ℝ) (H ε η : ℝ) : Prop where
  positive : ∀ x, 1 ≤ t x
  mean : (𝔼 x, t x) ≤ 2
  far : wsize t (1-clipTop H y) ≤ ε
  close : mass (t-y) ≤ η

lemma region_of (ht : ∀ x, 1 ≤ t x) (hm : (𝔼 x, t x) ≤ 2)
    (hz : ∀ x, z x ≤ H) (hp : 0 ≤ H)
    (hy : mass (y-z) ≤ ε/6) (hy' : mass (t-y) ≤ ε/6) (hη : mass (t-y) ≤ η) :
    Region t y H ε η := by
  refine ⟨ht,hm,?_,hη⟩
  have hc : (1 : G → ℝ) ∈ Cube G 1 := cube.mpr (fun _ => abs_one.le)
  have hs := mask_cost (t:=t) (y:=y) hc hc hz hp
  rw [mul_one,sub_self,show size (0:G → ℝ) = 0 by simp [size] ] at hs
  linarith only [hs,hy,hy']

lemma Region.outer (h : Region t y H ε η) : size (1-clipTop H y) ≤ ε :=
  le_trans (expect_le_expect (fun x _ => le_mul_of_one_le_left (sq_nonneg _) (h.positive x))) h.far

lemma Region.inside (h : Region t y H ε η) (hf : f ∈ Cube G B)
    (hi : clipTop H y * f = f) : wsize t f ≤ 2*H*size f + B^2*η := by
  have h₁ : B^2*mass (t-y) ≤ B^2*η := mul_le_mul_of_nonneg_left h.close (sq_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl h₁)
  rw [size,mass,mul_expect,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases hx : y x ≤ 2*H
  · have hu : t x ≤ 2*H+|t x-y x| := by linarith only [hx,le_abs_self (t x-y x)]
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg (f x))).trans ?_
    rw [add_mul,mul_comm |t x-y x|,←sq_abs (f x)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (cube.mp hf x) _)
      (abs_nonneg _))
  have hf' : f x = 0 := by simpa [clipTop,hx] using congrFun hi.symm x
  rw [hf']
  norm_num
  positivity

lemma Region.limit (h : Region t y H ε η) (hf : f ∈ Cube G B) (hi : clipTop H y * f = f)
    (hd : 0 ≤ δ) (hl : δ*(2*H) ≤ ε/2) (hb : δ*(B^2*η) ≤ ε^2) :
    δ*wsize t f ≤ ε*(size f/2+ε) := by
  refine (mul_le_mul_of_nonneg_left (h.inside hf hi) hd).trans ?_
  rw [mul_add,←mul_assoc δ (2*H)]
  exact (add_le_add (mul_le_mul_of_nonneg_right hl (size_nn _)) hb).trans_eq (by ring)


end
end Linnik2.Model

end

/- ProjectionRegion -/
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

theorem region_choice (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, q ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → Region (ridge n X d h) (ridge q X d h) L ε η := by
  have hδ : 0 < ε/6 := by positivity
  obtain ⟨r,hr⟩ := (ridge_change hd hh hδ).exists
  have hp := residue_ge r.factorial
  refine ⟨1+residueMass r.factorial,by linarith only [hp],fun η hη => ?_⟩
  filter_upwards [ridge_change hd hh (lt_min hδ hη),eventually_ge_atTop r] with q hq hq'
  intro n hn
  filter_upwards [hr q hq',hq n hn,(span_grows hd).eventually_ge_atTop 1] with X hX hX' hl
  intro _ hx
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp (hX' hx)
  exact region_of (ridge_pos n X d h) (ridge_mean hx h).le (ridge_cap r)
    (by linarith only [hp]) (hX ((wheel_chain hn).trans hx)) h₀ h₁

def shutter (X q d h : ℕ) (L : ℝ) := clipTop L (ridge q X d h)

lemma shutter_inv [NeZero X] (hx : wheel q.factorial ∣ X) (d h : ℕ) (L : ℝ) :
    Invariant (wheel q.factorial) (shutter X q d h L) := by
  intro x y
  rw [shutter,clipTop,ridge_inv hx,clipTop]

def Resolution.total (A : Resolution s) (k w : ℕ) :=
  (Fintype.card (Option (Table (k+1) A.count)):ℝ) * A.width w

lemma Resolution.total_pos (P₀ : Resolution s) (k w : ℕ) : 0 < P₀.total k w := by
  have hu := P₀.width_pos w
  unfold total
  positivity

lemma Resolution.shelter [NeZero X] (P₀ : Resolution s) [NeZero (span P₀.stage.factorial X)]
    (hw : w ∣ wheel s.factorial) (hw' : w ∣ X) (l : (ZMod w)ˣ)
    (hf : P₀.has (k+1) f) (hL : 0 < L) (q d h : ℕ) :
    shutter X q d h L * traceRay q d h l f ∈ Cube (ZMod X) (2*L*P₀.total k w) := by
  have ht := P₀.total_pos k w
  obtain ⟨y,hy,hy'⟩ := P₀.pack hw hw' l hf
  refine cube.mpr fun x => ?_
  rw [Pi.mul_apply,shutter,clipTop]
  split
  · next hx =>
    rw [one_mul,traceRay,density,hy']
    refine (shift_scaled _ (raw_nn _ _) (raySum_cap _ hy) x).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans hx) ht.le
  rw [zero_mul,abs_zero]
  positivity


end
end Linnik2.Cubes.Full.Half

end

/- ProjectionPair -/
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

lemma trace_pair (F : Dom n N → ℝ) (l : (ZMod w)ˣ) (d h : ℕ) (f : Dom n N → ℝ) :
    pair (traceRay n d h l F) f =
      pair (localWheel n N l*(1+F)) (shift (ray _ d h) f) := by
  rw [pair_adj,pair_symm]
  have ht : density n l F = localWheel n N l*(1+F) := by
    funext x
    simp only [density,localWheel,Pi.mul_apply,wheelRaw_eq]
    ring
  rw [traceRay,ht]

lemma trace_dual (l : (ZMod w)ˣ) (d h : ℕ) (F f : Dom n N → ℝ) :
    pair (localWheel n N l * F) (shift (ray _ d h) f)^2 ≤
      wsize (localWheel n N l) F * (w.totient:ℝ) * wsize (ridge n _ d h) f := by
  have hp : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
    fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  have hv := (wmono (p:=omegaW n.factorial) (fun x : Dom n N =>
    mul_le_mul_of_nonneg_right (color_le l x) (scale_nn _ _)) (shift (ray _ d h) f)).trans
    (mul_le_mul_of_nonneg_left (ridge_sizes d h f).1 (by positivity))
  rw [mul_assoc]
  exact (wcs hp F _).trans (mul_le_mul_of_nonneg_left hv (wsize_nn hp F))

lemma trace_compared (h₀ : Model.mass (traceRay n d h l F - traceRay q d h l F) ≤ η)
    (h₁ : wsize (localWheel n N l) (Z-F) ≤ δ) :
    Compared (traceRay q d h l F) (traceRay n d h l F) (traceRay n d h l Z)
      (ridge n _ d h) η (δ*w.totient) := by
  refine ⟨?_,fun g => ?_⟩
  · rw [Model.mass]
    simpa only [Model.mass,Pi.sub_apply,abs_sub_comm] using h₀
  rw [pair_sub,trace_pair,trace_pair,←pair_sub,←mul_sub,add_sub_add_left_eq_sub,
    ←neg_sub Z F,mul_neg,show pair (-(localWheel n N l * (Z-F))) (shift (ray _ d h) g) =
      -pair (localWheel n N l * (Z-F)) (shift (ray _ d h) g) by
        simp only [Model.pair,Pi.neg_apply,neg_mul,expect_neg_distrib],neg_sq]
  exact (trace_dual l d h _ g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (wsize_nn (fun x => zero_le_one.trans (ridge_pos _ _ _ _ x)) _))


end
end Linnik2.Cubes.Full.Half

end

/- ProjectionTests -/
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

def TrimRead (d h : ℕ) (D c θ ε : ℝ) : Demand :=
  fun n N Z => Shape d h D ε (fun x => x-trim c x) n N Z ∧
    Shape d h D ε (fun x => (trim c x)^7) n N Z ∧
    Shape d h D ε (fun x => Fusion.gate θ (trim c x)) n N Z

theorem trim_read (w m : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D) (c θ : ℝ)
    (he : 0 < ε) : Accessible w m (TrimRead d h D c θ ε) := by
  have h₁ : Continuous (fun x => x-trim c x) := by unfold trim;fun_prop
  have h₂ : Continuous (fun x => (trim c x)^7) := by unfold trim;fun_prop
  have h₃ : Continuous (fun x => Fusion.gate θ (trim c x)) := by unfold Fusion.gate trim;fun_prop
  exact (continuous_shape w m hd hh hD h₁.continuousOn he).both
    ((continuous_shape w m hd hh hD h₂.continuousOn he).both
      (continuous_shape w m hd hh hD h₃.continuousOn he))

lemma tests_of_read
    (ht : TrimRead d h D c θ ε n N (errorSignal n N l Z))
    (h₁ : density q l F ∈ Cube (Dom n N) D) (h₂ : q ≤ n) (L : ℝ) :
    TrimTests (primeRay d h l _) (traceRay n d h l Z) (traceRay q d h l F) (shutter _ q d h L)
      c θ ε := by
  have hv := clipTop_cap L (ridge q (wheel n.factorial*N) d h)
  have hw := inv_widen (wheel_chain h₂) (shutter_inv
    ((wheel_chain h₂).trans (dvd_mul_right _ N)) d h L)
  have h₀ := clipTop_binary L (ridge q (wheel n.factorial*N) d h)
  constructor
  · rw [←error_adj,discrepancy_eq]
    exact ht.1 _ hv hw _ h₁
  · rw [←error_adj,shutter,h₀.power7]
    exact ht.2.1 _ hv hw _ h₁
  rw [←error_adj]
  exact ht.2.2 _ hv hw _ h₁


end
end Linnik2.Cubes.Full.Half

end

/- ProjectionMoments -/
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

lemma primeRay_pos [NeZero X] (d h : ℕ) (l : (ZMod w)ˣ) (x : ZMod X) :
    0 ≤ primeRay d h l X x :=
  shift_positive _ (fun y => mul_nonneg (P_range y).1 (color_nn l y)) x

theorem primeRay_moment (w : ℕ) (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ l : (ZMod w)ˣ,
      (𝔼 x, primeRay d h l (wheel n.factorial*N) x ^ r) ≤ A := by
  obtain ⟨D,hD,hm⟩ := prime_marginal hd hh hr
  refine ⟨D*(w.totient:ℝ)^r+1,by positivity,fun n => ?_⟩
  filter_upwards [hm n] with N hN
  intro _ l
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hN (pow_nonneg (Nat.cast_nonneg w.totient) r)).trans
    (le_add_of_nonneg_right zero_le_one))
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (primeRay_pos ..)
    ((le_abs_self _).trans (shift_scaled _ (fun y => (P_range y).1) (color_cube l) x)) r

structure MomentPair (f : Dom n N → ℝ) (A : ℝ) : Prop where
  second : Model.size f ≤ A
  eighth : (𝔼 x, f x ^ 8) ≤ A

theorem primeRay_bounds (w : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ l : (ZMod w)ˣ,
      MomentPair (n:=n) (N:=N) (primeRay d h l _) A := by
  obtain ⟨A,hA,h₂⟩ := primeRay_moment w hd hh (show 2 ≤ 8 by decide)
  obtain ⟨B,hB,h₈⟩ := primeRay_moment w hd hh (le_refl 8)
  refine ⟨A+B,by positivity,fun n => ?_⟩
  filter_upwards [h₂ n,h₈ n] with N hN hN'
  intro _ l
  exact ⟨(hN l).trans (le_add_of_nonneg_right hB.le),(hN' l).trans (le_add_of_nonneg_left hA.le)⟩


end
end Linnik2.Cubes.Full.Half

end

/- ProjectionChoices -/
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

structure Pace (w : ℕ) (L c ε δ : ℝ) : Prop where
  pos : 0 < δ
  scale : δ*w.totient*(2*L) ≤ ε/2
  cost : δ*w.totient*(2*(1+c^7)^2) ≤ ε^2
  unit : δ*w.totient*2 ≤ ε^2

structure Precision (w : ℕ) (B c ε δ η : ℝ) : Prop where
  pos : 0 < η
  base : (B+c)*η ≤ ε
  weight : δ*w.totient*((B+c)^2*η) ≤ ε^2
  cost : (1+c^7)*η ≤ ε
  unit : η ≤ ε

lemma near_zero_price {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0) (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ ε :=
  ((hf.continuousAt.continuousWithinAt).tendsto.eventually
    (ge_mem_nhds (by rwa [h₀])))

theorem pace_choice (w : ℕ) (L c : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, Pace w L c ε δ := by
  suffices ∀ᶠ δ in 𝓝[>] (0:ℝ), Pace w L c ε δ from this.exists
  filter_upwards [self_mem_nhdsWithin,
    near_zero_price (f:=fun δ => δ*w.totient*(2*L)) (by fun_prop) (by simp) (half_pos he),
    near_zero_price (f:=fun δ => δ*w.totient*(2*(1+c^7)^2)) (by fun_prop) (by simp) (pow_pos he 2),
    near_zero_price (f:=fun δ => δ*w.totient*2) (by fun_prop) (by simp) (pow_pos he 2)]
      with δ hd ha hb hu
  exact ⟨hd,ha,hb,hu⟩

theorem precision_choice (w : ℕ) (B c δ : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, Precision w B c ε δ η := by
  suffices ∀ᶠ η in 𝓝[>] (0:ℝ), Precision w B c ε δ η from this.exists
  filter_upwards [self_mem_nhdsWithin,
    near_zero_price (f:=fun η => (B+c)*η) (by fun_prop) (by simp) he,
    near_zero_price (f:=fun η => δ*w.totient*((B+c)^2*η)) (by fun_prop) (by simp) (pow_pos he 2),
    near_zero_price (f:=fun η => (1+c^7)*η) (by fun_prop) (by simp) he,
    near_zero_price (f:=fun η => η) (by fun_prop) rfl he]
      with η hη ha hb hc hu
  exact ⟨hη,ha,hb,hc,hu⟩


end
end Linnik2.Cubes.Full.Half

end

/- ProjectionClip -/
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

theorem mask_clipped {G : Type*} [Fintype G] {y s u z t v : G → ℝ} {B : ℝ}
    (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hy : ∀ x, 0 ≤ y x) (h₂ : Model.size y ≤ A) (h₈ : (𝔼 x, y x^8) ≤ A)
    (hA : A/c^6 ≤ ε) (hb : 0 ≤ B)
    (h₀ : Region t v L ε η) (h₁ : Pace w L c ε δ) (h₃ : Precision w B c ε δ η)
    (hs : clipTop L v*s ∈ Cube G B) (hu : Compared s u z t η (δ*w.totient))
    (hf : TrimTests y z s (clipTop L v) c θ ε) :
    TrimmedResult y s (clipTop L v) (trimmed c (clipTop L v) s) A θ ε := by
  have hm := clipTop_binary L v
  have hδ := h₁.pos
  have hi : clipTop L v * discrepancy c (clipTop L v) s = discrepancy c (clipTop L v) s := by
    funext x
    rw [discrepancy_eq,Pi.mul_apply,Pi.mul_apply]
    rcases hm x with hx|hx <;> simp [hx]
  have ht := h₀.limit (hm.discrepancy_cap hc.le hs) hi
    (show 0 ≤ δ*w.totient by positivity) h₁.scale h₃.weight
  exact hu.trimmed hc he he' hθ hθ' hm hy h₂ h₈ hA hs hb h₃.base ht
    (fun x => zero_le_one.trans (h₀.positive x)) h₀.mean (by positivity) h₃.cost h₁.cost h₀.outer hf

def positiveRay (q d h : ℕ) (l : (ZMod w)ˣ) (F : ZMod X → ℝ) (L c : ℝ) :=
  trimmed c (shutter X q d h L) (traceRay q d h l F)

theorem projection_bound {B : ℝ} (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hA : A/c^6 ≤ ε) (hb : 0 ≤ B)
    (hp : MomentPair (n:=n) (N:=N) (primeRay d h l _) A)
    (hn : q ≤ n) (h₀ : Region (ridge n (wheel n.factorial*N) d h) (ridge q _ d h) L ε η)
    (h₁ : Pace w L c ε δ) (h₃ : Precision w B c ε δ η)
    (hs : shutter _ q d h L * traceRay q d h l F ∈ Cube (Dom n N) B)
    (hu : density q l F ∈ Cube (Dom n N) D)
    (ht : Model.mass (traceRay n d h l F-traceRay q d h l F) ≤ η)
    (hz : wsize (localWheel n N l) (Z-F) ≤ δ)
    (hf : TrimRead d h D c θ ε n N (errorSignal n N l Z)) :
    TrimmedResult (primeRay d h l _) (traceRay q d h l F) (shutter _ q d h L)
      (positiveRay q d h l F L c) A θ ε := by
  have hm := trace_compared ht hz
  exact mask_clipped hc he he' hθ hθ' (primeRay_pos d h l) hp.second hp.eighth hA hb h₀ h₁ h₃ hs
    hm (tests_of_read hf hu hn L)


end
end Linnik2.Cubes.Full.Half

end

/- TrimDistance -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

lemma pair_split_mask (z u s χ v g : G → ℝ) :
    pair (z-v) g = pair z (g*(1-χ)) - pair (u-z) (χ*g) - pair (s-u) (χ*g)
      + pair (χ*s-v) g := by
  simp only [pair,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,←expect_sub_distrib,←expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

lemma Compared.interior (h : Compared s u z t η δ) (ht : ∀ x, 0 ≤ t x)
    (ht' : (𝔼 x, t x) ≤ 2) (hδ : 0 ≤ δ) (hc : δ*2 ≤ ε^2) (he : 0 ≤ ε)
    (hf : f ∈ Cube G 1) : |pair (u-z) f| ≤ ε := by
  have h₀ := wsize_bounded ht hf
  rw [one_pow,mul_one] at h₀
  apply (sq_le_sq₀ (abs_nonneg _) he).mp
  rw [sq_abs]
  exact (h.step _).trans ((mul_le_mul_of_nonneg_left (h₀.trans ht') hδ).trans hc)

lemma Compared.distance (h : Compared s u z t η δ) (ht : ∀ x, 0 ≤ t x)
    (ht' : (𝔼 x, t x) ≤ 2) (hδ : 0 ≤ δ) (hc : δ*2 ≤ ε^2) (he : 0 ≤ ε)
    (hη : η ≤ ε) (hχ : χ ∈ Cube G 1) (h₀ : wsize t (1-χ) ≤ ε)
    (hz : ∀ g, pair z g ^ 2 ≤ K*wsize t g) (hK : 0 ≤ K) (hv : size (χ*s-v) ≤ 14*ε) :
    mass (z-v) ≤ Real.sqrt (K*ε)+2*ε+Real.sqrt (14*ε) := by
  rw [←one_mul (mass _)]
  refine l1 zero_le_one fun g hg => ?_
  rw [pair_symm,pair_split_mask z u s χ v g]
  have h₁ : |pair z (g*(1-χ))| ≤ Real.sqrt (K*ε) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (hz _).trans (mul_le_mul_of_nonneg_left ((wsize_damp ht hg _).trans h₀) hK)
  have hm : χ*g ∈ Cube G 1 := by simpa only [one_mul] using cube_mult hχ hg
  have h₂ := h.interior ht ht' hδ hc he hm
  have h₃ := physical (g:=s-u) hm
  rw [pair_symm,one_mul] at h₃
  have h₄ := physical (g:=χ*s-v) hg
  rw [pair_symm,one_mul] at h₄
  refine (abs_add_le ..).trans (add_le_add ?_ (h₄.trans (mass_bound hv)))
  exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂))
    (h₃.trans (h.near.trans hη))).trans_eq (by ring))


end
end Linnik2.Model

end

/- ProjectionMass -/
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

def rayPrice (w : ℕ) := (2*(w.totient:ℝ)+10)*w.totient

def rayCost (w : ℕ) (ε : ℝ) := Real.sqrt (rayPrice w * ε)+2*ε+Real.sqrt (14*ε)

lemma rayPrice_nn (w : ℕ) : 0 ≤ rayPrice w := by unfold rayPrice;positivity

lemma trace_price (hZ : wsize (localWheel n N l) Z ≤ 5) (d h : ℕ) (g : Dom n N → ℝ) :
    pair (traceRay n d h l Z) g ^ 2 ≤ rayPrice w * wsize (ridge n _ d h) g := by
  have hw' : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
    fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  have h₀ : wsize (localWheel n N l) (1+Z) ≤ 2*(w.totient:ℝ)+10 := by
    refine le_trans ?_ (show 2*(𝔼 x : Dom n N, localWheel n N l x) +
      2*wsize (localWheel n N l) Z ≤ 2*(w.totient:ℝ)+10 by
        linarith only [local_mass (N:=N) (n:=n) l,hZ])
    simp only [wsize,Pi.add_apply,Pi.one_apply,mul_expect,←expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    linarith only [mul_nonneg (hw' x) (sq_nonneg (1-Z x))]
  rw [trace_pair]
  exact (trace_dual ..).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (by positivity))
      (wsize_nn (fun x => zero_le_one.trans (ridge_pos _ _ _ _ x)) _))

lemma projection_distance {B : ℝ} (he : 0 < ε)
    (h₀ : Region (ridge n (wheel n.factorial*N) d h) (ridge q _ d h) L ε η)
    (h₁ : Pace w L c ε δ) (h₃ : Precision w B c ε δ η)
    (ht : Model.mass (traceRay n d h l F-traceRay q d h l F) ≤ η)
    (hz : wsize (localWheel n N l) (Z-F) ≤ δ) (hZ : wsize (localWheel n N l) Z ≤ 5)
    (hf : TrimmedResult (primeRay d h l _) (traceRay q d h l F) (shutter _ q d h L)
      (positiveRay q d h l F L c) A θ ε) :
    Model.mass (traceRay n d h l Z - positiveRay q d h l F L c) ≤ rayCost w ε := by
  have hδ := h₁.pos
  exact (trace_compared ht hz).distance (fun x => zero_le_one.trans (h₀.positive x))
    h₀.mean (by positivity) h₁.unit he.le h₃.unit (clipTop_cap ..) h₀.far
    (trace_price hZ d h) (rayPrice_nn w) hf.small


end
end Linnik2.Cubes.Full.Half

end

/- OfferedBase -/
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

def Offers (s m : ℕ) (l : (ZMod w)ˣ) (p : Ξ → Demand) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ V : Resolution s, ∃ i : Ξ, ∃ e : Demand, Accessible w m e ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∀ F Z : Dom n N → ℝ, V.has m F → wsize (localWheel n N l) Z ≤ 5 →
    wsize (localWheel n N l) (Z-F) ≤ δ → e n N (errorSignal n N l Z) → p i n N Z

theorem Offers.joint {p : J → Ξ → Demand} (hs : ∀ j, Offers s m l (p j)) :
    Offers s m l (fun i : J → Ξ => fun n N Z => ∀ j, p j (i j) n N Z) := by
  classical
  unfold Offers at *
  choose δ hδ h using hs
  have h₀ (j : J) : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ δ j :=
    (ge_mem_nhds (hδ j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (eventually_all.mpr h₀)).exists
  refine ⟨b,hb,fun V => ?_⟩
  choose i e he h' using fun j => h j V
  refine ⟨i,_,Accessible.all he,?_⟩
  filter_upwards [eventually_all.mpr h'] with n hn
  filter_upwards [eventually_all.mpr hn] with N hN
  intro _ ht F Z hF hZ hz he' j
  exact hN j ht F Z hF hZ (hz.trans (hb' j)) (he' j)

theorem Offers.finish [NeZero w] (hw : w ∣ wheel s.factorial) (hm : 16384 < m)
    (hp : Offers s m l p) (he : 0 < ε)
    (hg : ∀ i : Ξ, ∃ e : Demand, Accessible w m e ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
      ∀ Z : Dom n N → ℝ, Trial n N l ε Z → p i n N Z →
        e n N (errorSignal n N l Z) → Goal n N) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N → Goal n N := by
  obtain ⟨δ,hd,h⟩ := hp
  apply Settled.finish (l:=l) hw hm (lt_min he (by norm_num : (0:ℝ)<0.7)) hd
  intro V
  obtain ⟨i,p',hp',hi⟩ := h V
  obtain ⟨e,he',hg'⟩ := hg i
  refine ⟨_,hp'.both he',?_⟩
  filter_upwards [hi,hg'] with n hn hn'
  filter_upwards [hn,hn'] with N hN hN'
  intro _ ht F Z hF _ hZ hz hδ
  have hu : wsize (localWheel n N l) Z ≤ 5 := by
    linarith only [hZ.upper,min_le_right ε (0.7:ℝ)]
  exact hN' ht Z ⟨hZ.sign,hZ.upper.trans (add_le_add le_rfl (min_le_left ..))⟩
    (hN ht F Z hF hu hδ hz.1) hz.2


end
end Linnik2.Cubes.Full.Half

end

/- OfferedPositive -/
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

structure Aligned (n N d h : ℕ) [NeZero N] (l : (ZMod w)ˣ) (A D θ ε : ℝ)
    (Z v : Dom n N → ℝ) : Prop where
  pos : ∀ x, 0 ≤ v x
  eighth : (𝔼 x, v x ^ 8) ≤ 6+256*A
  gate : pair (primeRay d h l _ - v) (Fusion.gate θ ∘ v) ≤
    3*ε + Real.sqrt (14*ε) + Real.sqrt (A*ε)
  fit : ∃ f ∈ Cube (Dom n N) D, ∃ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ ∧
    Model.size (χ * shift (-(ray _ d h)) f - v) ≤ 14*ε
  dist : Model.mass (traceRay n d h l Z - v) ≤ rayCost w ε

def Proposed (d h : ℕ) (l : (ZMod w)ˣ) (A θ ε D : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N], ∃ v : Dom n N → ℝ, Aligned n N d h l A D θ ε Z v

lemma choose_cut (hA : 0 < A) (he : 0 < ε) : ∃ c : ℝ, 0 < c ∧ A/c^6 ≤ ε := by
  let c := A/ε+1
  have hp : 0 < c := by unfold c;positivity
  refine ⟨c,hp,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm ε,←div_le_iff₀ he]
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide : 6 ≠ 0))

theorem offer_positive (l : (ZMod w)ˣ) (k : ℕ) (hw : w ∣ wheel s.factorial)
    (hd : 0 < d) (hh : 0 < h) (hs : d ≤ s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Offers s (k+1) l (Proposed d h l A θ ε) := by
  obtain ⟨A,hA,hp⟩ := primeRay_bounds w hd hh
  refine ⟨A,hA,fun ε he he' => ?_⟩
  obtain ⟨L,hL,hl⟩ := region_choice hd hh he
  obtain ⟨c,hc,hc'⟩ := choose_cut hA he
  obtain ⟨δ,hδ⟩ := pace_choice w L c he
  refine ⟨δ,hδ.pos,fun V => ?_⟩
  have ht := V.total_pos k w
  obtain ⟨η,hη⟩ := precision_choice w (2*L*V.total k w) c δ he
  obtain ⟨q,⟨hr,hq⟩,hsq⟩ := (((hl η hη.pos).and
    (V.trace_fit k hw hd hh hs hη.pos)).and (eventually_ge_atTop s)).exists
  refine ⟨V.ceiling k w q,_,trim_read w (k+1) hd hh (V.ceiling_pos k w q) c θ he,?_⟩
  filter_upwards [eventually_ge_atTop q] with n hn
  have hX := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hp n,hq n hn,hX.eventually (hr n hn),
    hX.eventually ((span_grows (Nat.factorial_pos V.stage)).eventually_ge_atTop 1)]
      with N hN hN' hN'' hspan
  intro _ _ F Z hF hZ hz hf _
  let : NeZero (span V.stage.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hw' := hw.trans ((wheel_chain (hsq.trans hn)).trans hx)
  have hsh := V.shelter hw hw' l hF hL q d h
  obtain ⟨hu,hv⟩ := hN' l F hF
  have H := projection_bound hc he he' hθ hθ' hc' (by positivity) (hN l)
    hn (hN'' hx) hδ hη hsh hu hv hz hf
  refine ⟨_,H.pos,H.eighth,H.gate,⟨_,hu,_,clipTop_cap ..,?_,H.small⟩,
    projection_distance he (hN'' hx) hδ hη hv hz hZ H⟩
  exact inv_widen (wheel_chain hn) (shutter_inv ((wheel_chain hn).trans hx) d h L)


end
end Linnik2.Cubes.Full.Half

end

/- OfferedFinite -/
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

variable {Goal' : Ξ → ℕ → ℕ → Prop}

theorem finite_grow [NeZero w] (hw : w ∣ wheel s.factorial)
    (hm : 16384 < m) (hη : 0 < η) (hδ : 0 < δ) (h : ∀ A : Resolution s, ∃ i : Ξ, ∃ e : Demand, Accessible w m e ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∀ F Z : Dom n N → ℝ, A.has m F → Trial n N l η F → Trial n N l η Z →
    e n N (errorSignal n N l Z) → wsize (localWheel n N l) (Z-F) ≤ δ → Goal' i n N) (j : ℕ) :
    ∃ S : Finset Ξ, ∃ A : Resolution s,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    (∃ i ∈ S, Goal' i n N) ∨ ∃ F : Dom n N → ℝ, A.has m F ∧ Trial n N l η F ∧
      (j:ℝ)*(δ/2) ≤ wsize (localWheel n N l) F := by
  classical
  induction j with
  | zero =>
    obtain ⟨A,H⟩ := (block_reads w s m 1 zero_lt_one zero_lt_one).trial l hw hm hη
    refine ⟨∅,A,?_⟩
    filter_upwards [H] with n hn
    filter_upwards [hn] with N hN
    intro _ ht
    obtain ⟨F,hA,hF,-⟩ := hN ht
    have hw' : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
      fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
    exact .inr ⟨F,hA,hF,by rw [Nat.cast_zero,zero_mul];exact wsize_nn hw' _⟩
  | succ j ih =>
    obtain ⟨S,A,ha⟩ := ih
    obtain ⟨i,p,hp,hG⟩ := h A
    have hr := recall_table w A.stage m A.count A.pos (show 0 < δ/4 by positivity)
    obtain ⟨B,hB⟩ := (hp.both hr).trial l hw hm hη
    refine ⟨insert i S,B,?_⟩
    filter_upwards [ha,hG,hB] with n hn hn' hn''
    filter_upwards [hn,hn',hn''] with N hN hN' hN''
    intro _ ht
    rcases hN ht with G|⟨F,hA,hF,hF'⟩
    · obtain ⟨t,ht,hG'⟩ := G
      exact .inl ⟨t,mem_insert_of_mem ht,hG'⟩
    obtain ⟨Z,hZ,hZ',hp',hr'⟩ := hN'' ht
    by_cases he : wsize (localWheel n N l) (Z-F) ≤ δ
    · exact .inl ⟨i,mem_insert_self ..,hN' ht F Z hA hF hZ' hp' he⟩
    refine .inr ⟨Z,hZ,hZ',?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add hF' le_rfl).trans (A.step hA hF hr' he)

theorem Offers.finite [NeZero w] (hw : w ∣ wheel s.factorial) (hm : 16384 < m)
    (hp : Offers s m l p) (he : 0 < ε)
    (hg : ∀ i : Ξ, ∃ e : Demand, Accessible w m e ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
      ∀ Z : Dom n N → ℝ, Trial n N l ε Z → p i n N Z →
        e n N (errorSignal n N l Z) → Goal' i n N) :
    ∃ S : Finset Ξ,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
      ∃ i ∈ S, Goal' i n N := by
  obtain ⟨δ,hd,h⟩ := hp
  let η := min ε 0.7
  have hη : 0 < η := lt_min he (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt ((4.287+η)/(δ/2))
  suffices ∃ S : Finset Ξ, ∃ A : Resolution s,
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
      (∃ i ∈ S, Goal' i n N) ∨ ∃ F : Dom n N → ℝ, A.has m F ∧ Trial n N l η F ∧
        (j:ℝ)*(δ/2) ≤ wsize (localWheel n N l) F by
    obtain ⟨S,A,hA⟩ := this
    refine ⟨S,?_⟩
    filter_upwards [hA] with n hn
    filter_upwards [hn] with N hN
    intro _ ht
    rcases hN ht with hG|⟨F,-,hF,hF'⟩
    · exact hG
    exact False.elim (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hj)
      (hF'.trans hF.upper))
  refine finite_grow hw hm hη hd (fun V => ?_) j
  obtain ⟨i,p',hp',hi⟩ := h V
  obtain ⟨e,he',hg'⟩ := hg i
  refine ⟨i,_,hp'.both he',?_⟩
  filter_upwards [hi,hg'] with n hn hn'
  filter_upwards [hn,hn'] with N hN hN'
  intro _ ht F Z hF _ hZ hz hδ
  have hu : wsize (localWheel n N l) Z ≤ 5 := by
    linarith only [hZ.upper,show η ≤ 0.7 from min_le_right ..]
  exact hN' ht Z ⟨hZ.sign,hZ.upper.trans (add_le_add le_rfl (min_le_left ..))⟩
    (hN ht F Z hF hu hδ hz.1) hz.2


end
end Linnik2.Cubes.Full.Half

end

/- OfferedJoint -/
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

lemma Aligned.raise (ha : Aligned n N d h l A D θ ε Z F) (hr : D ≤ R) :
    Aligned n N d h l A R θ ε Z F := by
  obtain ⟨f,hf,ht⟩ := ha.fit
  exact ⟨ha.pos,ha.eighth,ha.gate,⟨f,cube_bigger hf hr,ht⟩,ha.dist⟩

def MatchGoal (l : (ZMod w)ˣ) (d h : J → ℕ) (A : J → ℝ) (θ ε η : ℝ) (e : Demand)
    (D : J → ℝ) (n N : ℕ) : Prop :=
  ∀ [NeZero N], ∃ Z : Dom n N → ℝ, Trial n N l η Z ∧ e n N (errorSignal n N l Z) ∧
    ∀ j, ∃ v : Dom n N → ℝ, Aligned n N (d j) (h j) l (A j) (D j) θ ε Z v

theorem match_positive [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel s.factorial)
    (hk : 16384 < k+1) (d h : J → ℕ) (hd : ∀ j, 0 < d j) (hh : ∀ j, 0 < h j)
    (hs : ∀ j, d j ≤ s) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∃ A : J → ℝ, (∀ j, 0 < A j) ∧ ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η →
      ∀ e : Demand, Accessible w (k+1) e →
      ∃ S : Finset (J → ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        n.factorial ∣ N → ∃ D ∈ S, MatchGoal l d h A θ ε η e D n N := by
  choose A hA hp using fun j => offer_positive l k hw (hd j) (hh j) (hs j) hθ hθ'
  refine ⟨A,hA,fun ε η he hu hη e he' => ?_⟩
  have h₀ := Offers.joint (fun j => hp j ε he hu)
  apply h₀.finite hw hk hη
  intro D
  refine ⟨e,he',Eventually.of_forall fun n => Eventually.of_forall fun N => ?_⟩
  intro _ _ Z hZ hp' hz _
  exact ⟨Z,hZ,hz,fun j => hp' j⟩

lemma common_radius (S : Finset (J → ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ D ∈ S, ∀ j, D j ≤ R := by
  let R := ∑ D ∈ S, ∑ j, |D j|
  have h : 0 ≤ R := sum_nonneg fun D _ => sum_nonneg fun j _ => abs_nonneg _
  refine ⟨R+1,by positivity,fun D hD j => ?_⟩
  have h₁ : |D j| ≤ ∑ i, |D i| := single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have h₂ : (∑ i, |D i|) ≤ R :=
    single_le_sum (f:=fun f : J → ℝ => ∑ j, |f j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hD
  exact ((le_abs_self _).trans (h₁.trans h₂)).trans (le_add_of_nonneg_right zero_le_one)


end
end Linnik2.Cubes.Full.Half

end

/- OfferedUniform -/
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

/-- Uniform simultaneous positive approximations of shifted prime measures.
The centered signed model Z is shared, and the inputs witnessing the linear
approximation to each nonnegative v are bounded independently of n and N.
The arbitrary demand e is imposed on the prime residual. -/
theorem positive_projection [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel s.factorial)
    (hk : 16384 < k+1) (d h : J → ℕ) (hd : ∀ j, 0 < d j) (hh : ∀ j, 0 < h j)
    (hs : ∀ j, d j ≤ s) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∃ A : J → ℝ, (∀ j, 0 < A j) ∧ ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η →
      ∀ e : Demand, Accessible w (k+1) e →
      ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        n.factorial ∣ N →
        ∃ Z : Dom n N → ℝ, wsize (localWheel n N l) Z ≤ 4.287+η ∧
          e n N (errorSignal n N l Z) ∧
          ∃ v : J → Dom n N → ℝ, ∀ j,
            Aligned n N (d j) (h j) l (A j) R θ ε Z (v j) := by
  obtain ⟨A,hA,h⟩ := match_positive l hw hk d h hd hh hs hθ hθ'
  refine ⟨A,hA,fun ε η he hu hη e he' => ?_⟩
  obtain ⟨S,hS⟩ := h ε η he hu hη e he'
  obtain ⟨R,hR,hr⟩ := common_radius S
  refine ⟨R,hR,?_⟩
  filter_upwards [hS] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  obtain ⟨D,hD,hg⟩ := hN ht
  obtain ⟨Z,hZ,hz,hv⟩ := hg
  choose v hv' using hv
  exact ⟨Z,hZ.upper,hz,v,fun j => (hv' j).raise (hr D hD j)⟩


end
end Linnik2.Cubes.Full.Half

end

/- LimitXSite -/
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

structure Site where
  n : ℕ
  N : ℕ
  nz : NeZero N
  dvd : n.factorial ∣ N

instance (x : Site) : NeZero x.N := x.nz

abbrev Site.Space (x : Site) := Dom x.n x.N
abbrev Site.Func (x : Site) := x.Space → ℝ

def advances : Filter Site where
  sets := {S | ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ h : NeZero N, ∀ ht : n.factorial ∣ N, (⟨n,N,h,ht⟩ : Site) ∈ S}
  univ_sets := Eventually.of_forall fun _ => Eventually.of_forall fun _ => fun _ _ => Set.mem_univ _
  sets_of_superset := by
    intro S T hST hT
    exact hST.mono fun n hn => hn.mono fun N hN h ht => hT (hN h ht)
  inter_sets := by
    intro S T hS hT
    exact (hS.and hT).mono fun n hn => (hn.1.and hn.2).mono fun N hN h ht =>
      ⟨hN.1 h ht,hN.2 h ht⟩

lemma by_ultra {P : Site → Prop}
    (h : ∀ U : Ultrafilter Site, (U : Filter Site) ≤ advances → ∀ᶠ x in U, P x) :
    ∀ᶠ x in advances, P x := by
  by_contra hn
  have hh := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨U,hu⟩ := @Ultrafilter.exists_le Site _ hh
  have hp := h U (hu.trans inf_le_left)
  have hp' : ∀ᶠ x in U, ¬P x := le_principal_iff.mp (hu.trans inf_le_right)
  exact Ultrafilter.eventually_not.mp hp' hp

structure Sample where
  site : Site
  signal : site.Func

abbrev Sample.level (x : Sample) := x.site.n
abbrev Sample.period (x : Sample) := x.site.N
abbrev Sample.Space (x : Sample) := x.site.Space
abbrev Sample.Func (x : Sample) := x.site.Func

def Sample.err (x : Sample) (l : (ZMod w)ˣ) := errorSignal x.level x.period l x.signal


end
end Linnik2.Cubes.Full.Half

end

/- LimitXFilter -/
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

structure Run (s m : ℕ) (l : (ZMod w)ˣ) (η : ℝ) where
  U : Ultrafilter Site
  high : (U : Filter Site) ≤ advances
  wheel_div : w ∣ wheel s.factorial
  depth : 16384 < m
  slack : 0 < η
  upper : η ≤ 0.7

variable (o : Run s m l η)

def Run.good (P₀ : Sample → Prop) (e : Demand) :=
  ∀ B : Resolution s, ∀ᶠ x in o.U, ∀ Z : x.Func, B.has m Z → Trial x.n x.N l η Z →
    e x.n x.N (errorSignal x.n x.N l Z) → P₀ ⟨x,Z⟩

def Run.models : Filter Sample where
  sets := {S | ∃ e : Demand, Accessible w m e ∧ o.good (· ∈ S) e}
  univ_sets := ⟨_,block_reads w s m 1 zero_lt_one zero_lt_one,fun _ =>
    Eventually.of_forall fun _ _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨e,he,h⟩ hT
    exact ⟨e,he,fun B => (h B).mono fun x hx Z hZ ht hz => hT (hx Z hZ ht hz)⟩
  inter_sets := by
    rintro S T ⟨e,he,h⟩ ⟨f,hf,g⟩
    refine ⟨_,he.both hf,fun B => ?_⟩
    exact ((h B).and (g B)).mono fun x hx Z hZ ht hz =>
      ⟨hx.1 Z hZ ht hz.1,hx.2 Z hZ ht hz.2⟩

lemma Run.lift {P : Site → Prop} (h : ∀ᶠ x in advances, P x) : ∀ᶠ x in o.models, P x.site :=
  ⟨_,block_reads w s m 1 zero_lt_one zero_lt_one,fun _ =>
    (h.filter_mono o.high).mono fun _ hx _ _ _ _ => hx⟩

lemma Run.access {e : Demand} (he : Accessible w m e) :
    ∀ᶠ x in o.models, e x.level x.period (x.err l) :=
  ⟨e,he,fun _ => Eventually.of_forall fun _ _ _ _ he' => he'⟩

lemma Run.budget : ∀ᶠ x in o.models, Trial x.level x.period l η x.signal :=
  ⟨_,block_reads w s m 1 zero_lt_one zero_lt_one,fun _ =>
    Eventually.of_forall fun _ _ _ ht _ => ht⟩

lemma Run.down [NeZero w] {P : Site → Prop} (h : ∀ᶠ x in o.models, P x.site) :
    ∀ᶠ x in o.U, P x := by
  obtain ⟨e,he,hg⟩ := h
  obtain ⟨B,hB⟩ := he.trial l o.wheel_div o.depth o.slack
  have h₀ : ∀ᶠ x in advances, ∃ Z : x.Func, B.has m Z ∧ Trial x.n x.N l η Z ∧
      e x.n x.N (errorSignal x.n x.N l Z) := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hB] with n hn
    filter_upwards [hn] with N hN
    intro _ ht
    exact hN ht
  filter_upwards [hg B,h₀.filter_mono o.high] with x hx h
  obtain ⟨Z,hZ,h₁,h₂⟩ := h
  exact hx Z hZ h₁ h₂

instance [NeZero w] : NeBot o.models := by
  refine ⟨fun h => ?_⟩
  have hh : ∀ᶠ _ in o.models, False := by rw [h];simp
  exact (o.down (P:=fun _ => False) hh).exists.choose_spec


end
end Linnik2.Cubes.Full.Half

end

/- LimitXOffer -/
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

lemma Run.failure {e : Demand} (he : Accessible w m e) (hp : ¬ ∀ᶠ z in o.models, P₀ z) :
    ∃ B : Resolution s, ∀ᶠ x in (o.U : Filter Site), ∃ Z : x.Func, B.has m Z ∧ Trial x.n x.N l η Z ∧
      e x.n x.N (errorSignal x.n x.N l Z) ∧ ¬ P₀ ⟨x,Z⟩ := by
  by_contra! h
  exact hp ⟨e,he,h⟩

theorem Run.select (h : Offers s m l p) :
    ∃ i : Ξ, ∀ᶠ z in o.models, p i z.level z.period z.signal := by
  obtain ⟨δ,hδ,ho⟩ := h
  by_contra hp'
  have hp := not_exists.mp hp'
  have grow (j : ℕ) : ∃ B : Resolution s, ∀ᶠ x in (o.U : Filter Site),
      ∃ Z : x.Func, B.has m Z ∧ Trial x.n x.N l η Z ∧
        (j:ℝ)*(δ/2) ≤ wsize (localWheel x.n x.N l) Z := by
    induction j with
    | zero =>
      have hw : NeZero w := ⟨fun hz => by
        have h₀ := o.wheel_div
        rw [hz,zero_dvd_iff] at h₀
        exact (wheel_pos (Nat.factorial_pos s)).ne' h₀⟩
      obtain ⟨B,hB⟩ := (block_reads w s m 1 zero_lt_one zero_lt_one).trial l o.wheel_div
        o.depth o.slack
      refine ⟨B,Eventually.filter_mono o.high ?_⟩
      change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
      filter_upwards [hB] with n hn
      filter_upwards [hn] with N hN
      intro _ ht
      obtain ⟨F,hA,hF,-⟩ := hN ht
      have hw' : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
        fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
      exact ⟨F,hA,hF,by rw [Nat.cast_zero,zero_mul];exact wsize_nn hw' _⟩
    | succ j ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨i,e,he,hi⟩ := ho A
      have hr := recall_table w A.stage m A.count A.pos (show 0 < δ/4 by positivity)
      obtain ⟨B,hB⟩ := o.failure (he.both hr) (hp i)
      have ht : ∀ᶠ x in advances, ∀ F Z : x.Func, A.has m F →
          wsize (localWheel x.n x.N l) Z ≤ 5 →
          wsize (localWheel x.n x.N l) (Z-F) ≤ δ →
          e x.n x.N (errorSignal x.n x.N l Z) → p i x.n x.N Z := by
        change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
        filter_upwards [hi] with n hn
        filter_upwards [hn] with N hN
        intro _ hh
        exact hN hh
      refine ⟨B,?_⟩
      filter_upwards [hA,hB,ht.filter_mono o.high] with x hX hY H
      obtain ⟨F,hF,hF',hj⟩ := hX
      obtain ⟨Z,hZ,hZ',⟨hz,hr'⟩,hbad⟩ := hY
      have hn : wsize (localWheel x.n x.N l) Z ≤ 5 := by linarith only [hZ'.upper,o.upper]
      have h₀ := A.step hF hF' hr' (fun hle => hbad (H F Z hF hn hle hz))
      refine ⟨Z,hZ,hZ',?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hj le_rfl).trans h₀
  obtain ⟨j,hj⟩ := exists_nat_gt ((4.287+η)/(δ/2))
  obtain ⟨B,hB⟩ := grow j
  obtain ⟨x,Z,-,hZ,h₁⟩ := hB.exists
  exact not_le.mpr ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hj) (h₁.trans hZ.upper)


end
end Linnik2.Cubes.Full.Half

end

/- LimitXFit -/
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

structure Envelope where
  index : ℕ
  radius : ℝ
  cap : ℝ
  pos : 0 < radius
  high : 0 < cap

structure FixedFit (n N d h : ℕ) [NeZero N] (l : (ZMod w)ˣ) (A θ ε : ℝ) (T₀ : Envelope)
    (Z v : Dom n N → ℝ) : Prop where
  pos : ∀ x, 0 ≤ v x
  cap : v ∈ Cube (Dom n N) T₀.cap
  eighth : (𝔼 x, v x ^ 8) ≤ 6+256*A
  gate : pair (primeRay d h l _ - v) (Fusion.gate θ ∘ v) ≤
    3*ε + Real.sqrt (14*ε) + Real.sqrt (A*ε)
  fit : ∃ f ∈ Cube (Dom n N) T₀.radius, ∃ χ ∈ Cube (Dom n N) 1, Invariant (wheel T₀.index.factorial) χ ∧
    Model.size (χ * shift (-(ray _ d h)) f - v) ≤ 14*ε
  dist : Model.mass (traceRay n d h l Z - v) ≤ rayCost w ε

def PreparedRay (d h : ℕ) (l : (ZMod w)ˣ) (A θ ε : ℝ) (T₀ : Envelope) : Demand :=
  fun n N Z => ∀ [NeZero N], ∃ v : Dom n N → ℝ, FixedFit n N d h l A θ ε T₀ Z v

theorem offer_fixed (l : (ZMod w)ˣ) (k : ℕ) (hw : w ∣ wheel s.factorial)
    (hd : 0 < d) (hh : 0 < h) (hs : d ≤ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Offers s (k+1) l (PreparedRay d h l A θ ε) := by
  obtain ⟨A,hA,hp⟩ := primeRay_bounds w hd hh
  refine ⟨A,hA,fun θ hθ hθ' ε he he' => ?_⟩
  obtain ⟨L,hL,hl⟩ := region_choice hd hh he
  obtain ⟨c,hc,hc'⟩ := choose_cut hA he
  obtain ⟨δ,hδ⟩ := pace_choice w L c he
  refine ⟨δ,hδ.pos,fun V => ?_⟩
  have ht := V.total_pos k w
  obtain ⟨η,hη⟩ := precision_choice w (2*L*V.total k w) c δ he
  obtain ⟨q,⟨hr,hq⟩,hsq⟩ := (((hl η hη.pos).and
    (V.trace_fit k hw hd hh hs hη.pos)).and (eventually_ge_atTop s)).exists
  refine ⟨⟨q,V.ceiling k w q,c,V.ceiling_pos ..,hc⟩,_,trim_read w (k+1) hd hh (V.ceiling_pos k w q) c θ he,?_⟩
  filter_upwards [eventually_ge_atTop q] with n hn
  have hX := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hp n,hq n hn,hX.eventually (hr n hn),
    hX.eventually ((span_grows (Nat.factorial_pos V.stage)).eventually_ge_atTop 1)]
      with N hN hN' hN'' hspan
  intro _ _ F Z hF hZ hz hf _
  let : NeZero (span V.stage.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hw' := hw.trans ((wheel_chain (hsq.trans hn)).trans hx)
  have hsh := V.shelter hw hw' l hF hL q d h
  obtain ⟨hu,hv⟩ := hN' l F hF
  have H := projection_bound hc he he' hθ hθ' hc' (by positivity) (hN l)
    hn (hN'' hx) hδ hη hsh hu hv hz hf
  refine ⟨_,H.pos,?_,H.eighth,H.gate,⟨_,hu,_,clipTop_cap ..,?_,H.small⟩,
    projection_distance he (hN'' hx) hδ hη hv hz hZ H⟩
  · refine cube.mpr fun x => ?_
    rw [abs_of_nonneg (H.pos x)]
    exact ((clipTop_binary L (ridge q _ d h)).trimmed_range hc.le (traceRay q d h l F) x).2
  exact shutter_inv ((wheel_chain hn).trans hx) d h L


end
end Linnik2.Cubes.Full.Half

end

/- LimitXAdaptive -/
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

abbrev FieldAt := ∀ x : Sample, x.Func

theorem Run.first (hd : 0 < d) (hh : 0 < h) (hs : d ≤ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T₀ : Envelope, ∃ v : FieldAt, ∀ᶠ x in o.models,
        FixedFit x.level x.period d h l A θ ε T₀ x.signal (v x) := by
  classical
  obtain ⟨A,hA,hp⟩ := offer_fixed l k o.wheel_div hd hh hs
  refine ⟨A,hA,fun θ hθ hθ' ε he he' => ?_⟩
  obtain ⟨T₀,ht⟩ := o.select (hp θ hθ hθ' ε he he')
  let P' (x : Sample) := ∃ v : x.Func, FixedFit x.level x.period d h l A θ ε T₀ x.signal v
  let v : FieldAt := fun x => if hx : P' x then Classical.choose hx else 0
  refine ⟨T₀,v,?_⟩
  filter_upwards [ht] with x hx
  have hx' : P' x := hx
  unfold v
  split
  · exact Classical.choose_spec hx'
  · contradiction

lemma Run.sitewise {P : ∀ _n N : ℕ, [NeZero N] → Prop}
    (hp : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], P n N) :
    ∀ᶠ x in o.models, P x.level x.period := by
  refine o.lift (P:=fun z => P z.n z.N) ?_
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
  filter_upwards [hp] with n hn
  filter_upwards [hn] with N hN
  intro _ _
  exact hN

lemma Run.tends : Tendsto Sample.level o.models atTop := by
  apply tendsto_atTop.2
  intro n
  exact o.sitewise (P:=fun m _ [_] => n ≤ m)
    ((eventually_ge_atTop n).mono fun m hm => Eventually.of_forall fun _ _ => hm)

lemma Run.space_tends : Tendsto (fun x : Sample => wheel x.level.factorial*x.period)
    o.models atTop := by
  apply tendsto_atTop.2
  intro M
  refine o.sitewise (P:=fun n N [_] => M ≤ wheel n.factorial*N)
    (Eventually.of_forall fun n => ?_)
  filter_upwards [(dilation (wheel_pos (Nat.factorial_pos n))).eventually_ge_atTop M] with N hN
  intro _
  exact hN


end
end Linnik2.Cubes.Full.Half

end

/- SleeveNearest -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

structure Recover (R : ℝ) (s v : G → ℝ) : Prop where
  pos : ∀ x, 0 ≤ v x
  eighth : (𝔼 x, v x ^ 8) ≤ R
  best : ∀ u : G → ℝ, (∀ x, 0 ≤ u x) → (𝔼 x, u x ^ 8) ≤ R → mass (s-v) ≤ mass (s-u)

theorem recover (hr : 0 ≤ R) (s : G → ℝ) : ∃ v : G → ℝ, Recover R s v := by
  let b : G → ℝ := fun x => max 0 (s x)
  let F : Set (G → ℝ) := Set.Icc 0 b ∩ { v | (𝔼 x, v x ^ 8) ≤ R }
  have he : Continuous (fun v : G → ℝ => 𝔼 x, v x ^ 8) := by
    simp only [expect_eq_sum_div_card]
    fun_prop
  have hc : IsCompact F := isCompact_Icc.inter_right (isClosed_le he continuous_const)
  have hz : (0 : G → ℝ) ∈ F := by
    refine ⟨⟨le_rfl,fun x => le_max_left _ _⟩,?_⟩
    change (𝔼 x : G, (0:ℝ) ^ 8) ≤ R
    simpa using hr
  have hs : Continuous (fun v => mass (s-v)) := by
    simp only [mass,Pi.sub_apply,expect_eq_sum_div_card]
    fun_prop
  obtain ⟨v,hv,hm⟩ := hc.exists_isMinOn ⟨0,hz⟩ hs.continuousOn
  refine ⟨v,hv.1.1,hv.2,fun u hu he' => ?_⟩
  let z := fun x => min (b x) (u x)
  have hl : ∀ x, 0 ≤ z x := fun x => le_min (le_max_left _ _) (hu _)
  have hz' : z ∈ F := by
    refine ⟨⟨hl,fun x => min_le_left _ _⟩,le_trans ?_ he'⟩
    exact expect_le_expect fun x _ => pow_le_pow_left₀ (hl x) (min_le_right _ _) _
  refine le_trans (hm hz') ?_
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.sub_apply,z,b]
  rcases le_total (u x) (max 0 (s x)) with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _)),
    abs_of_nonpos (sub_nonpos.mpr ((le_max_right _ _).trans h))]
  linarith


end
end Linnik2.Model

end

/- SleeveInterpolate -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

lemma mass_triangle (f s g : G → ℝ) : mass (f-g) ≤ mass (s-f)+mass (s-g) := by
  simp only [mass,Pi.sub_apply,←expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  rw [abs_sub_comm (s i) (f i)]
  exact abs_sub_le _ _ _

lemma mass_pos (f : G → ℝ) : 0 ≤ mass f := expect_nonneg fun _ _ => abs_nonneg _

lemma Recover.compare (h : Recover R s f) (hg : ∀ x, 0 ≤ g x) (he : (𝔼 x, g x ^ 8) ≤ R) :
    mass (f-g) ≤ 2*mass (s-g) := by
  rw [two_mul]
  exact (mass_triangle _ _ _).trans (add_le_add_left (h.best _ hg he) _)

lemma mono_moment {x : ℝ} {r : ℕ} (hx : 0 ≤ x) (hr : r ≤ 8) : x^r ≤ 1+x^8 := by
  rcases le_total x 1 with h|h
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hr).trans (le_add_of_nonneg_left zero_le_one)

lemma small_moment [Nonempty G] {r : ℕ} (hf : ∀ x, 0 ≤ f x) (he : (𝔼 x, f x ^ 8) ≤ R)
    (hr : r ≤ 8) : (𝔼 x, f x ^ r) ≤ 1+R := by
  have h := expect_le_expect (s:=(univ : Finset G)) fun x _ => mono_moment (hf x) hr
  rw [expect_add_distrib,expect_const univ_nonempty] at h
  exact h.trans (by gcongr)

lemma cubic_diff [Nonempty G] (hf : ∀ x, 0 ≤ f x) (he : (𝔼 x, f x ^ 8) ≤ R)
    (hg : ∀ x, 0 ≤ g x) (hj : (𝔼 x, g x ^ 8) ≤ R) :
    (𝔼 x, |(f-g) x| ^ 3) ≤ 2*(1+R) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (small_moment hf he (by decide : 3 ≤ 8))
    (small_moment hg hj (by decide : 3 ≤ 8)))
  rw [←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.sub_apply]
  rcases le_total (f x) (g x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_add_of_nonneg_of_le (pow_nonneg (hf _) _)
      (pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr h)) (by linarith [hf x]) _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ (hg _)) _)
    (pow_nonneg (hg _) _)

lemma mass_to_size (f : G → ℝ) :
    size f ^ 2 ≤ mass f * (𝔼 x, |f x| ^ 3) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt |f x|)
    (fun x => Real.sqrt |f x| * |f x|)
  simp only [←mul_assoc,←sq,Real.sq_sqrt (abs_nonneg _),mul_pow,sq_abs] at h
  simpa only [size,mass,←sq,sq_abs,pow_succ _ 2,mul_comm (|f _|) ((f _)^2)] using h


end
end Linnik2.Model

end

/- SleeveGate -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

open Fusion

lemma size_flip (f g : G → ℝ) : size (f-g) = size (g-f) := by
  simp only [size,Pi.sub_apply]
  exact expect_congr rfl fun _ _ => sub_sq_comm _ _

lemma size_break (f z g : G → ℝ) : size (f-g) ≤ 2*size (f-z)+2*size (z-g) := by
  simpa only [sub_add_sub_cancel] using size_split (f-z) (z-g)

lemma size_minus (f g : G → ℝ) : size (f-g) ≤ 2*size f+2*size g := by
  simpa only [size,Pi.neg_apply,neg_sq,sub_eq_add_neg] using size_split f (-g)

lemma gate_lip (θ : ℝ) (f g : G → ℝ) :
    size (gate θ ∘ f - gate θ ∘ g) ≤ size (f-g) := by
  refine expect_le_expect fun x _ => ?_
  rw [←sq_abs,←sq_abs ((f-g) _)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  simp only [Pi.sub_apply,Function.comp_apply,gate]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · simp
  exact (abs_max_sub_max_le_abs ..).trans (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem change_gate (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hp : size p ≤ A)
    (hv : size v ≤ B) (hd : size (v-g) ≤ δ) (h : pair (p-g) (gate θ ∘ g) ≤ ε) :
    pair (p-v) (gate θ ∘ v) ≤ ε + Real.sqrt ((2*A+2*B)*δ) + Real.sqrt δ := by
  have hb := (size_minus p v).trans (by gcongr : 2*size p+2*size v ≤ 2*A+2*B)
  have h₁ := (le_abs_self _).trans (pair_abs_bound hb ((gate_lip θ v g).trans hd))
  have h₂ := (le_abs_self _).trans (physical (g:=g-v) (gate_cube hθ hθ' g))
  rw [one_mul] at h₂
  have h₃ := h₂.trans (mass_bound ((size_flip g v).le.trans hd))
  rw [pair_symm,pair_sub,pair_symm _ (p-v),pair_symm _ (p-v)] at h₁
  rw [pair_symm,pair_sub] at h₃
  simp only [pair_sub] at h h₁ ⊢
  linarith only [h,h₁,h₃]


end
end Linnik2.Model

end

/- ProfileLocal -/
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

def profileError (w : ℕ) (A ε : ℝ) := Real.sqrt (2 * rayCost w ε * (2 * (1 + (6+256*A))))

lemma FixedFit.closeness
    (hf : FixedFit n N d h l A θ ε T₀ Z F)
    (hv : Recover (6+256*A) (traceRay n d h l Z) χ₀) :
    Model.size (χ₀-F) ≤ profileError w A ε := by
  have hm := (hv.compare hf.pos hf.eighth).trans (mul_le_mul_of_nonneg_left hf.dist (by norm_num))
  apply Real.le_sqrt_of_sq_le
  exact (mass_to_size _).trans (mul_le_mul hm (cubic_diff hv.pos hv.eighth hf.pos hf.eighth)
    (expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) ((mass_pos _).trans hm))

lemma FixedFit.smoothing
    (hf : FixedFit n N d h l A θ ε T₀ Z F)
    (hv : Recover (6+256*A) (traceRay n d h l Z) χ₀) :
    ∃ f ∈ Cube (Dom n N) T₀.radius, ∃ χ ∈ Cube (Dom n N) 1,
      Invariant (wheel T₀.index.factorial) χ ∧
      Model.size (χ * shift (-(ray _ d h)) f - χ₀) ≤ 2*(14*ε)+2*profileError w A ε := by
  obtain ⟨f,hf',χ,hχ,hi,he⟩ := hf.fit
  refine ⟨_,hf',_,hχ,hi,(size_break _ F _).trans ?_⟩
  rw [size_flip F χ₀]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left (hf.closeness hv) (by norm_num))

lemma tiny_continuous {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ f δ ≤ ε := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [h₀] using (hf.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ 1 :=
    (ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hp.and (hl.and (ht.eventually (ge_mem_nhds he)))).exists


end
end Linnik2.Cubes.Full.Half

end

/- HyExchange -/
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

theorem exchange [Nonempty I] (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : 2*exponent (Vertex Unit) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
      |Model.pair (p.wide n N-omegaW n.factorial) (shift (ray _ d h) (χ*weave d a u))| ≤ ε := by
  obtain ⟨j,hj,hA⟩ := (p.arbitrary (Bool × I)).exists
  have hB := p.linear Unit
  obtain ⟨δ,hδ,_,hprice⟩ := tiny_continuous
    (f:=fun t => Real.sqrt (4*(fee j*(t+t))) + Real.sqrt (4*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨D,hD,h₀⟩ := project_mask hd hk hd hh hδ k
  obtain ⟨r,hr⟩ := h₀.exists
  have hR : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hr,hB.mass_bound,hB.nn,hA.error hd hk hδ hR h,
    hB.shifted hd hu (half_pos he) hD h,eventually_ge_atTop h,eventually_ge_atTop r]
      with n hn hm hnn ha hb hl hrn
  filter_upwards [hn,hm,hnn,ha,hb,p.wide_le hj n,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hM hP hQ hT hW hS
  intro _ a ha' hc u hc' χ hχ hi
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨g,hg,v,hv,hv',he'⟩ := hN a ha' hc u hc' χ hχ hi
  have hf : Layered I d k n 1 (χ*weave d a u) := ⟨_,ha',hc,_,hc',_,hχ,hi,rfl⟩
  have hi' := inv_widen (wheel_chain hrn) hv'
  have hv₀ := hT _ (layered_stride hh hl hD k hg hv hi')
  have hv₁ := hQ _ _ (hf.grow (le_max_left _ _))
    ((layered_stride hh hl hD k hg hv hi').grow (le_max_right _ _))
  have hx := estimate_cost _ _ _ hP hM (fee_pos j).le hW he' hv₁
  rw [←pair_undo] at hx
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hx.trans hprice))).trans
    ((add_le_add le_rfl hv₀).trans_eq (add_halves ε))

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- RailNormalize -/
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

def up (W : ℕ) (a : ZMod N) : ZMod (W*N) := embed W 0 a

lemma up_add (W r : ℕ) (x t : ZMod N) :
    embed W r x + up W t = embed W r (x+t) := by
  have h := embed_add W r x t.val
  rw [ZMod.natCast_zmod_val] at h
  simpa only [up,embed,zero_add] using h.symm

def duplex (B : ℕ) (Z : ZMod (wheel B*N) → ℝ) (t : ZMod N) (x : ZMod (wheel B*N)) :=
  (Z x-omegaW B x) * (Z (x+up (wheel B) t)-omegaW B (x+up (wheel B) t)) / residueMass B

lemma duplex_eq [NeZero (wheel B)] (V : ℕ → ZMod N → ℝ) (t : ZMod N) :
    duplex B (rebase B V) t = coupled B V t := by
  funext z
  obtain ⟨⟨r,x⟩,rfl⟩ := (classes (wheel B) N).surjective z
  change duplex B _ t (embed _ r.val x) = coupled _ _ t (embed _ r.val x)
  simp only [duplex,up_add,coupled,rebase,omegaW,lift_embed _ r.isLt,germ,
    Pi.sub_apply,Pi.one_apply]
  have h : 0 < residueMass B := zero_lt_one.trans_le (residue_ge _)
  unfold scale
  split
  · field_simp
  simp

lemma omega_up [NeZero (wheel B)] (t : ZMod N) (x : ZMod (wheel B*N)) :
    omegaW B (x+up (wheel B) t) = omegaW B x := by
  obtain ⟨⟨r,z⟩,rfl⟩ := (classes (wheel B) N).surjective x
  change omegaW B (embed _ r.val z+_) = omegaW B (embed _ r.val z)
  rw [up_add,omegaW,lift_embed _ r.isLt,lift_embed _ r.isLt]

def NeutralOn (B : ℕ) (Z : ZMod (wheel B*N) → ℝ) :=
  ∀ x, Z x * omegaW B x = Z x * residueMass B

lemma neutral_rebase [NeZero (wheel B)] (V : ℕ → ZMod N → ℝ) :
    NeutralOn B (rebase B V) := by
  intro z
  obtain ⟨⟨r,x⟩,rfl⟩ := (classes (wheel B) N).surjective z
  change rebase B V (embed _ r.val x) * omegaW B (embed _ r.val x) = rebase _ _ (embed _ r.val x) * _
  simp only [rebase,omegaW,lift_embed _ r.isLt,scale]
  split <;> simp


end
end Linnik2.Cubes.Full.Half

end

/- RailForms -/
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

abbrev Side (n : ℕ) (ℓ : Fin k → ℕ) :=
  Forms n.factorial (n*2^n.factorial) (fun _ : Unit => ℓ)

abbrev seats (n N : ℕ) := span n.factorial (wheel n.factorial*N)
abbrev PairSlot (n N k : ℕ) := Twins (seats n N) k
abbrev moving (n : ℕ) (ℓ : Fin k → ℕ) (x : PairSlot n N k) : ZMod N :=
  spacing n.factorial ℓ x

omit [Fintype I] [DecidableEq I] in
lemma side_join (hℓ : Side n ℓ) {a : I → Fin k → ℕ}
    (ha : Forms n.factorial (n*2^n.factorial) a) :
    Forms n.factorial (n*2^n.factorial) (GridCS.extend ℓ a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; cases i with
    | none => exact hℓ.pos ()
    | some i => exact ha.pos i
  · intro i; cases i with
    | none => exact hℓ.cap ()
    | some i => exact ha.cap i
  · intro i; cases i with
    | none => exact hℓ.even ()
    | some i => exact ha.even i
  · intro i; cases i with
    | none => exact hℓ.smooth ()
    | some i => exact ha.smooth i

lemma side_single (hd : 0 < d) (he : d*b = n.factorial)
    (hh : 0 < h) (hn : h ≤ n) (i : WordSpace b k) :
    Side n (multiLabels d (fun _ => h) i) :=
  valid_multi hd he (fun _ : Unit => fun _ : Fin k => h)
    (fun _ _ => hh) (fun _ _ => hn) (fun _ => i)

def twinWeight (n N : ℕ) (ℓ : Fin k → ℕ) (Z : Dom n N → ℝ)
    (z : PairSlot n N k) : Dom n N → ℝ :=
  duplex n.factorial Z (moving n ℓ z)

def Pays (n N k : ℕ) (ε : ℝ) (ρ : PairSlot n N k → ℝ) :=
  (∀ z, 0 ≤ ρ z) ∧ (𝔼 z, ρ z) ≤ ε


end
end Linnik2.Cubes.Full.Half

end

/- RailPeriod -/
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

theorem Serves.panels [Nonempty I] (hY : Serves (Option I) Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Option I)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b=n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Pays n N k ε ρ ∧ ∀ z : PairSlot n N k,
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
    |𝔼 x, twinWeight n N ℓ (Y n N) z x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) x)| ≤ ρ z := by
  have hs := half_pos he
  filter_upwards [hY.volume k hk _ (pow_pos hs (2^Fintype.card I))] with n hn
  intro b h
  have hp : 0 < d*b := h.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit (Option I) hw hb (n*2^n.factorial) k, hn] with N hN hvol
  intro _ ℓ hℓ a ha hc
  obtain ⟨V,eq,hh⟩ := hvol
  let : NeZero (seats n N) := ⟨(show 0 < seats n N from hh.1).ne'⟩
  let D := fun i => multiLabels (b:=b) (m:=k) d (a i)
  have hD := valid_multi hd h a ha hc
  refine ⟨fun z => panelCost (seats n N) n.factorial D V (ε/2) (moving n ℓ z),⟨?_,?_⟩,?_⟩
  · exact fun z => panelCost_nn hs _
  · exact (panel_mean (d:=D) (b:=ℓ) hb hs hh hN.2 (fun z => side_join hℓ (hD z))).trans_eq
      (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  intro z u hu v hv hv'
  have hf := panel_trial (V:=V) (M:=seats n N) hs hD u hu
    (fun j => v ↑j) (fun j _ => cube.mp hv _) (moving n ℓ z)
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
  simp only [twinWeight,eq,duplex_eq,strideDepth,split_multi,h,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- RailMajor -/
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

lemma abs_difference_pair {x y x' y' a b t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : a ≤ t) (hby : b ≤ t) (ht : 0 < t)
    (hD : 1 ≤ D) (h₁ : x ≤ D*x') (h₂ : y ≤ D*y') :
    |(x-a)*(y-b)/t| ≤ D^2*((x'-a)*(y'-b)/t + 2*x' + 2*y') := by
  have hd := zero_lt_one.trans_le hD
  have hx' := nonneg_of_mul_nonneg_right (hx.trans h₁) hd
  have hy' := nonneg_of_mul_nonneg_right (hy.trans h₂) hd
  have h₃ : |x-a| ≤ D*(x'+a) := by
    rw [mul_add]
    exact (abs_sub x a).trans (by
      rw [abs_of_nonneg hx,abs_of_nonneg ha]
      exact add_le_add h₁ (le_mul_of_one_le_left ha hD))
  have h₄ : |y-b| ≤ D*(y'+b) := by
    rw [mul_add]
    exact (abs_sub y b).trans (by
      rw [abs_of_nonneg hy,abs_of_nonneg hb]
      exact add_le_add h₂ (le_mul_of_one_le_left hb hD))
  rw [abs_div,abs_mul,abs_of_pos ht]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul h₃ h₄ (abs_nonneg _)
    ((abs_nonneg _).trans h₃)) ht.le)
  rw [mul_mul_mul_comm,←sq,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (div_le_iff₀ ht).mpr
  rw [add_mul _ _ t,add_mul _ _ t,div_mul_cancel₀ _ ht.ne']
  linarith only [mul_le_mul_of_nonneg_left hax hy',mul_le_mul_of_nonneg_left hby hx']

omit [NeZero N] in
lemma omega_lt (x : ZMod (wheel B*N)) : omegaW B x ≤ residueMass B := by
  simp only [omegaW,lift,scale]
  split
  · exact le_rfl
  exact zero_le_one.trans (residue_ge _)

omit [NeZero N] in
lemma duplex_major (t : ZMod N) (x : Dom n N) (hz : ∀ x, 0 ≤ Z x)
    (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x) :
    |duplex n.factorial Z t x| ≤ D^2*(duplex n.factorial Z' t x +
      2*Z' x + 2*Z' (x+up (wheel n.factorial) t)) :=
  abs_difference_pair (hz _) (hz _) (scale_nn ..) (scale_nn ..) (omega_lt _) (omega_lt _)
    (zero_lt_one.trans_le (residue_ge _)) hD (hu _) (hu _)

lemma duplex_mass (t : ZMod N) (hz : ∀ x, 0 ≤ Z x)
    (hm : (𝔼 x, Z x) ≤ 4) (he : (𝔼 x, duplex n.factorial Z t x) ≤ ε) :
    Model.mass (duplex n.factorial Z t) ≤ ε+16 := by
  have h := expect_le_expect (s:=univ) fun x _ =>
    duplex_major (Z':=Z) t x hz (le_refl 1) (fun _ => (one_mul _).symm.le)
  simp only [one_pow,one_mul,expect_add_distrib,←mul_expect,mean_shift] at h
  exact h.trans (by linarith only [hm,he])


end
end Linnik2.Cubes.Full.Half

end

/- RailRescale -/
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

lemma from_mass (hw : Model.mass (Z-omegaW n.factorial) ≤ 3) :
    (𝔼 x, Z x) ≤ 4 := by
  have h₁ := expect_le_expect (s:=univ) fun x _ => le_abs_self (Z x-omegaW n.factorial x)
  replace h₁ := h₁.trans hw
  rw [expect_sub_distrib,wheel_mean (Nat.factorial_pos n)] at h₁
  linarith

omit [NeZero N] in
lemma Pays.adjust {ρ : PairSlot n N k → ℝ} [NeZero (seats n N)] (hp : Pays n N k (ε/4) ρ)
    (he : 0 < ε) (he' : ε ≤ 1) :
    Pays n N k ε (fun z => ρ z + (ρ z+16)*(ε/40)) := by
  refine ⟨fun z => by have := hp.1 z; positivity,?_⟩
  simp only [expect_add_distrib,←expect_mul,expect_const univ_nonempty]
  have hh := hp.2
  have hl : (𝔼 z, ρ z)+16 ≤ 17 := by linarith
  linarith only [he,hh,mul_le_mul_of_nonneg_right hl (show 0 ≤ ε/40 by positivity)]

def Allow (n d k : ℕ) (a : I → Fin k → ℕ) (Z : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
  ∀ v ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) v →
  |Model.pair Z (v*weave d a u)| ≤ ε

theorem Serves.rescaled [Nonempty I] (hY : Serves (Option I) Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Option I)) < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∃ ρ, Pays n N k ε ρ ∧ ∀ z : PairSlot n N k,
      Allow n d k a (twinWeight n N ℓ (Y n N) z) (ρ z) := by
  filter_upwards [hY.panels hd hk (show 0 < ε/4 by positivity), hY.mass_bound,
    hY.nn,eventually_ge_atTop d] with n hn hm hp h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := (ε/40)/(Fintype.card I:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe k hd hpos hδ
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

/- RailShape -/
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

def Stacked (I : Type*) [Fintype I] (d h k n : ℕ) (D : ℝ) (v : ZMod X → ℝ) :=
  ∃ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) ∧
    ∃ χ ∈ Cube (ZMod X) D, Invariant (wheel n.factorial) χ ∧
      v = χ*weave d (k:=k) (fun _ _ => h) u

lemma stacked_stride [Nonempty I] [NeZero (span d X)]
    (hD : 0 < D) (k : ℕ)
    (hf : f ∈ Cube (ZMod X) D) (hχ : χ ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) χ) :
    Stacked I d h k n D (χ*strideTest X d k h f) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let u (j : I) := if j=i then D⁻¹ • f else 1
  have hu (j : I) (x : ZMod X) : |u j x| ≤ 1 := by
    by_cases e : j=i
    · simp only [u,ite_eq_left e,Pi.smul_apply,smul_eq_mul,abs_mul,
        abs_of_pos (inv_pos.mpr hD)]
      exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
    simp [u,e]
  refine ⟨u,hu,D • χ,cube.mpr ?_,
    fun x y => congrArg (D * ·) (hi x y),?_⟩
  · intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le (cube.mp hχ x)
  funext x
  rw [Pi.mul_apply,Pi.mul_apply,weave,prod_eq_single_of_mem i (mem_univ _)]
  · rw [show u i = D⁻¹ • f by simp [u] ]
    change χ x * strideTest _ d k h f x = _ * strideTest X d k h (D⁻¹ • f) x
    rw [strideTest_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
  intro j _ e
  simp [fullTest,probeList,u,e,expect_const univ_nonempty]

def moveBy (t : ZMod X) (f : ZMod X → ℝ) (x : ZMod X) := f (x+t)

omit [DecidableEq I] in
lemma Stacked.grow (hf : Stacked I d h k n R f) (hr : R ≤ D) :
    Stacked I d h k n D f := by
  obtain ⟨u,hu,v,hv,hi,rfl⟩ := hf
  exact ⟨u,hu,v,cube_bigger hv hr,hi,rfl⟩

omit [DecidableEq I] in
lemma Stacked.layer (hf : Stacked I d h k n R f) (hh : 0 < h) (hn : h ≤ n) :
    Layered I d k n R f := ⟨fun _ _ => h,fun _ _ => hh,fun _ _ => hn,hf⟩

omit [DecidableEq I] in
lemma Stacked.move (hf : Stacked I d h k n R f) (s : ZMod X) :
    Stacked I d h k n R (moveBy s f) := by
  obtain ⟨u,hu,v,hv,hi,rfl⟩ := hf
  refine ⟨fun i x => u i (x+s),fun i _ => hu i _,moveBy s v,cube.mpr fun _ => cube.mp hv _,?_,?_⟩
  · intro x y
    unfold moveBy
    rw [add_right_comm]
    exact hi _ _
  funext x
  simp only [moveBy,Pi.mul_apply,weave,full_move]

omit [DecidableEq I] in
lemma Stacked.times (hf : Stacked I d h k n R f) (hg : Stacked I d h k n D g) :
    Stacked (Bool × I) d h k n (R*D) (f*g) := by
  obtain ⟨u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨v,hv,ψ,hψ,hψ',rfl⟩ := hg
  let z (p : Bool × I) := if p.1 then u p.2 else v p.2
  refine ⟨z,fun p x => by unfold z;split;exact hu _ _;exact hv _ _,_,
    cube_mult hχ hψ,inv_times hχ' hψ',?_⟩
  rw [mul_mul_mul_comm]
  funext x
  simp [Pi.mul_apply,weave,Fintype.prod_prod_type,z]


end
end Linnik2.Cubes.Full.Half

end

/- RailAccount -/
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

abbrev Credit (I : Type*) [Fintype I] (n d k h : ℕ) (v : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  Allow n d k (fun _ : I => fun _ => h) v ε

variable [NeZero X]

omit [DecidableEq I] in
lemma Credit.linear [NeZero (span d X)] (hc : Credit I n d k h v ε)
    (hR : 0 < R) (hf : Stacked I d h k n R f) (b : ℕ) :
    |Model.pair v (shift (ray X d b) f)| ≤ R*ε := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  have q : Damped (wheel n.factorial) v (weave d (k:=k) (fun _ _ => h) u) 1 ε := by
    apply damped_of_unit
    intro s t w hw hw'
    have e := hc (fun i x => u i (x+s)) (fun i _ => hu i _) w hw hw'
    simpa only [Model.pair,weave,Pi.mul_apply,Pi.one_apply,mul_one,full_move] using e
  have h₀ := ((q.product hχ hi hR).move (ray X d b)) 0 0
    1 zero_lt_one 1 (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [Model.pair,Pi.one_apply,mul_one,one_mul,add_zero] using h₀

omit [DecidableEq I] in
lemma Credit.mixed (hc : Credit (Bool × I) n d k h v ε)
    (hR : 0 < R) (hf : Stacked I d h k n R f) (hg : Stacked I d h k n R g) :
    Damped (wheel n.factorial) v f g (R*(R*ε)) := by
  obtain ⟨u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨v',hv,ψ,hψ,hψ',rfl⟩ := hg
  have hh : Damped (wheel n.factorial) v (weave d (k:=k) (fun _ _ => h) u)
      (weave d (k:=k) (fun _ _ => h) v') ε := by
    apply damped_of_unit
    intro s t w hw hw'
    let z (p : Bool × I) (x : ZMod X) := if p.1 then u p.2 (x+s) else v' p.2 (x+t)
    have h₂ := hc z (fun p x => by unfold z;split;exact hu _ _;exact hv _ _) w hw hw'
    simpa only [Model.pair,Pi.mul_apply,weave,Fintype.prod_prod_type,Fintype.prod_bool,z,
      ↓reduceIte,Bool.false_eq_true,full_move] using h₂
  exact ((hh.product hχ hχ' hR).flip.product hψ hψ' hR).flip

omit [DecidableEq I] in
lemma Credit.square [NeZero (span d X)] (hc : Credit (Bool × I) n d k h v ε)
    (hR : 0 < R) (hf : Stacked I d h k n R f) (hg : Stacked I d h k n R g) (b : ℕ) :
    |wsize v (shift (ray X d b) (f-g))| ≤ 4*R^2*ε := by
  have F := (hc.mixed hR hf hf).sub (hc.mixed hR hg hf)
  have G := (hc.mixed hR hf hg).sub (hc.mixed hR hg hg)
  let a := ray X d b
  exact ((((F.flip.sub G.flip).move a).flip.move a).diagonal).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- RailDrift -/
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

def Affordable (I : Type*) [Fintype I] (n N d k h : ℕ) [NeZero N]
    (Z : Dom n N → ℝ) (R δ : ℝ) :=
  ∀ f g : Dom n N → ℝ, Layered I d k n R f → Layered I d k n R g →
    wsize Z (shift (ray _ d h) (f-g)) ≤
      wsize (omegaW n.factorial) (shift (ray _ d h) (f-g)) + δ

lemma shift_move (s : ZMod X) (f g : ZMod X → ℝ) (d h : ℕ) :
    moveBy s (shift (ray _ d h) (f-g)) =
      shift (ray _ d h) (moveBy s f-moveBy s g) := by
  funext x
  simp only [moveBy,shift_at,Pi.sub_apply,add_right_comm _ _ s]

lemma wsize_move [NeZero X] (s : ZMod X) (v f : ZMod X → ℝ) :
    wsize (moveBy s v) f = wsize v (moveBy (-s) f) := by
  exact (Fintype.expect_equiv (Equiv.addRight s) _ _
    (fun x => by simp [moveBy])).trans rfl

lemma wheel_move (u : ZMod N) (F : Dom n N → ℝ) :
    wsize (omegaW n.factorial) (moveBy (-up (wheel n.factorial) u) F) =
      wsize (omegaW n.factorial) F := by
  rw [←wsize_move]
  have h : moveBy (up (wheel n.factorial) u) (omegaW n.factorial) = omegaW n.factorial :=
    funext (omega_up u)
  rw [h]

omit [DecidableEq I] in
lemma Affordable.both (ha : Affordable I n N d k h Z R δ)
    (hh : 0 < h) (hn : h ≤ n) (hf : Stacked I d h k n R F) (hg : Stacked I d h k n R G)
    (he : wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ) (u : ZMod N) :
    wsize Z (shift (ray _ d h) (F-G)) ≤ δ+δ ∧
    wsize (moveBy (up (wheel n.factorial) u) Z) (shift (ray _ d h) (F-G)) ≤ δ+δ := by
  refine ⟨(ha _ _ (hf.layer hh hn) (hg.layer hh hn)).trans (add_le_add he le_rfl),?_⟩
  rw [wsize_move,shift_move]
  refine (ha _ _ ((hf.move _).layer hh hn) ((hg.move _).layer hh hn)).trans ?_
  rw [←shift_move,wheel_move]
  exact add_le_add he le_rfl


end
end Linnik2.Cubes.Full.Half

end

/- RailEstimate -/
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

lemma duplex_delta (t : ZMod N) (hz : ∀ x, 0 ≤ Z x)
    (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (hv : wsize (duplex n.factorial Z' t) F ≤ ε)
    (ha : wsize Z' F ≤ δ+δ ∧ wsize (moveBy (up (wheel n.factorial) t) Z') F ≤ δ+δ) :
    wsize (fun x => |duplex n.factorial Z t x|) F ≤ D^2*(ε+8*δ) := by
  let W' := moveBy (up (wheel n.factorial) t) Z'
  have hh : wsize (fun x => |duplex n.factorial Z t x|) F ≤ D^2*
      (wsize (duplex n.factorial Z' t) F + 2*wsize Z' F + 2*wsize W' F) := by
    rw [wsize,wsize,wsize,wsize,mul_expect _ _ 2,mul_expect _ _ 2,←expect_add_distrib,
      ←expect_add_distrib,mul_expect]
    refine expect_le_expect fun x _ => ?_
    have ht := mul_le_mul_of_nonneg_right (duplex_major t x hz hD hu) (sq_nonneg (F x))
    simpa only [W',moveBy,mul_assoc,add_mul] using ht
  exact hh.trans (mul_le_mul_of_nonneg_left (by
    unfold W'
    linarith only [hv,ha.1,ha.2]) (sq_nonneg _))

lemma Credit.mass [NeZero (span d (wheel n.factorial*N))]
    (t : ZMod N) (hz : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) ≤ 4)
    (hc : Credit Unit n d k h (duplex n.factorial Z t) ε) :
    Model.mass (duplex n.factorial Z t) ≤ ε+16 := by
  refine duplex_mass t hz hm ((le_abs_self _).trans ?_)
  have hh := hc (fun _ _ => 1) (fun _ _ => abs_one.le)
    (fun _ => 1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [Model.pair,Pi.mul_apply,weave,fullTest,probeList,expect_const univ_nonempty,
    prod_const_one,mul_one] using hh

lemma debit [NeZero X] (hu : Model.mass v ≤ R)
    (hf : wsize (fun x => |v x|) (f-g) ≤ D) (hg : |Model.pair v g| ≤ δ) :
    |Model.pair v f| ≤ δ+Real.sqrt (R*D) := by
  have hy : |Model.pair v (f-g)| ≤ Real.sqrt (R*D) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (weighted v (f-g)).trans (mul_le_mul hu hf
      (expect_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ((mass_pos _).trans hu))
  rw [show Model.pair v (f-g) = Model.pair v f - Model.pair v g by
    simp only [Model.pair,Pi.sub_apply,mul_sub,expect_sub_distrib] ] at hy
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hy)).trans
    (add_le_add hg le_rfl)


end
end Linnik2.Cubes.Full.Half

end

/- RailTrial -/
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

def invoice (R D δ t u : ℝ) := R*t + Real.sqrt ((t+16) * (D^2*(4*R^2*u+8*δ)))

omit [DecidableEq I] in
lemma rail_trial [NeZero (span d (wheel n.factorial*N))]
    (t : ZMod N) (hh : 0 < h) (hn : h ≤ n) (hz : ∀ x, 0 ≤ Z x)
    (hm : (𝔼 x, Z x) ≤ 4) (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (ha : Affordable I n N d k h Z' R δ)
    (hc : Credit Unit n d k h (duplex n.factorial Z t) ε)
    (hc' : Credit (Bool × I) n d k h (duplex n.factorial Z' t) σ)
    (hR : 1 ≤ R) (hf : Stacked I d h k n 1 F)
    (hg : Stacked I d h k n R G) (hg' : Stacked Unit d h k n R G)
    (he : wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ) :
    |Model.pair (duplex n.factorial Z t) (shift (ray _ d h) F)| ≤ invoice R D δ ε σ := by
  have hr := zero_lt_one.trans_le hR
  have hs := duplex_delta t hz hD hu
    ((le_abs_self _).trans (hc'.square hr (hf.grow hR) hg h))
    (ha.both hh hn (hf.grow hR) hg he t)
  rw [map_sub] at hs
  exact debit (Credit.mass t hz hm hc) hs (hc.linear hr hg' h)


end
end Linnik2.Cubes.Full.Half

end

/- RailSum -/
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

lemma invoice_mean [Nonempty J] {ρ τ : J → ℝ} (hδ : 0 ≤ δ) (hR : 1 ≤ R)
    (h₁ : ∀ z, 0 ≤ ρ z) (h₂ : ∀ z, 0 ≤ τ z)
    (h₃ : (𝔼 z, ρ z) ≤ 1) (h₄ : R*(𝔼 z, ρ z) ≤ δ)
    (h₅ : 4*R^2*(𝔼 z, τ z) ≤ δ) (D : ℝ) :
    (𝔼 z, invoice R D δ (ρ z) (τ z)) ≤ δ+Real.sqrt (17*(D^2*(9*δ))) := by
  simp only [invoice,expect_add_distrib,←mul_expect]
  apply add_le_add h₄
  let f := fun z => ρ z+16
  let g := fun z => D^2*(4*R^2*τ z+8*δ)
  have hf (z) : 0 ≤ f z := add_nonneg (h₁ z) (by norm_num)
  have hg (z) : 0 ≤ g z := mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (by positivity) (h₂ z)) (by positivity))
  change (𝔼 z, Real.sqrt (f z * g z)) ≤ _
  simp only [Real.sqrt_mul (hf _)]
  apply Real.le_sqrt_of_sq_le
  have hc : (𝔼 z, Real.sqrt (f z) * Real.sqrt (g z))^2 ≤ (𝔼 z, f z)*(𝔼 z, g z) := by
    simpa only [Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] using
      expect_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (f z)) (fun z => Real.sqrt (g z))
  apply hc.trans
  refine mul_le_mul ?_ ?_ (expect_nonneg fun z _ => hg z) (by norm_num)
  · simp only [f,expect_add_distrib,expect_const univ_nonempty]
    linarith
  · simp only [g,expect_add_distrib,expect_const univ_nonempty,←mul_expect]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

lemma subfee (hr : 1 ≤ R) (hd : δ ≤ 1) : δ/(4*R^2) ≤ 1 := by
  have := zero_lt_one.trans_le hr
  exact (div_le_iff₀ (by positivity : 0 < 4*R^2)).mpr (by nlinarith)

omit [NeZero N] in
lemma invoice_pays [NeZero (seats n N)] {ρ τ : PairSlot n N k → ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hρ : Pays n N k (δ/(4*R^2)) ρ) (hτ : Pays n N k (δ/(4*R^2)) τ)
    (hp : δ+Real.sqrt (17*(D^2*(9*δ))) ≤ ε) :
    Pays n N k ε (fun z => invoice R D δ (ρ z) (τ z)) := by
  have hR' := zero_lt_one.trans_le hR
  have h₀ : 0 < 4*R^2 := by positivity
  refine ⟨fun z => add_nonneg (mul_nonneg hR'.le (hρ.1 z)) (Real.sqrt_nonneg _),
    (invoice_mean hd hR hρ.1 hτ.1 (hρ.2.trans (subfee hR hd')) ?_ ?_ D).trans hp⟩
  · exact (mul_le_mul_of_nonneg_right (show R ≤ 4*R^2 by nlinarith)
      (expect_nonneg fun z _ => hρ.1 z)).trans ((le_div_iff₀' h₀).mp hρ.2)
  · exact (le_div_iff₀' h₀).mp hτ.2


end
end Linnik2.Cubes.Full.Half

end

/- RailPlan -/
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

def Projected (I : Type*) [Fintype I] (n N d k h : ℕ) [NeZero N] (R δ : ℝ) :=
  ∀ F : Dom n N → ℝ, Stacked I d h k n 1 F →
  ∃ G, Stacked I d h k n R G ∧ Stacked Unit d h k n R G ∧
    wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ

lemma project_stack [Nonempty I] (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Projected I n N d k h R ε := by
  obtain ⟨D,hD,h₀⟩ := project_mask hd hk hd hh he k
  obtain ⟨r,hr⟩ := h₀.exists
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  filter_upwards [hr,eventually_ge_atTop h,eventually_ge_atTop r] with n hn hl hrn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hS
  intro _ F hf
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  obtain ⟨g,hg,v,hv,hv',he'⟩ := hN (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl)
    u hu χ hχ hi
  have hi' := inv_widen (wheel_chain hrn) hv'
  refine ⟨_,?_,?_,he'⟩
  · exact (stacked_stride hD k hg hv hi').grow (le_max_right _ _)
  · exact (stacked_stride hD k hg hv hi').grow (le_max_right _ _)

def PanelPass (I : Type*) [Fintype I] (n N d k h : ℕ) [NeZero N]
    (ℓ : Fin k → ℕ) (Z : Dom n N → ℝ) (ε : ℝ) :=
  ∃ ρ, Pays n N k ε ρ ∧ ∀ z, ∀ F : Dom n N → ℝ, Stacked I d h k n 1 F →
    |Model.pair (twinWeight n N ℓ Z z) (shift (ray _ d h) F)| ≤ ρ z

omit [DecidableEq I] in
theorem Projected.panel [NeZero (span d (wheel n.factorial*N))] [NeZero (seats n N)]
    (hp : Projected I n N d k h R δ) (hh : 0 < h) (hn : h ≤ n) (hz : ∀ x, 0 ≤ Z x)
    (hm : (𝔼 x, Z x) ≤ 4) (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (ha : Affordable I n N d k h Z' R δ)
    (hc : ∃ ρ, Pays n N k (δ/(4*R^2)) ρ ∧ ∀ z,
      Credit Unit n d k h (twinWeight n N ℓ Z z) (ρ z))
    (hc' : ∃ τ, Pays n N k (δ/(4*R^2)) τ ∧ ∀ z,
      Credit (Bool × I) n d k h (twinWeight n N ℓ Z' z) (τ z))
    (hR : 1 ≤ R) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : δ+Real.sqrt (17*(D^2*(9*δ))) ≤ ε) :
    PanelPass I n N d k h ℓ Z ε := by
  obtain ⟨ρ,hρ,hρ'⟩ := hc
  obtain ⟨τ,hτ,hτ'⟩ := hc'
  refine ⟨_,invoice_pays hR hd hd' hρ hτ he,?_⟩
  intro z F hf
  obtain ⟨G,hg,hg',he'⟩ := hp F hf
  exact rail_trial _ hh hn hz hm hD hu ha (hρ' z) (hτ' z) hR hf hg hg' he'


end
end Linnik2.Cubes.Full.Half

end

/- RailChain -/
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

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

namespace Setting
variable (p : Setting)

lemma as_cut {P : Type*} [Fintype P] [DecidableEq P] (b : P → Fin m) (K k : ℕ) :
    Hybrid.tail b K k = Hybrid.cutset (fun _ => 2) b k 1 K := by
  ext A
  simp only [Hybrid.tail,Hybrid.cutset,mem_filter,prod_const]
  refine and_congr_right fun _ => ?_
  by_cases hf : Hybrid.front b k A = ∅
  · simp only [hf,card_empty,pow_zero,le_refl,iff_true]
    intro p hp
    by_contra! h
    have ht : p ∈ Hybrid.front b k A := mem_filter.mpr ⟨hp,h⟩
    simp [hf] at ht
  have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr hf)
  have h₀ : 1 < 2^(Hybrid.front b k A).card := one_lt_pow₀ (by decide : (1:ℕ) < 2) hc.ne'
  rw [iff_false_intro (not_le.mpr h₀),iff_false]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hf
  exact fun h => (not_le.mpr (mem_filter.mp hi).2) (h i (mem_filter.mp hi).1)

lemma narrow_le (hj : k ≤ j) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      p.narrow k n N x ≤ fee j * p.narrow j n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  filter_upwards [p.height hb] with N h
  obtain ⟨_,hy,_,hw',-⟩ := h
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := broadY N
  change rebase B (lattice B y (p.leftPart k (band B y) y) N) (embed (wheel B) r.val t) ≤
    fee j * rebase B (lattice B y (p.leftPart j (band B y) y) N) (embed (wheel B) r.val t)
  rw [rebase,lift_embed _ r.isLt,rebase,lift_embed _ r.isLt,mul_left_comm (fee j)]
  by_cases h₀ : 0 < r.val+wheel B*t.val
  · apply mul_le_mul_of_nonneg_left _ (scale_nn _ _)
    have e := (embed (wheel B) r.val t).val_lt
    rw [embed_id r.isLt] at e
    rw [leftPart,Hybrid.rest,as_cut]
    exact Hybrid.dominate (band B y).law (Hybrid.light20 fun _ => top _)
      (le_refl 1) hj p.width _ _ _ (Hybrid.hit_bound hy h₀ (e.le.trans hw') j)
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

/- RailPass -/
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

namespace Setting
lemma fee_ge_one (j : ℕ) : 1 ≤ fee j := by
  unfold fee
  exact one_le_pow₀ (one_le_exp (by positivity))

variable {i : ℕ}

theorem pair_pass [Nonempty I] (hi : Serves (Option Unit) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hk' : 2*exponent (Vertex (Option (Bool × I))) < k)
    (hu : 2*exponent (Vertex (Option Unit)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ → PanelPass I n N d k h ℓ (p.narrow i n N) ε := by
  obtain ⟨j,⟨_,hA⟩,⟨_,hB⟩,hij⟩ := ((p.arbitrary (Bool × I)).and
    ((p.arbitrary (Option (Bool × I))).and (eventually_ge_atTop i))).exists
  obtain ⟨δ,hδ,hδ',hprice⟩ := tiny_continuous
    (f:=fun t => t + Real.sqrt (17*((fee j)^2*(9*t)))) (by fun_prop) (by simp) he
  obtain ⟨R,hR,hP⟩ := project_stack hd hh hk hδ
  have hr := zero_lt_one.trans_le hR
  have h₀ : 0 < δ/(4*R^2) := by positivity
  have h₁ := subfee hR hδ'
  filter_upwards [hP,hi.mass_bound,hi.nn,hA.error hd hk hδ hr h,
    hi.rescaled hd hu h₀ h₁,hB.rescaled hd hk' h₀ h₁,eventually_ge_atTop h]
      with n hn hm hp ha hc hb hl
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm,hp,ha,hc,hb,p.narrow_le hij n,ht.eventually
    ((span_grows hd).eventually_ge_atTop 1),ht.eventually
    ((span_grows (Nat.factorial_pos n)).eventually_ge_atTop 1)]
      with N hN hM hY hA' hC hB' hW hS hT
  intro _ ℓ hℓ
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (seats n N) := ⟨Nat.ne_of_gt hT⟩
  exact Projected.panel hN hh hl hY (from_mass hM) (fee_ge_one j) hW hA'
    (hC ℓ hℓ (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl))
    (hB' ℓ hℓ (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl))
    hR hδ.le hδ' hprice

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- RailCauchy -/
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

variable [NeZero X]

lemma restrict_sq (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x) = 1)
    (he : ∀ x, f x * Ω x = f x * c) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 x, f x * g x)^2 ≤ 𝔼 x, f x^2 / c := by
  let u (x : ZMod X) := f x * g x / c
  have h₁ : (𝔼 x, f x * g x) = Model.pair Ω u := by
    apply expect_congr rfl
    intro x _
    dsimp [u]
    field_simp
    linear_combination -g x * he x
  rw [h₁]
  have h := weighted Ω u
  simp only [abs_of_nonneg (hn _),hm,one_mul] at h
  refine h.trans (expect_le_expect fun x _ => ?_)
  have ht : Ω x * u x^2 = (f x^2 / c) * g x^2 := by
    dsimp [u]
    field_simp
    linear_combination f x * g x^2 * he x
  rw [ht]
  have hgb : g x ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  exact mul_le_of_le_one_right (by positivity) hgb

lemma back_e (u : U → ZMod X) (f g : ZMod X → ℝ) :
    (𝔼 x, f x * (𝔼 i, g (x+u i))) =
      (𝔼 y, (𝔼 i, f (y-u i)) * g y) := by
  simp only [mul_expect,expect_mul]
  rw [expect_comm,expect_comm (f:=fun y i => f (y-u i)*g y)]
  apply expect_congr rfl
  intro i _
  exact Fintype.expect_equiv (Equiv.addRight (u i)) _ _ (fun x => by simp)


end
end Linnik2.Cubes.Full.Half

end

/- RailSquare -/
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

variable [NeZero X]

lemma back_expand (P : U → ZMod X) (f : ZMod X → ℝ) (c : ℝ) :
    (𝔼 y, (𝔼 i, f (y-P i))^2 / c) =
    (𝔼 z : U × U, 𝔼 x, f x*f (x+(P z.2-P z.1)) / c) := by
  rw [←univ_product_univ,expect_product]
  simp only [sq,expect_mul,mul_expect,expect_div]
  rw [expect_comm]
  apply expect_congr rfl
  intro i _
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  symm
  exact Fintype.expect_equiv (Equiv.addRight (P j)) _ _ (fun x => by
    simp only [Equiv.coe_addRight,add_sub_cancel_right,←add_sub_assoc])

lemma back_cs (P : U → ZMod X) (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x) = 1)
    (he : ∀ x i, f (x-P i) * Ω x = f (x-P i) * c) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 x, f x * (𝔼 i, g (x+P i)))^2 ≤
      (𝔼 z : U × U, 𝔼 x, f x*f (x+(P z.2-P z.1)) / c) := by
  rw [back_e,←back_expand]
  apply restrict_sq hc hn hm _ hg
  intro x
  simp only [expect_mul,he]

lemma square_mean [Nonempty J] (u : J → ℝ) :
    (𝔼 j, u j)^2 ≤ 𝔼 j, u j^2 := by
  simpa only [mul_one,one_pow,expect_const univ_nonempty] using
    expect_mul_sq_le_sq_mul_sq univ u (fun _ => (1:ℝ))


end
end Linnik2.Cubes.Full.Half

end

/- RailAlong -/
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

def along [NeZero X] (e : ZMod X → ℝ) (A : J → ZMod X) (f : ZMod X → ℝ)
    (u : J → ZMod X → ℝ) :=
  𝔼 j, 𝔼 x, e x * f (x+A j) * u j x

variable [NeZero X]

lemma interlace (A : J → ZMod X) (e f : ZMod X → ℝ) (c : ℝ) (r : ZMod X) :
    (𝔼 j, 𝔼 x, e x*f (x+A j) * (e (x+r)*f (x+r+A j)) / c) =
    Model.pair (fun x => e x*e (x+r)/c) (shift A (f * moveBy r f)) := by
  rw [expect_comm]
  unfold Model.pair
  apply expect_congr rfl
  intro x _
  simp only [shift_at,Pi.mul_apply,moveBy,mul_expect]
  apply expect_congr rfl
  intro j _
  rw [add_right_comm x r (A j)]
  ring

lemma along_sq [Nonempty J] (A : J → ZMod X) (P : U → ZMod X)
    (hc : 0 < c) (hn : ∀ x, 0 ≤ Ω x) (hm : (𝔼 x, Ω x) = 1)
    (he : ∀ x i, e (x-P i) * Ω x = e (x-P i) * c)
    (f : ZMod X → ℝ) {u : J → ZMod X → ℝ} (hu : ∀ j x, |u j x| ≤ 1) :
    (along e A f (fun j => shift P (u j)))^2 ≤
      𝔼 z : U × U, Model.pair (fun x => e x*e (x+(P z.2-P z.1))/c)
        (shift A (f * moveBy (P z.2-P z.1) f)) := by
  refine (square_mean _).trans ?_
  have h₀ (j : J) (x : ZMod X) (i : U) :
      e (x-P i) * f (x-P i+A j) * Ω x = e (x-P i) * f (x-P i+A j) * c := by
    rw [mul_right_comm,he,mul_right_comm]
  apply (expect_le_expect (s:=univ) (fun j _ =>
    back_cs (f:=fun x => e x*f (x+A j)) P hc hn hm (h₀ j) (hu j))).trans_eq
  rw [expect_comm]
  exact expect_congr rfl fun z _ => interlace _ _ _ _ _


end
end Linnik2.Cubes.Full.Half

end
