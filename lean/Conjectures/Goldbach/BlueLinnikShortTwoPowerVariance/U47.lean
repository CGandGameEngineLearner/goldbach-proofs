import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U46
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.SingularWheel
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger047 for the common LinnikFiveUnconditional environment.

/- FigTest -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

theorem shell_charge (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < D) (hh : 0 < h₀)
    [NeZero j] (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < k)
    (hu : 2*exponent (Vertex Unit) < k) (he : 0 < η) :
    ∀ᶠ x : Sample in o.models, Charge x.level D h₀ k j (outerShell D h₀ x)
      (terrain x.level x.modulus D h₀) η := by
  obtain ⟨p,ht⟩ := available_net (Bool × (Bool × Fin j))
  have he' : 0 < η/4 := by positivity
  have hP := o.sitewise (P:=fun n N [_] =>
    ∀ x : Dom n N, shell _ x ≤ 3.2043*p.wide n N x)
    (Eventually.of_forall (rich_late p))
  filter_upwards [hP,net_bill p o ht hd hh hk hu he'] with x hx hz
  intro A z hy
  have h₁ (y) : outerShell D h₀ x y ≤ 3.2043 * atRay D h₀ p.wide x y := by
    rw [outerShell,atRay,shift_at,shift_at,mul_expect]
    exact expect_le_expect fun _ _ => hx _
  have h₂ := hz.square hy
  have h₃ := wsize_nn (terrain_nn x.level x.modulus D h₀) z
  linarith only [wmono h₁ z,h₂,h₃,mul_nonneg (sq_nonneg A) he.le]

theorem continuous_near (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < D) (hh : 0 < h₀)
    (hR : 0 < R) {g : ℝ → ℝ} (hg : Continuous g) (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∃ L : ℝ, ∀ᶠ x : Sample in o.models,
      ∀ f : ZMod x.modulus → ℝ, f ∈ Model.Cube (ZMod x.modulus) R → Half.Near x.level D h₀ k j
        (g ∘ shift (-(ray x.modulus D h₀)) f) L η := by
  filter_upwards [stable_continuous hd hh hR hg _ he] with j hj
  intro k
  obtain ⟨L,hL⟩ := hj k
  refine ⟨L,?_⟩
  refine o.on_ring (P₀:=fun n X [_] => ∀ f : ZMod X → ℝ, f ∈ Cube (ZMod X) R → Half.Near n D h₀ k j
    (g ∘ shift (-(ray X D h₀)) f) L η) ?_
  filter_upwards [hL] with n hn
  filter_upwards [hn] with X hx
  intro _ hw f hf
  have h := hx hw 0 (cube_zero zero_le_one) (fun _ _ => rfl)
    1 (Model.cube.mpr fun _ => by simp) (fun _ _ => rfl) f hf
  convert h using 1
  funext y
  simp [Pattern]

end
end Linnik2.Finch.Fig

end

/- FigContinuous -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma shell_test (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < D) (hh : 0 < h₀)
    (hR : 0 < R) {g : ℝ → ℝ} (hg : Continuous g) (he : 0 < η) :
    ∀ᶠ x : Sample in o.models, ∀ f : x.Func, f ∈ Cube x.Space R →
      ∀ v : x.Func, v = g ∘ shift (-(ray x.modulus D h₀)) f → v ∈ Cube x.Space 1 →
        wsize (outerShell D h₀ x) v ≤ 4.001*wsize (ground D h₀ x) v + η := by
  obtain ⟨L,_,hl⟩ := amp_budget o hd hh
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous (f:=testToll L)
    (by unfold testToll; fun_prop) (by simp [testToll]) (half_pos he)
  obtain ⟨j,hj,hj'⟩ := ((continuous_near o hd hh hR hg hδ).and (eventually_ge_atTop 1)).exists
  let : NeZero j := ⟨(show 0 < j from hj').ne'⟩
  let k := 2*exponent (Vertex (Bool × (Bool × Fin j))) + 2*exponent (Vertex Unit) + 1
  obtain ⟨A,hA⟩ := hj k
  obtain ⟨b,hb,_,hb'⟩ := tiny_continuous (f:=fun x => A^2*x)
    (by fun_prop) (by simp) (half_pos he)
  filter_upwards [hl,hA,o.span hd,shell_charge o hd hh (j:=j) (k:=k)
    (by unfold k;omega) (by unfold k;omega) hb] with x hx ha hs hz
  intro f hf v hv hc₁
  let : NeZero (span D x.modulus) := ⟨hs.ne'⟩
  have hn : ∀ z, 0 ≤ outerShell D h₀ x z := shift_positive _ (shell_nn _)
  have h₁ := ha f hf
  rw [←hv] at h₁
  have h₂ := Charge.local_test (dvd_mul_right _ _) hz hn hx hc₁ h₁
  change _ ≤ 4.001*wsize (terrain x.level x.modulus D h₀) v + η
  linarith only [h₂,hc,hb']

def loss (x : ℝ) := max (-x) 0
def outlet (R x : ℝ) := √(loss x / R)

lemma outlet_ok (hR : 0 < R) (hx : |x| ≤ R) : |outlet R x| ≤ 1 := by
  rw [outlet,abs_of_nonneg (sqrt_nonneg _),Real.sqrt_le_one]
  exact (div_le_one hR).mpr (max_le (by linarith only [(abs_le.mp hx).1]) hR.le)

lemma outlet_value (hR : 0 < R) (x : ℝ) : R*(outlet R x)^2 = loss x := by
  rw [outlet,Real.sq_sqrt (div_nonneg (show 0 ≤ loss x from le_max_right _ _) hR.le),mul_div_cancel₀ _ hR.ne']

end
end Linnik2.Finch.Fig

end

/- FigMonomial -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma mirror_bound (h : Mirrored I d₀ k m z η) (hf : SignedSum I d₀ k m f R) :
    |pair z f| ≤ R*η := by
  induction hf with
  | mono hu =>
    obtain ⟨e,a,ha,hb,u,hu,v,hv,hi,rfl⟩ := hu
    rw [one_mul]
    exact h e a ha hb u hu v hv hi
  | plus _ _ h₁ h₂ =>
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib,add_mul] at *
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  | scale s _ ih =>
    rw [pair_right,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

omit [NeZero N] in
lemma power_bound (hf : signedBound Unit d₀ k m R f) (j : ℕ) :
    signedBound (Fin j) d₀ k m (R^j) (f^j) := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨1,.mono ⟨fun _ => false,fun _ _ => 1,fun i => i.elim0,
      fun i => i.elim0,fun _ => 1,fun i => i.elim0,1,
      Model.cube.mpr (fun _ => by simp),fun _ _ => rfl,?_⟩,le_rfl⟩
    funext x
    simp [signedWeave]
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := hf
    obtain ⟨B,hB,hb⟩ := ih
    rw [pow_succ',pow_succ']
    exact ⟨_,Dune.tail_sum hA hB,mul_le_mul ha hb hB.nn (hA.nn.trans ha)⟩

lemma monomial_bound [Nonempty I] (h : Mirrored (Fin (j+1)) d₀ k m z η) (he : 0 ≤ η)
    (hm : 1 ≤ m) (hf : signedBound Unit d₀ k m R f) (hg : signedBound Unit d₀ k m R g)
    (v : I → ZMod N) :
    |pair (shift (-v) (z*f)) (g^j)| ≤ R^(j+1)*η := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := (power_bound hg j).after hm v
  rw [pair_symm,←pair_adj,show pair (z*f) (shift v (g^j)) = pair z (f*shift v (g^j)) by
    simp only [Model.pair,Pi.mul_apply,mul_assoc],pow_succ']
  exact (mirror_bound h (Dune.tail_sum hA hB)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ha hb hB.nn (hA.nn.trans ha)) he)

end
end Linnik2.Finch.Fig

end

/- FigValve -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

def Valve (o : Run g₀ (t₀+1) neutral ε) (d₀ k : ℕ) (R : ℝ) (φ : ℝ → ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ᶠ x : Sample in o.models,
    ∀ f g : x.Func, signedBound Unit d₀ k m R f → signedBound Unit d₀ k m R g →
    ∀ n [NeZero n], ∀ v : Fin n → x.Space,
      |pair (shift (-v) ((liveWeight x-fixedWeight m x)*f)) (φ ∘ g)| ≤ η

variable {φ ψ : ℝ → ℝ}

lemma Valve.plus (h : Valve o d₀ k R φ) (h' : Valve o d₀ k R ψ) :
    Valve o d₀ k R (fun x => φ x + ψ x) := by
  intro η he
  filter_upwards [h _ (half_pos he),h' _ (half_pos he)] with m hm hn
  filter_upwards [hm,hn] with x hx hy
  intro f g hf hg n _ v
  change |pair _ (φ ∘ g + ψ ∘ g)| ≤ _
  have ha := hx f g hf hg n v
  have hb := hy f g hf hg n v
  simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib] at ha hb ⊢
  exact (abs_add_le ..).trans ((add_le_add ha hb).trans_eq (add_halves _))

lemma valve_power (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < d₀) (hk : 0 < k)
    (R c : ℝ) (j : ℕ) :
    Valve o d₀ k R (fun x => c*x^j) := by
  intro η he
  obtain ⟨δ,hδ,_,h₀⟩ := tiny_continuous (f:=fun t => |c| *(R^(j+1)*t))
    (by fun_prop) (by simp) he
  filter_upwards [o.change_at (I:=Fin (j+1)) hd hk hδ,eventually_ge_atTop 1] with m hm hv
  filter_upwards [hm] with x hx
  intro f g hf hg n _ v
  change |pair _ (c • g^j)| ≤ _
  rw [pair_right,abs_mul]
  exact (mul_le_mul_of_nonneg_left (monomial_bound hx hδ.le hv hf hg v)
    (abs_nonneg c)).trans h₀

lemma valve_poly (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < d₀) (hk : 0 < k)
    (R : ℝ) (p : Polynomial ℝ) : Valve o d₀ k R (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | monomial j c =>
    simpa only [Polynomial.eval_monomial] using valve_power o hd hk R c j
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.plus hq

end
end Linnik2.Finch.Fig

end

/- FigHead -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma pair_outlet (hR : 0 < R) (z f : ZMod N → ℝ) :
    pair z (loss ∘ f) = R*wsize z (outlet R ∘ f) := by
  simp only [Model.pair,wsize,comp_apply,mul_expect,mul_left_comm R,outlet_value hR]

lemma feed (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < D) (hh : 0 < h₀)
    (hR : 0 < R) (he : 0 < η) :
    ∀ᶠ x : Sample in o.models, ∀ f : x.Func, f ∈ Cube x.Space R →
      pair (outerShell D h₀ x) (loss ∘ shift (-(ray x.modulus D h₀)) f) ≤
      4.001*pair (ground D h₀ x) (loss ∘ shift (-(ray x.modulus D h₀)) f) + η := by
  have hg : Continuous (outlet R) := by unfold outlet loss;fun_prop
  filter_upwards [shell_test o hd hh hR hg (div_pos he hR),o.span hd] with x hx hs
  intro f hf
  let : NeZero (span D x.modulus) := ⟨hs.ne'⟩
  have hb := cube_shift (-(ray x.modulus D h₀)) hf
  have h := hx f hf _ rfl (Model.cube.mpr fun y => outlet_ok hR (Model.cube.mp hb y))
  rw [pair_outlet hR,pair_outlet hR]
  have h' := mul_le_mul_of_nonneg_left h hR.le
  rwa [mul_add,mul_div_cancel₀ _ hR.ne',mul_left_comm R] at h'

end
end Linnik2.Finch.Fig

end

/- FigOpen -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

theorem valve (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < d₀) (hk : 0 < k)
    (R : ℝ) {φ : ℝ → ℝ} (hc : Continuous φ) :
    Valve o d₀ k R φ := by
  intro η he
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => R*3*t)
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-R) R φ hc.continuousOn δ hδ
  filter_upwards [valve_poly o hd hk R p _ (half_pos he)] with m hm
  filter_upwards [hm,o.tends.eventually_ge_atTop m,(o.span hd)] with x hx hn hs
  intro f g hf hg n _ v
  let : NeZero (span d₀ x.modulus) := ⟨hs.ne'⟩
  have hw := dvd_mul_right (wheel x.level.factorial) x.period
  have hz : Model.mass (shift (-v) ((liveWeight x-fixedWeight m x)*f)) ≤ R*3 := by
    rw [mul_comm _ f]
    exact (shift_mass _ _).trans (mass_product hf.cap (wheel_mass hw ((wheel_chain hn).trans hw)))
  have ha (y) : |φ (g y) - p.eval (g y)| ≤ δ := by
    rw [abs_sub_comm]
    exact (hp _ (abs_le.mp (Model.cube.mp hg.cap _))).le
  exact (price_sup hz ha).trans ((add_le_add (hx f g hf hg n v) ht).trans_eq (add_halves _))

lemma loss_le (hδ : 0 < δ) (x : ℝ) :
    loss x ≤ -(x*lossGate δ x) + δ := by
  simpa only [loss,lossGate,neg_mul,sub_self,abs_zero,add_zero] using rise_loss hδ (-x) (-x)

lemma loss_pair (hδ : 0 < δ) (hp : ∀ x, 0 ≤ W x) (hw : (𝔼 x, W x) = 1) (f : ZMod N → ℝ) :
    pair W (loss ∘ f) ≤ -pair W (fun x => f x*lossGate δ (f x)) + δ := by
  have h := expect_le_expect (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (loss_le hδ (f x)) (hp x))
  simpa only [Model.pair,comp_apply,mul_add,mul_neg,expect_neg_distrib,expect_add_distrib,
    ←expect_mul,hw,one_mul] using h

end
end Linnik2.Finch.Fig

end

/- FigTurn -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

def adjust (δ x : ℝ) := x*lossGate δ x

lemma product_pair (z f g : ZMod N → ℝ) : pair (z*f) g = pair z (f*g) := by
  simp only [pair,Pi.mul_apply,mul_assoc]

lemma turn [NeZero (span D N)] (hδ : 0 < δ) (hv : Invariant (wheel D) W)
    (hn : ∀ x, 0 ≤ Ω x) (hw : (𝔼 x, Ω x) = 1)
    (ha : |pair (shift (-(ray N D h₀)) ((Ω-W)*f))
      (lossGate δ ∘ (shift (-(ray N D h₀)) f))| ≤ δ)
    (hb : |pair (shift (-(ray N D h₀)) ((Ω-W)*1))
      (adjust δ ∘ (shift (-(ray N D h₀)) f))| ≤ δ) :
    pair (shift (-(ray N D h₀)) Ω) (loss ∘ (shift (-(ray N D h₀)) f)) ≤
      -pair (shift (-(ray N D h₀)) (Ω*f))
        (lossGate δ ∘ (shift (-(ray N D h₀)) f)) + 3*δ := by
  let v := -(ray N D h₀)
  let g := shift v f
  have he := (abs_le.mp ha).2
  have he' := (abs_le.mp hb).1
  have hg : adjust δ ∘ g = g * (lossGate δ ∘ g) := rfl
  change -δ ≤ pair (shift v ((Ω-W)*1)) (adjust δ ∘ g) at he'
  rw [mul_one,map_sub,pair_sub,hg,←product_pair,←product_pair] at he'
  rw [sub_mul,map_sub,pair_sub,inv_product hv] at he
  have ht := loss_pair hδ (shift_positive v hn) ((shift_avg v Ω).trans hw) g
  change pair _ (loss ∘ g) ≤ -pair (shift v Ω) (g*(lossGate δ ∘ g)) + δ at ht
  rw [←product_pair] at ht
  change pair (shift v Ω) (loss ∘ g) ≤ -pair (shift v (Ω*f)) (lossGate δ ∘ g) + 3*δ
  linarith only [he,he',ht]

end
end Linnik2.Finch.Fig

end

/- FigDeficit -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma tiny_pair [Nonempty I] (hd : 0 < δ) (v : I → ZMod N)
    (hn : ∀ x, 0 ≤ Ω x) (hw : (𝔼 x, Ω x) = 1)
    (hf : F-f ∈ Cube (ZMod N) δ) (hz : wsize Ω (z-F) ≤ δ^2)
    (hg : g ∈ Cube (ZMod N) 1) :
    |pair (shift (-v) (Ω*z)) g - pair (shift (-v) (Ω*f)) g| ≤ 2*δ := by
  have h₁ := wsize_bounded hn hf
  rw [hw,one_mul] at h₁
  have h₂ := cost_add hn (z-F) (F-f)
  rw [sub_add_sub_cancel] at h₂
  have h₃ := wsize_bounded hn (cube_shift v hg)
  rw [hw,one_pow,one_mul] at h₃
  have hb : wsize Ω (z-f) ≤ (2*δ)^2 := by linarith only [h₂,h₁,hz]
  have h := weighted_cs hn hb h₃
  rw [mul_one,Real.sqrt_sq (by positivity),mul_sub,pair_adj,pair_symm, map_sub,pair_sub] at h
  exact h

lemma gate_bound (f g : ZMod N → ℝ) (δ : ℝ) :
    -pair f (lossGate δ ∘ g) ≤ 𝔼 y, max (-f y) 0 := by
  rw [pair,←expect_neg_distrib]
  refine expect_le_expect fun y _ => ?_
  rw [comp_apply,←neg_mul]
  have ht : 0 ≤ lossGate δ (g y) := sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans
    (mul_le_of_le_one_right (le_max_right _ _) (le_of_abs_le (gate_unit ..)))

lemma deficit_bound {x : Sample} [NeZero (span D x.modulus)]
    {f F : x.Func} (hδ : 0 < δ) (hf : F-f ∈ Cube x.Space δ)
    (hz : wsize (liveWeight x) (totalDensity x-F) ≤ δ^2)
    (hc : deficit (diffuse D h₀ totalDensity) x ≤ δ) :
    -pair (shift (-(ray x.modulus D h₀)) (liveWeight x*f))
        (lossGate δ ∘ (shift (-(ray x.modulus D h₀)) f)) ≤ 3*δ := by
  let v := ray x.modulus D h₀
  let g := lossGate δ ∘ shift (-v) f
  have hg : g ∈ Cube x.Space 1 := Model.cube.mpr fun _ => gate_unit _ _
  have hw : (𝔼 y, liveWeight x y) = 1 := raw_mean (dvd_mul_right _ _)
  have h₁ := le_of_abs_le (tiny_pair hδ v (live_nn x) hw hf hz hg)
  have h₂ := (gate_bound (diffuse D h₀ totalDensity x) (shift (-v) f) δ).trans hc
  change -pair (shift (-v) (liveWeight x*totalDensity x)) g ≤ δ at h₂
  change -pair (shift (-v) (liveWeight x*f)) g ≤ 3*δ
  linarith only [h₁,h₂]

end
end Linnik2.Finch.Fig

end

/- FigMean -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma shell_mean (o : Run g₀ (t₀+1) neutral ε) :
    ∀ᶠ x : Sample in o.models, (𝔼 y : x.Space, shell x.modulus y) ≤ 13 := by
  obtain ⟨P₀⟩ := Fen.choose_net
  have h₁ := o.sitewise (P:=fun n N [_] => ∀ x : Dom n N,
    shell _ x ≤ 3.2043*P₀.wide n N x) (Eventually.of_forall (rich_late P₀))
  have h₂ := o.sitewise (P:=fun n N [_] =>
    Model.mass (P₀.wide n N-omegaW n.factorial) ≤ 3) P₀.budget
  filter_upwards [h₁,h₂] with x hx hy
  have h : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  let netAt : FieldAt := fun u => P₀.wide u.level u.period
  have hb : (𝔼 y, (netAt x y - liveWeight x y)) ≤ 3 := by
    rw [h]
    exact (expect_le_expect fun _ _ => le_abs_self _).trans hy
  rw [expect_sub_distrib,show (𝔼 y, liveWeight x y) = 1 from raw_mean (dvd_mul_right _ _)] at hb
  refine (expect_le_expect (fun y _ => hx y)).trans ?_
  rw [←mul_expect]
  change 3.2043 * (𝔼 y, netAt x y) ≤ 13
  linarith only [hb]

lemma loss_close (hd : 0 < δ) (hn : ∀ x, 0 ≤ W x) (hw : (𝔼 x, W x) ≤ 13)
    (hf : F-f ∈ Cube (ZMod N) δ) :
    pair W (loss ∘ F) ≤ pair W (loss ∘ f) + 13*δ := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hw hd.le))
  rw [pair,pair,expect_mul,←expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  rw [←mul_add,comp_apply,comp_apply]
  apply mul_le_mul_of_nonneg_left _ (hn y)
  unfold loss
  have h := (abs_le.mp (Model.cube.mp hf y)).1
  rw [Pi.sub_apply] at h
  exact max_le (by linarith only [h,le_max_left (-f y) 0])
    (add_nonneg (le_max_right _ _) hd.le)

lemma flip_loss (hd : 0 < δ) (hn : ∀ x, 0 ≤ W x)
    (hw : (𝔼 x, W x) ≤ 13) (v : I → ZMod N) [Nonempty I]
    (hf : F-f ∈ Cube (ZMod N) δ) :
    pair (shift v W) (loss ∘ shift v F) ≤ pair (shift v W) (loss ∘ shift v f) + 13*δ := by
  apply loss_close hd (shift_positive _ hn) ((shift_avg v W).le.trans hw)
  rw [←map_sub]
  exact cube_shift v hf

end
end Linnik2.Finch.Fig

end

/- FigShift -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

def Aligned (x : Sample) (d₀ k m : ℕ) (R δ : ℝ) (φ : ℝ → ℝ) :=
  ∀ f g : x.Func, signedBound Unit d₀ k m R f → signedBound Unit d₀ k m R g →
  ∀ n [NeZero n], ∀ v : Fin n → x.Space,
    |pair (shift (-v) ((liveWeight x-fixedWeight m x)*f)) (φ ∘ g)| ≤ δ

lemma shifted_one {x : Sample} [NeZero (span d₀ x.modulus)] [NeZero (span m.factorial x.modulus)]
    (hm : 1 ≤ m) (hl : m ≤ x.level) (hR : 1 ≤ R) (hδ : 0 < δ)
    (h₁ : Aligned x d₀ (k+1) m R δ (lossGate δ))
    (h₂ : Aligned x d₀ (k+1) m R δ (adjust δ))
    {F f : x.Func} (ha : signedBound Unit d₀ (k+1) m R f)
    (hf : F-f ∈ Cube x.Space δ) (hz : wsize (liveWeight x) (totalDensity x-F) ≤ δ^2)
    (hc : deficit (diffuse m.factorial h₀ totalDensity) x ≤ δ)
    (hs : (𝔼 y : x.Space, shell x.modulus y) ≤ 13)
    (hb : ∀ u : x.Func, u ∈ Cube x.Space R →
      pair (outerShell m.factorial h₀ x) (loss ∘ shift (-(ray x.modulus m.factorial h₀)) u) ≤
      4.001*pair (ground m.factorial h₀ x) (loss ∘ shift (-(ray x.modulus m.factorial h₀)) u) + δ) :
    pair (outerShell m.factorial h₀ x) (loss ∘ shift (-(ray x.modulus m.factorial h₀)) F) ≤ 39*δ := by
  let v := ray x.modulus m.factorial h₀
  let g := shift (-v) f
  have hg := ha.after hm (-v)
  have ho := (signed_one (d:=d₀) (X:=x.modulus) hm (k+1)).weaken hR
  have hw : (𝔼 y, liveWeight x y) = 1 := raw_mean (dvd_mul_right _ _)
  have hp : Invariant (wheel m.factorial) (fixedWeight m x) :=
    raw_inv ((wheel_chain hl).trans (dvd_mul_right _ _))
  have hh := turn hδ hp (live_nn x) hw (h₁ f g ha hg _ v) (h₂ 1 g ho hg _ v)
  have h₃ := deficit_bound (h₀:=h₀) (D:=m.factorial) hδ hf hz hc
  have he : pair (ground m.factorial h₀ x) (loss ∘ g) ≤ 6*δ :=
    hh.trans (by linarith only [h₃])
  refine (flip_loss hδ (shell_nn x.modulus) hs (-v) hf).trans ?_
  change pair (outerShell m.factorial h₀ x) (loss ∘ g) + 13*δ ≤ _
  have hi : pair (outerShell m.factorial h₀ x) (loss ∘ g) ≤
      4.001*pair (ground m.factorial h₀ x) (loss ∘ g) + δ := hb f ha.cap
  linarith only [hi,he,hδ]

end
end Linnik2.Finch.Fig

end

/- FigVariance -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma loss_average (f : I → ℝ) : loss (𝔼 i, f i) ≤ 𝔼 i, loss (f i) := by
  apply max_le
  · rw [←expect_neg_distrib]
    exact expect_le_expect fun _ _ => le_max_left _ _
  exact expect_nonneg fun _ _ => le_max_right _ _

lemma loss_variance (D : ℕ) (f : ZMod N → ℝ) :
    pair (shell N) (loss ∘ act (variance D N) f) ≤
      𝔼 j, pair (shift (-(drum N D j)) (shell N)) (loss ∘ shift (-(drum N D j)) f) := by
  let v := drum N D
  let g := fun j => shift (-(v j)) f
  rw [act_var]
  refine le_trans (b:=pair (shell N) (fun x => 𝔼 j, shift (v j) (loss ∘ g j) x)) ?_ ?_
  · refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (shell_nn ..)
    exact (loss_average (fun j => shift (v j) (g j) x)).trans
      (expect_le_expect fun j _ => loss_average (fun i => g j (x+v j i)))
  rw [pair_avg _ (fun j => shift (v j) (loss ∘ g j))]
  refine le_of_eq (expect_congr rfl fun j _ => ?_)
  rw [pair_adj,pair_symm]

lemma act_unit [NeZero D] [NeZero (span D N)] :
    act (variance D N) 1 = 1 := by
  rw [act_var]
  simp only [shift_one,expect_const univ_nonempty]

lemma var_add [NeZero D] [NeZero (span D N)] (f : ZMod N → ℝ) :
    act (variance D N) (f+1) = act (variance D N) f + 1 := by
  have h : act (variance D N) (f+1) = act (variance D N) f + act (variance D N) 1 :=
    map_add (linear (sym_var _ _)) _ _
  rw [h,act_unit]

def penalty (D : ℕ) (f : ZMod N → ℝ) := pair (shell N) (loss ∘ (act (variance D N) f+1))

lemma penalty_limit [NeZero D] [NeZero (span D N)] {f : ZMod N → ℝ}
    (hh : ∀ j, pair (shift (-(drum N D j)) (shell N))
        (loss ∘ shift (-(drum N D j)) (f+1)) ≤ η) : penalty D f ≤ η := by
  rw [penalty,←var_add]
  exact (loss_variance D (f+1)).trans (expect_le univ_nonempty fun j _ => hh j)

end
end Linnik2.Finch.Fig

end

/- FigPenalty -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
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
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

theorem vanishing (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < η) :
    ∀ᶠ j in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, penalty m.factorial (A₁ j x) ≤ η := by
  let δ := η/39
  have hδ : 0 < δ := by positivity
  have h₀ : Continuous (lossGate δ) := by unfold lossGate rise;fun_prop
  have h₁ : Continuous (adjust δ) := by unfold adjust; fun_prop
  have hh := h.along hv
  filter_upwards [hh.stable,hh.near _ (pow_pos hδ 2)] with j hj hj'
  obtain ⟨r₁,C,hC,hc⟩ := hj.exists
  let R := C+1
  have hR : 1 ≤ R := le_add_of_nonneg_left hC.le
  have hb := Nat.factorial_pos r₁
  have hv₁ := valve o hb (Nat.succ_pos k) R h₀ δ hδ
  have hv₂ := valve o hb (Nat.succ_pos k) R h₁ δ hδ
  filter_upwards [hc,hv₁,hv₂,eventually_ge_atTop 1] with m hm hm₁ hm₂ hm'
  have hd := Nat.factorial_pos m
  have hp := eventually_all.mpr fun t : Fin m.factorial =>
    h.rep.shift_positive hv hd (by positivity : 0 < 1*2^t.val) δ hδ
  have ht := eventually_all.mpr fun t : Fin m.factorial =>
    feed o hd (by positivity : 0 < 1*2^t.val) (zero_lt_one.trans_le hR) hδ
  filter_upwards [hm δ hδ,hj',hm₁.filter_mono hv,hm₂.filter_mono hv,
    (o.span hb).filter_mono hv,(o.span hd).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv,
    hp,ht.filter_mono hv,(shell_mean o).filter_mono hv] with x hx hz ha ha' hs hs' hl hpos hf hw
  let : NeZero (span r₁.factorial x.modulus) := ⟨hs.ne'⟩
  let : NeZero (span m.factorial x.modulus) := ⟨hs'.ne'⟩
  obtain ⟨f,hh,hf'⟩ := hx
  have hA : Aligned x r₁.factorial (k+1) m R δ (lossGate δ) := ha
  have hB : Aligned x r₁.factorial (k+1) m R δ (adjust δ) := ha'
  refine penalty_limit fun t => ?_
  exact (shifted_one (h₀:=1*2^t.val) hm' hl hR hδ hA hB
    (hh.weaken (le_add_of_nonneg_right zero_le_one)) hf' hz (le_of_abs_le (hpos t)) hw
      (hf t)).trans_eq (by unfold δ;ring)

end
end Linnik2.Finch.Fig

end

/- ApricotValue -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect

lemma price_eq (X : ℕ) : price X = capital X := by
  simp only [price,capital,gram,worth,one_pow]

lemma qtall (H : Large X) (hq : q.Prime) (ht : 0.5*log X < log q) :
    limit X < q := by
  have he : ((limit X):ℝ) < (q:ℝ) :=
    (Willow.ceiling_bounds H.log (by norm_num : (0:ℝ) ≤ 0.4983)).2.2.trans_lt
      ((exp_lt_exp.mpr (show (0.4983+0.00001)*log X < log q by linarith [H.log])).trans_eq
        (exp_log (Nat.cast_pos.mpr hq.pos)))
  exact_mod_cast he

lemma value_stage (hj : j ≤ 124) (H : Large X) (hC : Harmonic C)
    (ht : 10000000*(C+1) ≤ log X)
    (ha : pack j X ⊆ Ico 1 q) (hp : p.Prime) (hq : q.Prime)
    (hl : 0.286 ≤ x) (hr : x*log X < log p) :
    worth (pack j X) (fun _ => 1) - Sedge.carrier j X ((p*q:ℕ):ℤ) ≤
      (drop x+0.000001)*log X := by
  have hT : 0 < log X := by linarith only [H.log]
  have hl' : 0 ≤ x := by linarith
  have he := bulk_cost hC.pos (T:=log X) ht
    ((mul_le_mul_of_nonneg_right hl hT.le).trans hr.le) hl' hp
  exact (bulk_loss hC hp hq ha (mul_nonneg (drop_bounds hl').1 hT.le)
    (fun n hn hd => pack_multiple hj hT hp ((le_div_iff₀ hT).mpr hr.le) hn hd)).trans he

theorem value :
    ∀ᶠ X : ℕ in atTop, ∀ {p q : ℕ} {x : ℝ}, p.Prime → q.Prime →
      0.286 ≤ x → x * log X < log p → 0.5*log X < log q →
      (0.481949 - drop x)*log X ≤ Sedge.carrier 124 X ((p*q:ℕ):ℤ) := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Willow.Mean.large,gain_at,ht.eventually_ge_atTop (10000000*(C+1))]
    with X H hg hx
  intro p q x hp hq hl hr hq'
  have ha : Icc 1 (limit X) ⊆ Ico 1 q := fun _ hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans_lt (qtall H hq hq')⟩
  have hu := value_stage (j:=124) le_rfl H hC hx ((pack_small H).trans ha) hp hq hl hr
  rw [price_eq] at hg
  change capital X - Sedge.carrier 124 X ((p*q:ℕ):ℤ) ≤ _ at hu
  linarith only [hu,hg]

end
end Linnik2.Finch.Apricot

end

/- ApricotTheta -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

def band (ℓ : (ZMod w)ˣ) (u v : ℝ) :=
  (win u v).filter fun q : ℕ => q.Prime ∧ (q:ZMod w) = ℓ

def theta (ℓ : (ZMod w)ˣ) (u : ℝ) := ∑ q ∈ band ℓ 0 u, log q

lemma theta_eq [NeZero w] (ℓ : (ZMod w)ˣ) (u : ℝ) :
    theta ℓ u = Willow.sumClass ⌊u⌋₊ w ℓ.val.val := by
  simp only [theta,band,win,Nat.floor_zero,Willow.sumClass,←ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]

lemma theta_add (ℓ : (ZMod w)ˣ) (hu : u ≤ v) :
    theta ℓ v = theta ℓ u + ∑ q ∈ band ℓ u v, log q := by
  have he : band ℓ 0 u ∪ band ℓ u v = band ℓ 0 v := by
    have hm := Nat.floor_mono hu
    ext n
    simp only [band,win,Nat.floor_zero,mem_union,mem_filter,mem_Ioc]
    grind
  have hd : Disjoint (band ℓ 0 u) (band ℓ u v) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp h₁).1).2
  unfold theta
  rw [←he,sum_union hd]

theorem theta_limit (w : ℕ) [NeZero w] :
    ∀ᶠ u : ℝ in atTop, ∀ ℓ : (ZMod w)ˣ,
    0.99999*u ≤ w.totient * theta ℓ u ∧ (w.totient:ℝ) * theta ℓ u ≤ 1.00001*u := by
  refine eventually_all.mpr fun ℓ => ?_
  have hw := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  have ht : Tendsto (fun u => (w.totient:ℝ)*(theta ℓ u/u)) atTop (𝓝 1) := by
    simp only [theta_eq,Willow.sumClass]
    simpa only [mul_inv_cancel₀ hw.ne'] using (tendsto_const_nhds (x:=(w.totient:ℝ))).mul
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (ZMod.val_coe_unit_coprime ℓ))
  filter_upwards [ht.eventually (Icc_mem_nhds (by norm_num : (0.99999:ℝ)<1)
    (by norm_num : (1:ℝ)<1.00001)),eventually_gt_atTop 0] with u h hu
  rw [←mul_div_assoc,le_div_iff₀ hu,div_le_iff₀ hu] at h
  exact h

end
end Linnik2.Finch.Apricot

end

/- ApricotHigh -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

def low (X : ℕ) := exp (0.5*log X)
def high (X p : ℕ) : ℝ := 0.99999*X/p

lemma low_tendsto : Tendsto low atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.5))

lemma separation (hp : 0 < p) (ht : log p ≤ 0.49999*log X)
    (hX : 100000000000 ≤ log X) :
    100000 * low X ≤ high X p := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (fun h => by norm_num [h] at hX))
  have hv : 0 < (p:ℝ) := by positivity
  have h : 100000 ≤ 0.99999*exp (log X - (0.5 * log X + log p)) := by
    linarith only [Real.add_one_le_exp (log X - (0.5 * log X + log p)),ht,hX]
  rw [exp_sub,exp_add,exp_log hx,exp_log hv,←mul_div_assoc,le_div_iff₀ (by positivity)] at h
  rw [high,le_div_iff₀ hv,low,mul_assoc]
  exact h

theorem band_lower (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ {p : ℕ}, 0 < p → log p ≤ 0.49999*log X → ∀ ℓ : (ZMod w)ˣ,
      0.99995 * (X/p:ℝ) ≤ w.totient * ∑ q ∈ band ℓ (low X) (high X p), log q := by
  obtain ⟨y,hm⟩ := eventually_atTop.1 (theta_limit w)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 100000000000,low_tendsto.eventually_ge_atTop y] with X hx hy
  intro p hp hv ℓ
  have h := separation hp hv hx
  have h₀ : 0 ≤ low X := (exp_pos _).le
  have hh : low X ≤ high X p := by linarith
  have h₁ := (hm _ (hy.trans hh) ℓ).1
  have h₂ := (hm _ hy ℓ).2
  rw [theta_add ℓ hh,mul_add] at h₁
  have he : high X p = 0.99999 * (X/p:ℝ) := mul_div_assoc ..
  linarith only [h,h₁,h₂,h₀,he]

end
end Linnik2.Finch.Apricot

end

/- ApricotPairs -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

def mate (ℓ : (ZMod w)ˣ) (p : ℕ) :=
  if h : p.Coprime w then (ZMod.unitOfCoprime p h)⁻¹ * ℓ else 1

def follow (X : ℕ) (ℓ : (ZMod w)ˣ) (p : ℕ) :=
  band (mate ℓ p) (low X) (high X p)

def beginSet (X : ℕ) (a b : ℝ) := Skew.Band.primes (a*log X) (b*log X)
def prodAt (X p q : ℕ) : ZMod X := (↑(p*q) : ZMod X)
def batch (X : ℕ) (ℓ : (ZMod w)ˣ) (a b : ℝ) :=
  (beginSet X a b).biUnion fun p => (follow X ℓ p).image (prodAt X p)

lemma in_follow (hp : p.Prime) (hf : q ∈ follow X ℓ p) :
    q.Prime ∧ 0.5 * log X < log q ∧ p*q < X ∧ (q:ZMod w) = mate ℓ p := by
  obtain ⟨h,ha,he⟩ := mem_filter.mp hf
  obtain ⟨hl,hr⟩ := (in_win (exp_pos _).le).mp h
  have hP := hp.pos
  have hQ := ha.pos
  refine ⟨ha,(lt_log_iff_exp_lt (by positivity)).mpr hl,?_,he⟩
  have hh := (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mp hr
  have ht : ((p*q:ℕ):ℝ) < X := by
    rw [Nat.cast_mul,mul_comm]
    linarith only [hh,show 0 < (q:ℝ)*p by positivity]
  exact_mod_cast ht

lemma prime_sep (_hp : p.Prime) (hq : q.Prime)
    (hl : log p ≤ 0.5 * log X) (hr : 0.5 * log X < log q) : p < q := by
  by_contra! h
  exact (hl.trans_lt hr).not_ge (log_le_log (Nat.cast_pos.mpr hq.pos)
    (Nat.cast_le.mpr h))

lemma prodAt_val (hp : p.Prime) (hf : q ∈ follow X ℓ p) : (prodAt X p q).val = p*q :=
  ZMod.val_natCast_of_lt (in_follow hp hf).2.2.1

lemma prodAt_rough (hp : p.Prime) (hl : 0.286 * log X < log p) (hf : q ∈ follow X ℓ p) :
    Fig.Rough X (prodAt X p q).val := by
  rw [prodAt_val hp hf]
  obtain ⟨hq,hr,_⟩ := in_follow hp hf
  exact ⟨p,q,hp,hq,by linarith only [hl,log_natCast_nonneg X],hr,rfl⟩

end
end Linnik2.Finch.Apricot

end

/- ApricotBatch -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

lemma in_begin (hb : b ≤ 0.49999) (hp : p ∈ beginSet X a b) :
    p.Prime ∧ a*log X < log p ∧ log p ≤ 0.49999*log X := by
  obtain ⟨h,h₁,h₂⟩ := in_primes.mp hp
  exact ⟨h,h₁,h₂.trans (mul_le_mul_of_nonneg_right hb (log_natCast_nonneg _))⟩

lemma prodAt_unique {s : ℕ} (hp : p.Prime) (hr : r.Prime) (hl : log p ≤ 0.49999*log X)
    (h₁ : q ∈ follow X ℓ p) (h₂ : s ∈ follow X ℓ r)
    (he : prodAt X p q = prodAt X r s) : p = r := by
  have ht := congrArg ZMod.val he
  rw [prodAt_val hp h₁,prodAt_val hr h₂] at ht
  obtain ⟨hs,hu,_⟩ := in_follow hr h₂
  have hg := prime_sep hp hs (by linarith only [hl,log_natCast_nonneg X]) hu
  have hd : p ∣ r*s := by rw [←ht];exact dvd_mul_right _ _
  have h := (hp.dvd_mul.mp hd).resolve_right (fun h =>
    hg.ne (((Nat.dvd_prime hs).mp h).resolve_left hp.ne_one))
  exact ((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one

lemma sum_batch (hb : b ≤ 0.49999) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) :
    ∑ i ∈ batch X ℓ a b, F i =
      ∑ p ∈ beginSet X a b, ∑ q ∈ follow X ℓ p, F (prodAt X p q) := by
  rw [batch,sum_biUnion]
  · refine sum_congr rfl fun p hp => sum_image ?_
    have hp' := (in_begin hb hp).1
    intro q hq s hs he
    have ht := congrArg ZMod.val he
    rw [prodAt_val hp' hq,prodAt_val hp' hs] at ht
    exact Nat.eq_of_mul_eq_mul_left hp'.pos ht
  intro p hp r hr hn
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨s,hs,he⟩ := mem_image.mp hj
  obtain ⟨hp,_,hl⟩ := in_begin hb hp
  exact hn (prodAt_unique hp (in_begin hb hr).1 hl hq hs he.symm)

lemma batch_disjoint (hb : b ≤ u) (h₁ : b ≤ 0.49999) (h₂ : v ≤ 0.49999)
    (ℓ : (ZMod w)ˣ) (hX : 0 ≤ log X) :
    Disjoint (batch X ℓ a b) (batch X ℓ u v) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hi
  obtain ⟨r,hr,hh⟩ := mem_biUnion.mp hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp he
  obtain ⟨s,hs,he⟩ := mem_image.mp hh
  obtain ⟨h,_,hl⟩ := in_begin h₁ hp
  have ht := prodAt_unique h (in_begin h₂ hr).1 hl hq hs he.symm
  subst r
  exact (in_primes.mp hr).2.1.not_ge
    ((in_primes.mp hp).2.2.trans (mul_le_mul_of_nonneg_right hb hX))

end
end Linnik2.Finch.Apricot

end

/- ApricotShort -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}

lemma base_upper (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, base B X ≤ 0.1264301*log X := by
  obtain ⟨C,_,h⟩ := Cubes.Full.Willow.den_cost hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,ht.eventually_ge_atTop (10000000*C)] with X H hX
  have he := (abs_le.mp (h H)).2
  rw [show Skew.Band.Willow.size Skew.Band.Willow.a = 0.12643 by
    norm_num [Skew.Band.Willow.size,Skew.Band.Willow.a] ] at he
  change 10000000*C ≤ log X at hX
  unfold base
  linarith only [he,hX]

lemma short_fit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ i : ZMod X, Fig.Rough X i.val → L B X i = base B X := by
  have hn : Skew.Band.Willow.size Skew.Band.Willow.a < 0.214 := by
      norm_num [Skew.Band.Willow.size,Skew.Band.Willow.a]
  filter_upwards [Skew.Band.Willow.Mean.large,power_fit (W:=1) (wheel B:ℝ) hn] with X H h
  intro i hi
  rw [one_mul] at h
  have hx := H.pos
  have hy : 0 < Skew.Band.Willow.smoothLength X := (by decide : 0 < 2).trans_le H.lengths.1
  have hw := wheel_pos hb
  have hs := mul_le_mul_of_nonneg_left
    (Skew.Band.Willow.cutoff_size hx (Skew.Band.Willow.size Skew.Band.Willow.a)) (Nat.cast_nonneg (wheel B))
  rw [Real.rpow_def_of_pos (by positivity) 0.214,mul_comm (log _)] at h
  have ht := (log_le_iff_le_exp (by positivity :
    (0:ℝ) < ↑(wheel B * Skew.Band.Willow.smoothLength X))).mpr
    (by rw [Nat.cast_mul];exact hs.trans h.le)
  have ha := Fig.pulse_clear (hi.above ht) ((expand_outside hb).trans (filter_subset _ _)) (fun _ => 1)
  rw [Cubes.Full.Willow.L,Half.box,ha,base,←den_eq hb]
  simp only [Skew.Band.Mean.worth,mul_one]

end
end Linnik2.Finch.Apricot

end

/- ApricotColor -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}

lemma large_factor (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ {p : ℕ}, p.Prime → 0.286*log X < log p → p.Coprime w := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (4*log w)] with X h
  intro p hp hl
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos w) hd))
  change 4*log w ≤ log X at h
  linarith only [hl,hm,h,log_natCast_nonneg w]

lemma color_product (hp : p.Prime) (hc : p.Coprime w) (hf : q ∈ follow X ℓ p) :
    Cubes.Full.Crown.color ℓ (prodAt X p q) = w.totient := by
  have hh : ((p*q:ℕ):ZMod w) = ℓ := by
    rw [Nat.cast_mul,(in_follow hp hf).2.2.2,mate,dite_eq_left hc,Units.val_mul,
      ←ZMod.coe_unitOfCoprime p hc,←mul_assoc,Units.mul_inv,one_mul]
  rw [Cubes.Full.Crown.color,Skew.Band.Crown.Mean.paint,prodAt_val hp hf,Int.cast_natCast,
    ite_eq_left hh,mul_one]

lemma prime_vanish (hp : p.Prime) (hf : q ∈ follow X ℓ p) :
    Cubes.Full.Crown.P X (prodAt X p q) = 0 := by
  rw [Cubes.Full.Crown.P,prime,prodAt_val hp hf,ite_eq_right]
  exact fun h => Nat.not_prime_mul hp.ne_one (in_follow hp hf).1.ne_one h.1

end
end Linnik2.Finch.Apricot

end

/- ApricotDouble -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

lemma log_pair (hb : b ≤ 0.49999) (hp : p ∈ beginSet X a b) (hf : q ∈ follow X ℓ p) :
    log p * log q ≤ b*(1-b)*log X^2 := by
  obtain ⟨h,_,hr⟩ := in_primes.mp hp
  obtain ⟨hq,_,hx,_⟩ := in_follow h hf
  have he := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos h.pos hq.pos)) (Nat.cast_le.mpr hx.le)
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr h.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)] at he
  have hh := mul_le_mul_of_nonneg_right hb (log_natCast_nonneg X)
  have h₁ := mul_nonneg (sub_nonneg.mpr hr)
    (by linarith [log_natCast_nonneg X] : 0 ≤ log X - b*log X - log p)
  have h₂ := mul_le_mul_of_nonneg_left he (log_natCast_nonneg p)
  linarith only [h₁,h₂]

lemma pair_total (h₀ : 0 < b) (hb : b ≤ 0.49999) (hv : 0 ≤ v)
    (hp : p ∈ beginSet X a b) (F : ZMod X → ℝ)
    (h : ∀ q ∈ follow X ℓ p, v * w.totient * log X^2 ≤ F (prodAt X p q))
    (he : 0.99995*(X/p:ℝ) ≤ w.totient * ∑ q ∈ follow X ℓ p, log q) :
    v/(b*(1-b)) * (0.99995*X) * atom p ≤ ∑ q ∈ follow X ℓ p, F (prodAt X p q) := by
  have hm : 0 < b*(1-b) := mul_pos h₀ (by linarith)
  have he' := mul_le_mul_of_nonneg_left he
    (mul_nonneg (div_nonneg hv hm.le) (log_natCast_nonneg p))
  rw [mul_sum,mul_sum] at he'
  refine le_trans (le_of_eq ?_) (he'.trans ?_)
  · unfold atom
    ring
  refine sum_le_sum fun q hq => le_trans ?_ (h q hq)
  have ht := mul_le_mul_of_nonneg_left (log_pair hb hp hq)
    (mul_nonneg (div_nonneg hv hm.le) (Nat.cast_nonneg w.totient))
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · ring
  have : 0 < 1 - b := by linarith
  field_simp

theorem begin_flow (ha : 0 ≤ a) (hlt : a < b) :
    ∀ᶠ X : ℕ in atTop, 0.9999 * (b-a) * log X ≤ 0.99995 * flow (beginSet X a b) := by
  obtain ⟨C,hC⟩ := distribution_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (20000*C/(b-a))] with X hX
  have hm := (div_le_iff₀ (sub_pos.mpr hlt)).mp (show _ ≤ log X from hX)
  have hh := hC.err (mul_nonneg ha (log_natCast_nonneg X))
    (mul_le_mul_of_nonneg_right hlt.le (log_natCast_nonneg X))
  unfold beginSet
  linarith only [hm,(abs_le.mp hh).1,hC.pos]

end
end Linnik2.Finch.Apricot

end

/- ApricotCount -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Cubes.Full
variable {ℓ : (ZMod w)ˣ}

def factor (a b : ℝ) := 0.9999*(b-a)/(b*(1-b))

theorem batch_count (ha : 0 ≤ a) (hlt : a < b) (hb : b ≤ 0.49999)
    (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ (v : ℝ), 0 ≤ v → ∀ F : ZMod X → ℝ,
      (∀ p ∈ beginSet X a b, ∀ q ∈ follow X ℓ p,
        v * w.totient * log X^2 ≤ F (prodAt X p q)) →
      factor a b * v * (X*log X) ≤ ∑ i ∈ batch X ℓ a b, F i := by
  filter_upwards [begin_flow ha hlt,band_lower w] with X hf hg v hv F hF
  have h₀ := ha.trans_lt hlt
  have hm : 0 < b*(1-b) := mul_pos h₀ (by linarith)
  rw [sum_batch hb]
  calc
    _ = (v/(b*(1-b))*X)*(0.9999*(b-a)*log X) := by unfold factor;ring
    _ ≤ (v/(b*(1-b))*X)*(0.99995*flow (beginSet X a b)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ∑ p ∈ beginSet X a b, v/(b*(1-b)) * (0.99995*X) * atom p := by
      rw [flow,←mul_sum]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hh,_,ht⟩ := in_begin hb hp
      exact pair_total h₀ hb hv hp F (hF p hp) (hg hh.pos ht _)

end
end Linnik2.Finch.Apricot

end

/- ApricotTable -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

def margin (a : ℝ) := 0.708*(0.481949-drop a)-0.1264301

def point (j : ℕ) : ℕ := 2860000 + 4999*j
def grid (j : ℕ) := (point j:ℝ)/10000000
def removed (j : ℕ) := min (4978700 - point j) (8732800 - 2 * point j)
def residue (j : ℕ) := 708*(4819490 - removed j)-1264301000
def cell (j : ℕ) := 9999*4999*residue j^2 / (1000000 * point (j+1) * (10000000-point (j+1)))

theorem bill : ((List.range 428).map cell).sum = 2315292250 := by decide +kernel

lemma grid_incr : StrictMono grid := by
  intro m n h
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact Nat.cast_lt.mpr (by unfold point;omega)

lemma grid_start (j : ℕ) : 0.286 ≤ grid j :=
  le_trans (by norm_num [grid,point] : (0.286:ℝ) ≤ grid 0) (grid_incr.monotone (Nat.zero_le _))

lemma grid_end (hj : j ≤ 428) : grid j ≤ 0.49999 :=
  le_trans (grid_incr.monotone hj) (by norm_num [grid,point])

lemma nat_max_diff (m n : ℕ) : ((m-n:ℕ):ℝ) = max 0 ((m:ℝ)-n) := by
  rcases le_total n m with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

lemma removed_eq (j : ℕ) : (removed j:ℝ) = 10000000 * drop (grid j) := by
  unfold removed drop grid
  rw [Nat.cast_min,nat_max_diff,nat_max_diff,mul_max_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num),mul_zero,max_min_distrib_left]
  push_cast
  congr 2 <;> ring

end
end Linnik2.Finch.Apricot

end

/- ApricotStep -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

lemma margin_range (hx : 0.286 ≤ x) : 0 ≤ margin x ∧ 2*margin x ≤ 1/2 := by
  have hr : drop x ≤ 0.21187 :=
    max_le (by norm_num) ((min_le_left ..).trans (by linarith only [hx]))
  have hz : 0 ≤ drop x := le_max_left ..
  unfold margin
  constructor <;> linarith only [hr,hz]

lemma nat_diff_double (m n k l : ℕ) :
    ((m*(n-k)-l:ℕ):ℝ) = max 0 ((m:ℝ)*max 0 ((n:ℝ)-k)-l) := by
  rw [nat_max_diff,Nat.cast_mul,nat_max_diff]

lemma scale_eq (hx : 0.286 ≤ x) :
    max 0 (708 * max 0 (4819490-10000000 * drop x) - 1264301000) =
    10000000000*margin x := by
  have h := (margin_range hx).1
  unfold margin at h ⊢
  have hp : (0:ℝ) ≤ 4819490-10000000 * drop x := by linarith only [h]
  have hq : (0:ℝ) ≤ 708*(4819490-10000000 * drop x)-1264301000 := by linarith only [h]
  rw [max_eq_right hp,max_eq_right hq]
  ring

lemma residue_eq (j : ℕ) : (residue j : ℝ) = 10000000000*margin (grid j) := by
  refine (nat_diff_double 708 4819490 (removed j) 1264301000).trans ?_
  rw [removed_eq]
  push_cast
  exact scale_eq (grid_start j)

lemma cell_fee (hj : j < 428) :
    (cell j:ℝ)/100000000000 ≤ factor (grid j) (grid (j+1)) * (margin (grid j))^2 := by
  have hu : point (j+1) ≤ 10000000 := by unfold point;omega
  have ha := Nat.div_mul_le_self (9999*4999*residue j^2)
    (1000000*point (j+1)*(10000000-point (j+1)))
  have hr : (cell j:ℝ) * (1000000 * (point (j+1):ℝ) * ((10000000-point (j+1):ℕ):ℝ)) ≤
      9999*4999*(residue j:ℝ)^2 := by exact_mod_cast ha
  rw [Nat.cast_sub hu,residue_eq] at hr
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < grid (j+1)*(1-grid (j+1)) := mul_pos (by linarith) (by linarith)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
  have eq : grid (j+1) - grid j = 0.0004999 := by unfold grid point;push_cast;ring
  rw [eq]
  change _ * ((point _ : ℝ)/10000000 * (1 - (point _ : ℝ)/10000000)) ≤ _
  push_cast at hr
  linarith only [hr]
end
end Linnik2.Finch.Apricot

end

/- ApricotGrid -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

def due (j : ℕ) := factor (grid j) (grid (j+1)) * margin (grid j)^2

lemma nat_table (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, f j) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp

lemma sum_fee_at (n : ℕ) (hn : n ≤ 428) (h : ((List.range n).map cell).sum = 2315292250) :
    0.0231529 ≤ ∑ j ∈ range n, due j := by
  have ht (j : ℕ) (hj : j ∈ range n) : (cell j:ℝ)/100000000000 ≤ due j :=
    cell_fee ((mem_range.mp hj).trans_le hn)
  refine le_trans ?_ (sum_le_sum ht)
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_fee : 0.0231529 ≤ ∑ j ∈ range 428, due j :=
  sum_fee_at 428 le_rfl bill

end
end Linnik2.Finch.Apricot

end

/- ApricotDefect -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Rect (V)
variable {F : ZMod X → ℝ}

def debt (X : ℕ) (i : ZMod X) :=
  0.59*Cubes.Full.Crown.P X i - 0.708*V X i

def defect (B : ℕ) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :=
  color ℓ i * ((debt X i - L B X i * F i)^2 +
    base B X * Fig.shell X i * Fig.loss (F i + 1))

lemma defect_nn (hh : 0 ≤ base B X) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :
    0 ≤ defect B ℓ F i :=
  mul_nonneg (color_nn ..) (add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg hh (Fig.shell_nn ..)) (le_max_right ..)))

lemma tangent (ha : 0.286 ≤ a) (hT : 0 ≤ T) (h₁ : 0 ≤ x)
    (h₂ : x ≤ 0.1264301*T) (hv : (0.481949-drop a)*T ≤ v) (z : ℝ) :
    margin a ^ 2 * T ^ 2 ≤ (0.59*0 - 0.708*v - x*z)^2 + x*(T/2)*Fig.loss (z+1) := by
  have h : margin a * T ≤ 0.708*v-x := by unfold margin;linarith only [hv,h₂]
  have hl : 0 ≤ Fig.loss (z+1) := le_max_right ..
  have hg : -(z+1) ≤ Fig.loss (z+1) := le_max_left ..
  obtain ⟨h₃,h₄⟩ := margin_range ha
  have he := mul_le_mul_of_nonneg_left
    (show margin a*T ≤ 0.708*v+x*z+x*Fig.loss (z+1) by
      linarith only [h,mul_le_mul_of_nonneg_left hg h₁]) (mul_nonneg h₃ hT)
  have ht := mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg h₁ hT) hl)
  linarith only [he,ht,sq_nonneg (0.708*v+x*z-margin a*T)]

end
end Linnik2.Finch.Apricot

end

/- ApricotLocal -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Rect (V)
variable {F : ZMod X → ℝ}

theorem defect_batch (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] (hj : j < 428) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ZMod X → ℝ,
    due j * (X*log X) ≤ ∑ i ∈ batch X ℓ (grid j) (grid (j+1)), defect B ℓ F i := by
  have ha := grid_start j
  have hl := grid_incr (Nat.lt_succ_self j)
  have hb := grid_end (j:=j+1) hj
  filter_upwards [batch_count (by linarith only [ha]) hl hb ℓ,base_lower hB,base_upper hB,
    short_fit hB,large_factor w,value] with X hc h₁ h₂ h₃ h₄ h₅ F
  have ht := log_natCast_nonneg X
  have he := (show 0 ≤ 0.1264299*log X by positivity).trans h₁
  refine hc _ (sq_nonneg (margin (grid j))) _ ?_
  intro p hp q hq
  obtain ⟨hp,hp',_⟩ := in_begin hb hp
  obtain ⟨hq',hr,_⟩ := in_follow hp hq
  have hh := (mul_le_mul_of_nonneg_right ha ht).trans_lt hp'
  have hg := prodAt_rough hp hh hq
  have hv : (0.481949 - drop (grid j))*log X ≤ V X (prodAt X p q) := by
    rw [V,prodAt_val hp hq]
    exact h₅ hp hq' ha hp' hr
  rw [defect,color_product hp (h₄ hp hh) hq,debt,prime_vanish hp hq,h₃ _ hg,
    Fig.shell,ite_eq_left hg,mul_comm (margin _ ^ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent ha ht he h₂ hv _) (Nat.cast_nonneg _)

lemma separated (ℓ : (ZMod w)ˣ) (i j : ℕ) (hi : i < 428) (hj : j < 428) (hne : i ≠ j) (X : ℕ) :
    Disjoint (batch X ℓ (grid i) (grid (i+1))) (batch X ℓ (grid j) (grid (j+1))) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact batch_disjoint (grid_incr.monotone h) (grid_end hi) (grid_end hj) ℓ (log_natCast_nonneg _)
  exact (batch_disjoint (grid_incr.monotone h) (grid_end hj) (grid_end hi) ℓ (log_natCast_nonneg _)).symm

end
end Linnik2.Finch.Apricot

end

/- ApricotSaving -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Rect (V)
variable {F : ZMod X → ℝ}

lemma lower_total [NeZero X] (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ)
    (hh : 0 ≤ base B X)
    (ht : ∀ j ∈ range 428, due j * (X*log X) ≤
      ∑ i ∈ batch X ℓ (grid j) (grid (j+1)), defect B ℓ F i) :
    0.0231529 * log X ≤ 𝔼 i, defect B ℓ F i := by
  let U j := batch X ℓ (grid j) (grid (j+1))
  have he : Set.PairwiseDisjoint (↑(range 428)) U :=
    fun i hi j hj hn => separated ℓ i j (mem_range.mp hi) (mem_range.mp hj) hn X
  have hnn : 0 ≤ (X:ℝ)*log X := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos X)),
    mul_assoc,mul_comm (log X)]
  refine (mul_le_mul_of_nonneg_right sum_fee hnn).trans ?_
  rw [sum_mul]
  refine (sum_le_sum ht).trans ?_
  rw [←sum_biUnion he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => defect_nn hh ℓ F i

theorem saving (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    0.0231529 * log X ≤ 𝔼 i, defect B ℓ F i := by
  filter_upwards [base_lower hB,(eventually_all_finset (range 428)).mpr fun j hj =>
    defect_batch hB ℓ (mem_range.mp hj)] with X hh h
  intro _ F
  have ht := log_natCast_nonneg X
  exact lower_total ℓ F (by linarith only [hh,ht]) fun j hj => h j hj F

end
end Linnik2.Finch.Apricot

end

/- ApricotPrice -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Rect (V)
variable {F : ZMod X → ℝ}
open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

lemma debt_point {u v c r T : ℝ} (hc : 0 ≤ c) (hu : u^2 ≤ T*u) (hv : v*u = r*u) :
    c*(0.59*u - 0.708*v)^2 ≤
      (0.3481*T-0.83544*r)*(c*u) + 0.501264*(c*v^2) := by
  linear_combination 0.3481 * mul_le_mul_of_nonneg_left hu hc - 0.83544*c*hv

lemma debt_mean [NeZero X] (H : Large X) (ℓ : (ZMod w)ˣ) :
    (𝔼 i, color ℓ i * debt X i ^ 2) ≤
      (0.3481*log X-0.83544*capital X)*(𝔼 i, color ℓ i * P X i) +
      0.501264*(𝔼 i, color ℓ i * V X i ^ 2) := by
  rw [mul_expect,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ =>
    debt_point (color_nn ℓ i) (P_square i) (old_mul (V_on_prime H i))

theorem debt_bound (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 i, color ℓ i * debt X i ^ 2) ≤ 0.187045*log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,gain_at,colored_V ℓ,cap_bounds,
    colored_PNT ℓ (by norm_num : (0:ℝ)<0.00000001),ht.eventually_ge_atTop 10000000]
    with X H hg hV hC hp hx
  change 10000000 ≤ log X at hx
  intro _
  have hm : |0.3481*log X-0.83544*capital X| ≤ 10*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,hx]
  have he := mul_le_mul hm hp (abs_nonneg _) (by linarith only [hx])
  rw [←abs_mul] at he
  rw [price_eq] at hg hV
  refine (debt_mean H ℓ).trans ?_
  linarith only [(abs_le.mp he).2,hg,hx,hV]

end
end Linnik2.Finch.Apricot

end

/- ApricotSquare -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Rect
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Rect (V)
variable {F : ZMod X → ℝ}
open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

def earnings (ℓ : (ZMod w)ˣ) (P₀ U W F : ZMod X → ℝ) (i : ZMod X) :=
  1.18*(color ℓ i * P₀ i * F i) - 1.416*(color ℓ i * U i * F i) -
    color ℓ i * W i * F i^2

def shortfall (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ) (i : ZMod X) :=
  color ℓ i * (Fig.shell X i * Fig.loss (F i+1))

lemma close_square (hB : 0 < base B X) (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ)
    (i : ZMod X) (hp : L B X i * P X i = base B X * P X i) :
    base B X*(earnings ℓ (P X) (Cubes.Full.Willow.Rect.charge B X) (rootCost B X) F i - shortfall ℓ F i) =
      color ℓ i * debt X i ^ 2 - defect B ℓ F i := by
  unfold earnings Cubes.Full.Willow.Rect.charge rootCost defect debt shortfall
  field_simp
  linear_combination -1.18*color ℓ i * F i * hp

theorem projected_gain (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (𝔼 i, (earnings ℓ (P X) (Cubes.Full.Willow.Rect.charge B X) (rootCost B X) F i - shortfall ℓ F i)) ≤ 1.29632 := by
  filter_upwards [Skew.Band.Willow.Mean.large,saving hB ℓ,debt_bound ℓ,base_lower hB,L_on_old_prime hB]
    with X H hs hd hh hp
  intro _ F
  have hb : 0 < base B X := by linarith only [hh,H.log]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_expect,expect_congr rfl (fun i _ => close_square hb ℓ F i (hp i)),expect_sub_distrib]
  linarith only [hs F,hd,hh,H.log]

end
end Linnik2.Finch.Apricot

end

/- QuinceFee -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

def fee [NeZero X] (ℓ : (ZMod w)ˣ) (P₀ W F : ZMod X → ℝ) :=
  𝔼 i, (earnings ℓ P₀ W W F i - shortfall ℓ F i)

lemma compare_fee [NeZero X] (ℓ : (ZMod w)ˣ) (W F : ZMod X → ℝ)
    (hc : |𝔼 x, color ℓ x * (Willow.Rect.charge B X x - W x) * F x| ≤ C)
    (hr : |𝔼 x, (color ℓ x * rootCost B X x - color ℓ x * W x) * F x^2| ≤ D)
    (hj : (𝔼 x, (earnings ℓ (P X) (Willow.Rect.charge B X) (rootCost B X) F x - shortfall ℓ F x)) ≤
      1.29632) :
    fee ℓ (P X) W F ≤ 1.29632 + (1.416*C+D) := by
  refine le_trans ?_ (add_le_add hj (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (by norm_num : (0:ℝ) ≤ 1.416)) (abs_le.mp hr).2))
  rw [fee,mul_expect,←expect_add_distrib,←expect_add_distrib]
  exact (expect_congr rfl fun _ _ => by unfold earnings;ring).le

lemma fee_primes (ℓ : (ZMod w)ˣ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W F : ZMod X → ℝ, (∀ i, |F i| ≤ R) →
    fee ℓ (Half.P X) W F ≤ fee ℓ (P X) W F + ε := by
  filter_upwards [Crown.prime_error (1.18*w.totient*R) (by positivity) he] with X h
  intro _ W F hF
  let g (i : ZMod X) := 1.18*color ℓ i*F i
  have hg (i) : |g i| ≤ 1.18*w.totient*R := by
    unfold g
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (color_nn ..))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (color_le ..) (by norm_num)) (hF i)
      (abs_nonneg _) (by positivity)
  unfold fee
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun _ _ => by unfold earnings g; ring

end
end Linnik2.Finch.Quince

end

/- QuinceTrain -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem trained [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.29632 + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(1.416 * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [charge_test hd (by omega) ha hδ,Oxbow.multi_square cutoff_reach hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (projected_gain hb l)] with N h₁ h₂ hj
  intro _ ht u hu
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => Willow.Rect.charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hhq := h₂ _ hv
  simp only [Oxbow.residual,Half.normalized hb] at hhq
  have hq := dye_power (a:=a) (u:=u) l hw hx (rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) hhq
  refine (compare_fee (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ))
    l (omegaW n.factorial) (rowSum d a u) hlin hq (hj _)).trans ?_
  refine add_le_add le_rfl ?_
  change 1.416 * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (1.416 * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Quince

end

/- QuinceRow -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem wide [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.29632 + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [trained (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv
  rw [dilute_list] at h
  exact h

theorem at_primes [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (Half.P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ 1.29632 + ε := by
  filter_upwards [wide l hd hw hk ha R (half_pos he)] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (fee_primes (R:=Fintype.card J*R) l (by positivity) (half_pos he)),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp (omegaW n.factorial) _ (row_bound (d:=d) a hu)
  linarith only [hw',hN ht u hu]

end
end Linnik2.Finch.Quince

end

/- QuincePanel -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma to_panel (hf : Blend (Base X d k b) R f) :
    Panel d (@label k b) R f := by
  induction hf with
  | zero =>
    refine ⟨0,fun _ _ => (abs_zero (α:=ℝ)).le,?_⟩
    funext x
    simp [rowSum,fullTest,probeList]
  | one h =>
    obtain ⟨α,ha,hb,v,hv,rfl⟩ := read_unit h
    obtain ⟨i,rfl⟩ := label_of α (fun j => ⟨ha j,hb j⟩)
    exact Panel.single d label i hv
  | scalar c _ ih => exact ih.scale c
  | plus _ _ ih jh => exact ih.add jh
  | weaken _ h ih => exact ih.raise h

lemma panel_bound [NeZero w] (o : Run s (t+1) neutral η) (ℓ : (ZMod w)ˣ)
    (hw : w ∣ wheel d) (hd : 0 < d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a R g →
      fee ℓ (P x.modulus) (liveWeight x) g ≤ 1.29632 + ε := by
  have hp := at_primes ℓ hd hw hk ha hR he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ R) →
      fee ℓ (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) (rowSum d a u) ≤
        1.29632 + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg
  obtain ⟨u,hu,rfl⟩ := hg
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  rw [hh]
  exact hx u hu

end
end Linnik2.Finch.Quince

end

/- QuinceClose -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma slide {s p h f g : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hg : |g| ≤ R) (hd : 0 ≤ δ) (he : |f-g| ≤ δ) :
    1.18*p*f - 1.416*h*f - h*f^2 - s*Fig.loss (f+1) ≤
      1.18*p*g - 1.416*h*g - h*g^2 - s*Fig.loss (g+1) +
        (2+2*R)*δ*(p+h+s) := by
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have ht : Fig.loss (g+1) ≤ Fig.loss (f+1)+δ :=
    max_le (by linarith only [hr,show -(f+1) ≤ Fig.loss (f+1) from le_max_left ..])
      (add_nonneg (le_max_right ..) hd)
  have hu := mul_le_mul hg he (abs_nonneg _) hR
  rw [←abs_mul] at hu
  have hb := (abs_le.mp hu).1
  have hv : 1.416*(g-f) + g^2-f^2 ≤ (2+2*R)*δ := by
    linarith only [hl,hb,sq_nonneg (f-g),hd]
  have hu' : 1.18*(f-g) ≤ (2+2*R)*δ := by linarith only [hr,hd,mul_nonneg hR hd]
  have hs' : Fig.loss (g+1)-Fig.loss (f+1) ≤ (2+2*R)*δ := by
    linarith only [ht,hd,mul_nonneg hR hd]
  linarith only [mul_le_mul_of_nonneg_left hv hh,mul_le_mul_of_nonneg_left hu' hp,
    mul_le_mul_of_nonneg_left hs' hs]

lemma fee_slide [NeZero X] (ℓ : (ZMod w)ˣ) (hW : ∀ i, 0 ≤ W i)
    (hΩ : ∀ i, 0 ≤ Ω i) (hR : 0 ≤ R) (hg : g ∈ Cube (ZMod X) R) (hd : 0 ≤ δ)
    (he : f-g ∈ Cube (ZMod X) δ) (hw : (𝔼 i, (W i + Ω i + Fig.shell X i)) ≤ 16) :
    fee ℓ W Ω f ≤ fee ℓ W Ω g + w.totient*((2+2*R)*δ)*16 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity)))
  rw [fee,fee,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have h := slide (Fig.shell_nn X i) (hW i) (hΩ i) hR (cube.mp hg i) hd (cube.mp he i)
  have ht := mul_le_mul_of_nonneg_right (Crown.color_le ℓ i) (mul_nonneg
    (by positivity : 0 ≤ (2+2*R)*δ) (add_nonneg (add_nonneg (hW i) (hΩ i)) (Fig.shell_nn X i)))
  unfold earnings shortfall
  linarith only [mul_le_mul_of_nonneg_left h (Crown.color_nn ℓ i),ht]

end
end Linnik2.Finch.Quince

end

/- QuinceFamily -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma family_bound [NeZero w] (ℓ : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 16384 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, fee ℓ (primeField x) (liveWeight x) (V₀ x) ≤ 1.29632 + ε := by
  obtain ⟨r,⟨b,_,R,hR,hh⟩,hr⟩ := (hV.and (eventually_ge_atTop q)).exists
  let δ := ε/(2*(w.totient*(2+2*R)*16+1))
  have hp := Nat.factorial_pos r
  have hR' := zero_le_one.trans hR
  have hδ : 0 < δ := by unfold δ; positivity
  have hd := panel_bound (a:=@label k b) o ℓ (hw.trans (wheel_chain hr)) hp hk
    label_positive hR' (half_pos he)
  filter_upwards [hh _ hδ,hd.filter_mono hv,o.combined_mass.filter_mono hv,
    (Fig.shell_mean o).filter_mono hv,
    (o.space_tends.eventually ((span_grows hp).eventually_ge_atTop 1)).filter_mono hv]
    with x hx hy hm hs hn
  let : NeZero (span r.factorial x.modulus) := ⟨(show 0 < span r.factorial x.modulus from hn).ne'⟩
  obtain ⟨g,hg,hdiff⟩ := hx
  have hw' : (𝔼 y : x.Space, (Half.P x.modulus y + liveWeight x y + Fig.shell x.modulus y)) ≤ 16 := by
    rw [expect_add_distrib]
    exact (add_le_add hm hs).trans (by norm_num)
  have hl := fee_slide (W:=Half.P x.modulus) ℓ (fun i => (Half.P_range i).1) (live_nn x) hR' (full_cube hg)
    hδ.le hdiff hw'
  refine hl.trans ((add_le_add (hy g (to_panel hg)) le_rfl).trans ?_)
  have h : 2*(w.totient*(2+2*R)*16+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Quince

end

/- QuinceSubset -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)

def gain (Y Ω F : ZMod X → ℝ) :=
  1.18*pair Y F - 1.416*pair Ω F - wsize Ω F

lemma fee_exact (ℓ : (ZMod w)ˣ) (Y Ω F : ZMod X → ℝ) :
    fee ℓ Y Ω F =
      1.18*pair (color ℓ*Y) F - 1.416*pair (color ℓ*Ω) F - pair (color ℓ*Ω) (F*F) -
      pair (color ℓ*Fig.shell X) (Fig.loss ∘ (F+1)) := by
  simp only [fee,pair,mul_expect,←expect_sub_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [earnings,shortfall,Pi.mul_apply,Pi.add_apply,Pi.one_apply,Function.comp_apply,
    show Crown.color ℓ i = color ℓ i from rfl]
  ring

lemma fee_sum (S : Finset (ZMod w)ˣ) (Y Ω F : ZMod X → ℝ) :
    ∑ ℓ ∈ S, fee ℓ Y Ω F =
      w.totient * (gain (arrayPaint S*Y) (arrayPaint S*Ω) F -
        pair (arrayPaint S*Fig.shell X) (Fig.loss ∘ (F+1))) := by
  simp only [fee_exact,sum_sub_distrib,←mul_sum,sum_masks,gain,wsize_pair]
  ring

lemma fee_set [NeZero w] (S : Finset (ZMod w)ˣ) {Y : ZMod X → ℝ}
    (he : 0 ≤ ε) (hf : ∀ ℓ : (ZMod w)ˣ, fee ℓ Y Ω F ≤ 1.29632 + ε)
    (hl : pair (Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε) :
    gain (arrayPaint S*Y) (arrayPaint S*Ω) F ≤ 1.29632*portionSize S + 2*ε := by
  have hp : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have ht := sum_le_sum (s:=S) (fun ℓ _ => hf ℓ)
  rw [fee_sum,sum_const,nsmul_eq_mul,←residue_take S] at ht
  have hm : portionSize S ≤ 1 := (div_le_one hp).mpr
    (Nat.cast_le.mpr (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hu : pair (arrayPaint S*Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε := by
    refine le_trans (expect_le_expect fun i _ => ?_) hl
    rw [Pi.mul_apply,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Fig.shell_nn ..) (le_max_right ..))
      ((arrayPaint_values S i).elim (fun h => h.trans_le zero_le_one) Eq.le)
  rw [mul_assoc] at ht
  linarith only [hu,le_of_mul_le_mul_left ht hp,mul_le_mul_of_nonneg_right hm he]

end
end Linnik2.Finch.Quince

end

/- QuinceMove -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

def motion (d : ℕ) (f : ZMod X → ℝ) := act (variance d X) f

def tariff (d X : ℕ) [NeZero X] (x : ZMod X) :=
  1.18*variance d X x - variance d X x ^ 2

lemma tariff_level (d X : ℕ) [NeZero X] : Level d (tariff d X) := by
  have h := Level.var d X
  exact ⟨fun x => by simp only [tariff,h.even x],
    fun hv x => by simp only [tariff,h.fixed hv x]⟩

lemma motion_mean [NeZero d] [NeZero (span d X)] (hw : Invariant (wheel d) W)
    (f : ZMod X → ℝ) : pair W (motion d f) = pair W f := by
  have h := (Level.var d X).push hw 1
  rw [act_unit,one_mul] at h
  rw [motion,Elm.dual (sym_var _ _),h]

lemma motion_contract [NeZero d] (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) : wsize W (motion d f) ≤ wsize W f :=
  (Level.var d X).contract hw hn (Orbit.intensity_unit 1) f

lemma trace_tariff (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) :
    trace W f (tariff d X) = 1.18*pair W (f * motion d f) - wsize W (motion d f) := by
  have h := Level.var d X
  rw [motion,←trace_eq h hw hn,wsize_pair,spectral h h hw hn]
  simp only [trace,tariff,sq,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

end
end Linnik2.Finch.Quince

end

/- QuinceMoments -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

structure Moments (Ω W f g : ZMod X → ℝ) (ε : ℝ) : Prop where
  left : |pair (Ω-W) f| ≤ ε
  right : |pair (Ω-W) g| ≤ ε
  cross : |pair (Ω-W) (f*g)| ≤ ε
  sq : |pair (Ω-W) (g*g)| ≤ ε

lemma near_moments [NeZero d] [NeZero (span d X)] [NeZero (span r X)]
    (hb : 0 < b) (hR : 1 ≤ R) (hδ : 0 < δ)
    (h : R*(R*δ)+chargeError R 1 δ ≤ ε)
    (hf : Near r k b R δ f)
    (hm : Model.mass (Ω-W) ≤ 3) (hp : Plain X r k b (Ω-W) δ) :
    Moments Ω W f (motion d f) ε := by
  have hg : Near r k b R δ (motion d f) := by
    simpa only [one_mul,motion] using hf.act (sym_var d X) (fare_var d X) zero_lt_one hδ
  have hh := unit_near (N:=X) (k:=k) (d₀:=r) hb hR hδ.le
  refine ⟨?_,?_,(hf.plain hg hm hp hδ.le).trans h,(hg.plain hg hm hp hδ.le).trans h⟩
  · simpa only [mul_one] using (hf.plain hh hm hp hδ.le).trans h
  simpa only [mul_one] using (hg.plain hh hm hp hδ.le).trans h

lemma masked_moments (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ χ, Sheet m x χ →
      Moments (χ*liveWeight x) (χ*fixedWeight m x) (V₀ x) (motion m.factorial (V₀ x)) ε := by
  obtain ⟨r,b,hb,R,hR,hh⟩ := hV.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,hδ,_,h⟩ := tiny_continuous (f:=fun δ => R*(R*δ)+chargeError R 1 δ)
    (by unfold chargeError;fun_prop) (by simp [chargeError]) he
  filter_upwards [o.change_at (I:=Bool × Unit) hr hk hδ,eventually_ge_atTop b] with m hm hm'
  filter_upwards [hm.filter_mono hv,hh _ hδ,(o.span hr).filter_mono hv,
    (o.span (Nat.factorial_pos m)).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv]
    with x hx h₁ h₂ h₃ hn
  let : NeZero (span r.factorial x.modulus) := ⟨h₂.ne'⟩
  let : NeZero (span m.factorial x.modulus) := ⟨h₃.ne'⟩
  intro χ hχ
  have hz := dvd_mul_right (wheel x.level.factorial) x.period
  refine near_moments hb hR hδ h h₁ ?_ ?_
  · rw [←mul_sub]
    exact mask_mass (wheel_mass hz ((wheel_chain hn).trans hz)) hχ.small
  rw [←mul_sub]
  exact mirrored_plain hx hm' hχ.small hχ.period

end
end Linnik2.Finch.Quince

end

/- QuinceCenter -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}

lemma audit_mean (hn : ∀ x, 0 ≤ Ω x) (hc : wsize Ω (z-f) ≤ δ)
    (hd : √(δ*7) ≤ ε) (hg : wsize Ω g ≤ 7)
    (hr : |pair (Y-Ω-Ω*z) g| ≤ ε) :
    pair Ω (f*g) ≤ pair Y g - pair Ω g + 2*ε := by
  have ht := (weighted_cs hn hc hg).trans hd
  rw [mul_sub,pair_sub] at ht
  rw [pair_sub,pair_sub] at hr
  rw [show pair Ω (f*g) = pair (Ω*f) g from by simp only [pair,Pi.mul_apply,mul_assoc] ]
  linarith only [(abs_le.mp ht).1,(abs_le.mp hr).1]

lemma center_upper [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion d f) ε) (hw : Invariant (wheel d) W)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ) (hd : √(δ*7) ≤ ε)
    (hv : pair Ω 1 ≤ 1) (hp : pair Y 1 ≤ pair Ω 1 + ε)
    (hr : |pair (Y-Ω-Ω*z) 1| ≤ ε) :
    pair Ω (motion d f) ≤ 5*ε := by
  have hu : wsize Ω 1 ≤ 7 := by rw [wsize_pair,one_mul];linarith only [hv]
  have ht := audit_mean hn hc hd hu hr
  rw [mul_one] at ht
  have hl := hm.left
  have hh := hm.right
  rw [pair_sub] at hl
  rw [pair_sub,motion_mean hw] at hh
  linarith only [(abs_le.mp hh).2,(abs_le.mp hl).1,hp,ht]

lemma tariff_bound [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion d f) ε) (hw : Invariant (wheel d) W) (hW : ∀ i, 0 ≤ W i)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ)
    (hd : √(δ*7) ≤ ε) (he : ε ≤ 1)
    (hs : wsize W f ≤ 6) (hf : pair Ω (motion d f) ≤ 5*ε)
    (hr : |pair (Y-Ω-Ω*z) (motion d f)| ≤ ε)
    (h : gain Y Ω (motion d f) ≤ R+2*ε) :
    trace W f (tariff d X) ≤ R+8*ε := by
  have ht := hm.sq
  have hu := hm.cross
  rw [pair_sub,←wsize_pair,←wsize_pair] at ht
  rw [pair_sub] at hu
  have hg : wsize Ω (motion d f) ≤ 7 := by
    linarith only [he,(motion_contract hw hW f).trans hs,(abs_le.mp ht).2]
  have hp := audit_mean hn hc hd hg hr
  rw [trace_tariff hw hW]
  unfold gain at h
  linarith only [hp,h,hf,(abs_le.mp ht).2,(abs_le.mp hu).1,(abs_nonneg _).trans hr]

end
end Linnik2.Finch.Quince

end

/- QuinceSettle -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma settle_fee [NeZero w] [NeZero (span q.factorial x.modulus)]
    {u : x.Func} (he : 0 < ε) (he' : ε ≤ 1) (hd : √(δ*7) ≤ ε) (hm : q ≤ x.level)
    (hA : Area q.factorial w (primeField x) (liveWeight x) (fixedWeight q x) u (totalResidue x) δ ε)
    (h₁ : Listens w (primeField x) (liveWeight x) (totalResidue x) 1 ε)
    (h₂ : Listens w (primeField x) (liveWeight x) (totalResidue x) (motion q.factorial u) ε)
    (h₃ : ∀ χ, Sheet q x χ → Moments (χ*liveWeight x) (χ*fixedWeight q x) u
      (motion q.factorial u) ε)
    (h₄ : ∀ ℓ : (ZMod w)ˣ, fee ℓ (primeField x) (liveWeight x) (motion q.factorial u) ≤ 1.29632 + ε)
    (h₅ : Fig.penalty q.factorial u ≤ ε) (hν : 8*ε ≤ ν) :
    Enough w (fixedWeight q x) u (tariff q.factorial x.modulus) 1.29632 ν := by
  refine partial_trace (tariff_level ..) hA.hw hA.hn hA.inv hA.wpos ?_
  intro S
  have hs := arrayPaint_sheet (x:=x) hA.hw hA.hn S
  have hl := live_portion (x:=x) (hA.hw.trans (wheel_chain hm)) S
  have hi := inv_times hs.period hA.inv
  have hp := hA.cap S
  rw [←hl] at hp
  have hb : pair (arrayPaint S*liveWeight x) 1 ≤ 1 := by
    rw [hl]
    have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
    exact (div_le_one ht).mpr (Nat.cast_le.mpr
      (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hn (i) := mul_nonneg (array_nn S i) (hA.opos i)
  have hv := h₃ _ hs
  have hc := center_upper hv hi hn (hA.close S) hd hb hp (h₁ S)
  exact (tariff_bound hv hi (fun i => mul_nonneg (array_nn S i) (hA.wpos i)) hn
    (hA.close S) hd he' (hA.energy S) hc (h₂ S) (fee_set S he.le h₄ h₅)).trans
    (add_le_add le_rfl hν)

end
end Linnik2.Finch.Quince

end

/- QuinceFinal -/
section
namespace Linnik2.Finch.Quince
open Finset Real Filter Apricot GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Fig (act_unit)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma family_motion (hV : Family 𝒱 k V₀)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) :
    Family 𝒱 k (fun x => motion d (V₀ x)) := by
  refine hV.act (U₁:=fun x => variance d x.modulus) (b:=1) ?_ le_rfl
  filter_upwards [(o.span hd).filter_mono hv] with x hx
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (span d x.modulus) := ⟨hx.ne'⟩
  exact ⟨sym_var d x.modulus,fare_var d x.modulus⟩

theorem exact_tariff [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hk' : 16384 < k+1) (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (A₁ j x) (tariff q.factorial x.modulus) 1.29632 ν := by
  let ε := min (ν/8) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  have he' : ε ≤ 1 := min_le_right _ _
  have hn : 8*ε ≤ ν := by linarith only [show ε ≤ ν/8 from min_le_left _ _]
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) he
  have hR := o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends s).eventually (Half.trained ..),Fig.vanishing h hv he] with j hj hc hj' hl
  have hf := of_trained hj' hv
  filter_upwards [hj,hl,masked_moments hv (Nat.succ_pos k) hf he] with q hq hl' hm
  intro w _ hw
  have hp := family_motion hf hv (Nat.factorial_pos q)
  have hh := eventually_all.mpr fun ℓ : (ZMod w)ˣ => family_bound ℓ hw hv hk' hp he
  filter_upwards [area hv hw he hc hq,read_portion hv hR hw (stable_one hv) he,
    read_portion hv hR hw hp.stable he,hm,hh,hl',(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span (Nat.factorial_pos q)).filter_mono hv] with x hA h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let : NeZero (span q.factorial x.modulus) := ⟨h₇.ne'⟩
  exact settle_fee he he' hd h₆ hA h₁ h₂ h₃ h₄ h₅ hn

end
end Linnik2.Finch.Quince

end

/- BluePairs -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

abbrev Slot (l : ℕ) := Fin l × Fin l
def amount (p : Slot l) : ℕ := 2^(p.1.val+1)+2^(p.2.val+1)
def shifts (l : ℕ) : Finset ℕ :=
  ((Icc 1 l).powersetCard 2).image (fun J => ∑ j ∈ J, (2:ℕ)^j)
def orders (l : ℕ) := univ.filter (fun p : Slot l => p.1 < p.2)
def change (i j : ℕ) := (i-j)+(j-i)
def fromThree (i j : ℕ) : Prop := change i j % 3 ≠ 0
def panel (l : ℕ) :=
  ((shifts l).product (shifts l)).filter (fun p => p.1 ≠ p.2 ∧ fromThree p.1 p.2)

lemma code_unique {u v s t : ℕ} (h₁ : u < v) (h₂ : s < t)
    (h : (2:ℕ)^u+2^v = 2^s+2^t) : u = s ∧ v = t := by
  have ha : ∀ {a b c : ℕ}, a < b → b < c → (2:ℕ)^a + 2^b < 2^c := by
    intro a b c hab hbc
    have h₀ : 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) hab
    have h₃ : 2^(b+1) ≤ (2:ℕ)^c := Nat.pow_le_pow_right (by decide) hbc
    rw [pow_succ] at h₃
    omega
  obtain h₃ | rfl | h₃ := lt_trichotomy v t
  · exact False.elim (not_lt_of_ge h.ge ((ha h₁ h₃).trans_le (Nat.le_add_left ..)))
  · have h₄ : StrictMono (fun i : ℕ => (2:ℕ)^i) :=
      fun _ _ e => Nat.pow_lt_pow_right (by decide) e
    exact ⟨h₄.injective (Nat.add_right_cancel h),rfl⟩
  · exact False.elim (not_lt_of_ge h.le ((ha h₂ h₃).trans_le (Nat.le_add_left ..)))

lemma amount_inj : Set.InjOn amount (↑(orders l) : Set (Slot l)) := by
  intro p hp q hq he
  obtain ⟨a,b⟩ := code_unique (Nat.succ_lt_succ (mem_filter.mp hp).2)
    (Nat.succ_lt_succ (mem_filter.mp hq).2) he
  exact Prod.ext (Fin.ext (Nat.succ.inj a)) (Fin.ext (Nat.succ.inj b))

lemma shifts_eq : shifts l = (orders l).image amount := by
  ext t
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    have hx := mem_Icc.mp (hi (by simp : x ∈ ({x,y} : Finset ℕ)))
    have hy := mem_Icc.mp (hi (by simp : y ∈ ({x,y} : Finset ℕ)))
    rw [sum_pair hxy]
    let a : Fin l := ⟨x-1,by omega⟩
    let b : Fin l := ⟨y-1,by omega⟩
    have ha : a.val+1 = x := by simp [a,hx.1]
    have hb : b.val+1 = y := by simp [b,hy.1]
    rcases lt_or_gt_of_ne hxy with h'|h'
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,by change a.val < b.val;omega⟩,
        by simp [amount,ha,hb]⟩
    · exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_univ _,by change b.val < a.val;omega⟩,
        by simp [amount,ha,hb,add_comm]⟩
  intro h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have h₀ : p.1.val < p.2.val := (mem_filter.mp hp).2
  have h₁ : p.1.val+1 ≠ p.2.val+1 := by omega
  refine mem_image.mpr ⟨{p.1.val+1,p.2.val+1},mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [mem_singleton] at ht
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · exact card_eq_two.mpr ⟨_,_,h₁,rfl⟩
  · rw [sum_pair h₁]
    rfl

end
end Linnik2.Blue

end

/- BlueCount -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

lemma upper_pair (g : ℕ → ℝ) :
    (∑ p : Slot l, g (amount p)) =
      2*∑ i ∈ shifts l, g i + ∑ i : Fin l, g (amount (i,i)) := by
  let s := univ.filter (fun p : Slot l => p.2 < p.1)
  let t := univ.filter (fun p : Slot l => p.1 = p.2)
  let F := fun p : Slot l => g (amount p)
  have h₁ : ∑ p ∈ s, F p = ∑ p ∈ orders l, F p := by
    refine sum_bij (fun p _ => Prod.swap p) (fun p hp => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hp).2⟩) (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => ⟨Prod.swap p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩) ?_
    intro p _
    simp [F,amount,add_comm]
  have h₂ : ∑ p ∈ t, F p = ∑ i : Fin l, g (amount (i,i)) := by
    symm
    refine sum_bij (fun i _ => (i,i)) (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.fst h) ?_ (fun _ _ => rfl)
    exact fun p hp => ⟨_,mem_univ p.1,Prod.ext rfl (mem_filter.mp hp).2⟩
  have he : univ = (orders l ∪ s) ∪ t := by
    ext p
    simp [orders,s,t]
    omega
  have ha : Disjoint (orders l) s := by
    exact disjoint_left.mpr fun p hp hp' =>
      (not_lt_of_ge (mem_filter.mp hp).2.le) (mem_filter.mp hp').2
  have hb : Disjoint (orders l ∪ s) t := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have hd : p.1 = p.2 := (mem_filter.mp hp').2
    simp [orders,s,hd] at hp
  change ∑ p, F p = _
  rw [he,sum_union hb,sum_union ha,h₁,h₂,shifts_eq,sum_image amount_inj,two_mul]

def off (f : ℕ → ℝ) (i j : ℕ) := if fromThree i j then f (change i j) else 0
def score (l : ℕ) (f : ℕ → ℝ) := 𝔼 p : Slot l, 𝔼 u : Slot l, off f (amount p) (amount u)
def sides (l : ℕ) (f : ℕ → ℝ) := ∑ p ∈ panel l, f (change p.1 p.2)

lemma sides_eq (l : ℕ) (f : ℕ → ℝ) :
    sides l f = ∑ i ∈ shifts l, ∑ j ∈ shifts l, off f i j := by
  change (∑ p ∈ ((shifts l ×ˢ shifts l).filter fun p => p.1 ≠ p.2 ∧ fromThree p.1 p.2), f (change p.1 p.2)) = _
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [off,hij,fromThree,change]
  simp [off,hij]

lemma score_expand (l : ℕ) (f : ℕ → ℝ) :
    (l:ℝ)^4 * score l f =
      ∑ p : Slot l, ∑ u : Slot l, off f (amount p) (amount u) := by
  have he : (l:ℝ)^4 = (Fintype.card (Slot l):ℝ)*(Fintype.card (Slot l):ℝ) := by
    simp [Slot]
    ring
  rw [he,score,mul_assoc,Fintype.card_mul_expect,mul_sum]
  simp_rw [Fintype.card_mul_expect]

end
end Linnik2.Blue

end

/- BlueDelay -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

lemma off_swap (F : ℕ → ℝ) (i j : ℕ) : off F i j = off F j i := by
  have h : change i j = change j i := add_comm ..
  by_cases e : fromThree i j
  · have e' : fromThree j i := by unfold fromThree at *; rwa [← h]
    simp [off,e,e',h]
  · have e' : ¬ fromThree j i := by unfold fromThree at *; rwa [← h]
    simp [off,e,e']

def fringe (l : ℕ) (F : ℕ → ℝ) (j : ℕ) := ∑ i : Fin l, off F j (amount (i,i))

lemma score_formula (l : ℕ) (F : ℕ → ℝ) :
    (l:ℝ)^4 * score l F =
      4*sides l F + 2*∑ i ∈ shifts l, fringe l F i + ∑ u : Slot l, fringe l F (amount u) := by
  rw [score_expand,upper_pair (l:=l) (fun i => ∑ u : Slot l, off F i (amount u))]
  have h₁ (i : ℕ) : ∑ u : Slot l, off F i (amount u) =
      2*∑ j ∈ shifts l, off F i j + fringe l F i := upper_pair (l:=l) (off F i)
  have h₂ : (∑ i : Fin l, ∑ u : Slot l, off F (amount (i,i)) (amount u)) =
      ∑ u : Slot l, fringe l F (amount u) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => off_swap ..
  rw [h₂,sides_eq]
  simp_rw [h₁,sum_add_distrib,←mul_sum]
  ring

lemma sides_le {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) :
    4*sides l F ≤ (l:ℝ)^4 * score l F := by
  have h (i : ℕ) : 0 ≤ fringe l F i := by
    refine sum_nonneg fun j _ => ?_
    unfold off
    split
    · exact hf _
    exact le_rfl
  rw [score_formula]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun i _ => h i))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => h _))

lemma sides_ge {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) (hu : ∀ n, F n ≤ A) (hA : 0 ≤ A) :
    (l:ℝ)^4 * score l F ≤ 4*sides l F + 2*(l:ℝ)^3*A := by
  have h (i : ℕ) : 0 ≤ fringe l F i := by
    refine sum_nonneg fun j _ => ?_
    unfold off
    split
    · exact hf _
    exact le_rfl
  have he : 2*∑ i ∈ shifts l, fringe l F i ≤ ∑ u : Slot l, fringe l F (amount u) := by
    rw [upper_pair]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => h _)
  have hU : (∑ u : Slot l, fringe l F (amount u)) ≤ (l:ℝ)^3*A := by
    refine le_trans (b:=∑ _ : Slot l, ∑ _ : Fin l, A) ?_ ?_
    · refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
      unfold off
      split
      · exact hu _
      exact hA
    simp [Slot]
    exact le_of_eq (by ring)
  rw [score_formula]
  linarith only [he,hU]

end
end Linnik2.Blue

end

/- BlueRows -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

lemma even_amount (p : Slot l) : Even (amount p) := by
  unfold amount
  rw [pow_succ, pow_succ]
  exact ⟨2^p.1.val + 2^p.2.val,by ring⟩

lemma sides_even {p : ℕ × ℕ} (hp : p ∈ panel l) :
    Even (change p.1 p.2) ∧ 0 < change p.1 p.2 := by
  obtain ⟨hp',hne,_⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp'
  rw [shifts_eq] at h₁ h₂
  obtain ⟨u,_,hu⟩ := mem_image.mp h₁
  obtain ⟨v,_,hv⟩ := mem_image.mp h₂
  obtain ⟨x,hx⟩ := even_amount u
  obtain ⟨y,hy⟩ := even_amount v
  rw [Nat.even_iff,change]
  omega

lemma off_iff : fromThree i j ↔ i % 3 ≠ j % 3 := by unfold fromThree change;omega

def strip (r : ℕ) (hr : r < 2) (p : Slot (l/2)) : Slot l :=
  (⟨2*p.1.val + r,by omega⟩,⟨2*p.2.val+r,by omega⟩)

lemma strip_inj {r : ℕ} (hr : r < 2) :
    Function.Injective (strip (l:=l) r hr) := by
  intro p q h
  simp only [strip,Prod.mk.injEq,Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma strip_congr (t : ℕ) : (2:ℕ)^(2*t+1) % 3 = 2 ∧ (2:ℕ)^(2*t+1+1) % 3 = 1 := by
  have e : (2:ℕ)^(2*t) % 3 = 1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  rw [pow_succ _ (2*t+1),pow_succ, Nat.mul_mod _ 2 3, Nat.mul_mod (_ * _) 2 3]
  simp [e,Nat.mul_mod]

theorem strip_apart (p q : Slot (l/2)) :
    fromThree (amount (strip 0 (by decide) p)) (amount (strip 1 (by decide) q)) := by
  have h₁ := (strip_congr p.1.val).1
  have h₂ := (strip_congr p.2.val).1
  have h₃ := (strip_congr q.1.val).2
  have h₄ := (strip_congr q.2.val).2
  rw [off_iff]
  simp only [amount,strip,add_zero]
  omega

end
end Linnik2.Blue

end

/- BlueBaseline -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

lemma strip_le {r : ℕ} (hr : r < 2) {U : Slot l → ℝ} (h : ∀ p, 0 ≤ U p) :
    (∑ p : Slot (l/2), U (strip r hr p)) ≤ ∑ p, U p := by
  let S := univ.image (strip (l:=l) r hr)
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=U) (fun p _ _ => h p)
  rwa [show S = univ.image (strip (l:=l) r hr) from rfl,sum_image (strip_inj hr).injOn] at hh

lemma floor_mass (hl : 2 ≤ l) :
    (1:ℝ)/81 ≤ score l (fun _ => 1) := by
  have h (i j : ℕ) : 0 ≤ off (fun _ => 1) i j := by unfold off;split <;> norm_num
  have hb : (l:ℝ) ≤ 3*(↑(l/2):ℝ) := by exact_mod_cast (by omega : l ≤ 3*(l/2))
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)^4 by have : 0 < l := (by omega); positivity)
  rw [score_expand]
  calc
    _ ≤ (↑(l/2):ℝ)^4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4
      linarith only [this]
    _ = ∑ _ : Slot (l/2), ∑ _ : Slot (l/2), (1:ℝ) := by simp [Slot]; ring
    _ ≤ ∑ p : Slot (l/2), ∑ u : Slot l,
        off (fun _ => 1) (amount (strip (l:=l) 0 (by decide) p)) (amount u) := by
      refine sum_le_sum fun p _ => ?_
      refine le_trans ?_ (strip_le (l:=l) (r:=1) (by decide) (U:=fun u =>
        off (fun _ => 1) (amount (strip 0 (by decide) p)) (amount u)) (fun u => h _ _))
      exact sum_le_sum fun u _ => by rw [off,ite_eq_left (strip_apart p u)]
    _ ≤ _ := strip_le (l:=l) (r:=0) (by decide) (U:=fun p => ∑ u : Slot l,
        off (fun _ => 1) (amount p) (amount u)) (fun _ => sum_nonneg fun _ _ => h ..)

lemma score_compare {F G : ℕ → ℝ} (hh : ∀ h, 0 < h → Even h → F h ≤ G h) :
    score l F ≤ score l G := by
  refine expect_le_expect fun p _ => expect_le_expect fun u _ => ?_
  by_cases e : fromThree (amount p) (amount u)
  · rw [off,ite_eq_left e,off,ite_eq_left e]
    obtain ⟨a,ha⟩ := even_amount p
    obtain ⟨b,hb⟩ := even_amount u
    unfold fromThree change at e
    apply hh
    · unfold change; omega
    · rw [Nat.even_iff,change];omega
  simp [off,e]

end
end Linnik2.Blue

end

/- BlueRaw -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]

def Λ₁ (p : ℕ) := if p.Prime then log p else 0
def actual (N h : ℕ) := ∑ p ∈ Icc 1 (N-h), Λ₁ p * Λ₁ (p+h)
def corr (f : ZMod X → ℝ) (h : ℕ) := 𝔼 x, f x * f (x+h)
def debt (X : ℕ) := (limit X:ℝ)*(log X)^2

omit [NeZero X] in
lemma weight_le (hp : i ≤ X) : 0 ≤ Λ₁ i ∧ Λ₁ i ≤ log X := by
  unfold Λ₁
  split
  · rename_i hi
    exact ⟨log_natCast_nonneg _,log_le_log (by have := hi.pos; positivity) (by exact_mod_cast hp)⟩
  exact ⟨le_rfl,log_natCast_nonneg X⟩

omit [NeZero X] in
lemma priced {i : ℕ} (hi : i < X) (hl : limit X < i) :
    P X (i:ZMod X) = Λ₁ i := by
  simp [Half.P,Full.prime,ZMod.val_natCast_of_lt hi,Λ₁,hl]

lemma actual_nonneg (N h : ℕ) : 0 ≤ actual N h :=
  sum_nonneg fun _ _ => mul_nonneg (weight_le le_rfl).1 (weight_le le_rfl).1

lemma corr_bound (h : ℕ) (hx : N < X) :
    actual N h ≤ (X:ℝ) * corr (P X) h + debt X := by
  let f (x : ZMod X) := P X x * P X (x+h)
  have hf (x : ZMod X) : 0 ≤ f x := mul_nonneg (P_range x).1 (P_range _).1
  let S := Icc 1 (N-h)
  have small (p : ℕ) (hp : p ∈ S) : p+h < X := by
    rw [show S = _ from rfl,mem_Icc] at hp
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod X) (S : Set ℕ) := by
    intro u hu v hv he
    have hw := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.le_add_right ..) (small _ hu)),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.le_add_right ..) (small _ hv))] at hw
    exact hw
  have sumle : (∑ i ∈ S, f i) ≤ X * corr (P X) h := by
    have h₀ := sum_le_sum_of_subset_of_nonneg (s:=S.image (Nat.cast : ℕ → ZMod X))
      (subset_univ _) (f:=f) (fun _ _ _ => hf _)
    rw [sum_image hinj,← Fintype.card_mul_expect,ZMod.card] at h₀
    exact h₀
  let g (p : ℕ) := if p ≤ limit X then (log X)^2 else 0
  have sumg : ∑ i ∈ S, g i ≤ debt X := by
    have hh : (S.filter (· ≤ limit X)) ⊆ Icc 1 (limit X) := fun i hi =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    unfold g
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => sq_nonneg _)).trans ?_
    simp [debt]
  refine le_trans (b:=∑ p ∈ S, (f p + g p)) (sum_le_sum fun p hp => ?_) ?_
  · have hs := small p hp
    by_cases he : p ≤ limit X
    · rw [show g p = _ from ite_eq_left he]
      refine le_add_of_nonneg_of_le (hf p) ?_
      rw [sq]
      exact mul_le_mul (weight_le (by omega)).2 (weight_le hs.le).2
        (weight_le le_rfl).1 (log_natCast_nonneg _)
    have hn : limit X < p := by omega
    rw [←priced (by omega) hn,←priced hs (by omega)]
    simp [g,he,f]
  rw [sum_add_distrib]
  exact add_le_add sumle sumg

end
end Linnik2.Blue

end

/- BlueBound -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]

theorem debt_small (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, debt X ≤ ε * X := by
  have hh := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 0.25)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Skew.Band.Mean.large,hh.eventually_lt_const
    (show 0 < √ε by positivity)] with X H h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr H.pos
  have ht : log X ≤ √ε * (X:ℝ)^(0.25:ℝ) := (div_lt_iff₀
    (rpow_pos_of_pos hp (0.25:ℝ))).mp h |>.le
  have ha : (limit X:ℝ) ≤ (X:ℝ)^(0.5:ℝ) :=
    (Skew.Band.ceiling_size H.pos H.log (show 0 ≤ (0.4748:ℝ) by norm_num)).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast H.pos) (by norm_num))
  refine (mul_le_mul ha (pow_le_pow_left₀ (log_natCast_nonneg _) ht 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,sq_sqrt he.le,←rpow_mul_natCast hp.le,mul_left_comm,←rpow_add hp,
    show (0.5:ℝ)+0.25*(2:ℕ) = 1 by norm_num,rpow_one]

lemma score_affine (l : ℕ) (F : ℕ → ℝ) :
    score l (fun i => A*F i+C) = A * score l F + C * score l (fun _ => 1) := by
  simp only [score,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  unfold off
  split <;> ring

lemma score_one (hl : 0 < l) : score l (fun _ => 1) ≤ 1 := by
  let : NeZero l := ⟨hl.ne'⟩
  unfold score
  refine expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => ?_
  unfold off
  split <;> norm_num

theorem actual_bound (hx : N < X) (hl : 0 < l) :
    4*sides l (actual N) ≤ (l:ℝ)^4 * ((X:ℝ) * score l (corr (P X)) + debt X) := by
  refine (sides_le (actual_nonneg N)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (score_compare (F:=actual N) (G:=fun h => (X:ℝ) * corr (P X) h + debt X)
    (fun h _ _ => corr_bound h hx)).trans ?_
  rw [score_affine]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by unfold debt;positivity) (score_one hl))

end
end Linnik2.Blue

end

/- BlueEuler -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

def oddpart (U : Finset ℕ) := U.filter (fun p => 2 < p)
def ratio (p : ℕ) := ((p:ℝ)-1)/(p-2)

lemma ratio_ge (hp : 2 < p) : 1 ≤ ratio p := by
  have : (2:ℝ) < p := by exact_mod_cast hp
  exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

lemma single_euler (hp : p.Prime) (h₂ : 2 < p) :
    (p:ℝ)/((p-1:ℕ):ℝ)^2 * goldbachCoprimeCount h p =
      twin p * (if p ∣ h then ratio p else 1) := by
  rw [goldbachCoprimeCount_prime _ _ hp,twin,ite_eq_left (And.intro hp h₂),ratio]
  have ht : (2:ℝ) < p := by exact_mod_cast h₂
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂' : (p:ℝ)-2 ≠ 0 := by linarith
  by_cases hd : p ∣ h
  · rw [ite_eq_left hd,ite_eq_left hd,Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp
    ring
  rw [ite_eq_right hd,ite_eq_right hd,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_sub hp.two_le]
  norm_num
  field_simp
  ring

/-- The calculation of KcDev.SingularWheel.SV_even_euler on arbitrary prime sets. -/
theorem product_euler (hp : ∀ p ∈ U, Nat.Prime p) (h₂ : 2 ∈ U) (hh : Even h) :
    Sq (∏ p ∈ U, p) h =
      2 * (∏ p ∈ oddpart U, twin p) * (∏ p ∈ (oddpart U).filter (· ∣ h), ratio p) := by
  have hu : U.erase 2 = oddpart U := by
    ext p
    rw [mem_erase,oddpart,mem_filter]
    constructor
    · rintro ⟨hne,hs⟩
      have := (hp p hs).two_le
      exact ⟨hs,by omega⟩
    rintro ⟨hs,hg⟩
    exact ⟨hg.ne',hs⟩
  rw [Sq,goldbachCoprimeCount_prod_primes h U hp,totient_prod_primes U hp]
  push_cast
  rw [← prod_pow,← prod_div_distrib,← prod_mul_distrib,
    ←mul_prod_erase U _ h₂,goldbachCoprimeCount_prime _ _ Nat.prime_two,
    ite_eq_left (even_iff_two_dvd.mp hh),hu]
  have hs := prod_congr (s₁:=oddpart U) (s₂:=oddpart U) rfl
    (fun p hp' => single_euler (h:=h) (hp p (mem_filter.mp hp').1) (mem_filter.mp hp').2)
  rw [hs,prod_mul_distrib,←prod_filter]
  norm_num
  ring

end
end Linnik2.Blue

end
