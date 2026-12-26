import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U18
import Conjectures.Goldbach.AnalyticLargeSieve
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger019 for the common LinnikFiveUnconditional environment.

/- FabricMask -/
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

variable {i : ℕ} {p₀ : Setting}

def MaskCredit (n d K j T : ℕ) (v : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ a : Option (Fin j) → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : Option (Fin j) → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (ZMod X) 1, Invariant T χ →
    |𝔼 x, v x * (χ x * ∏ i, strideTest X d K (a i) (u i) x)| ≤ ε

lemma MaskCredit.sample [NeZero X] (hh : 0 < h) (ht : 0 < t) (hn : h ≤ n) (htn : t ≤ n)
    (hc : MaskCredit n d K j (wheel (max T₀.index q).factorial) v (ε/T₀.radius))
    (hf : ProbeShape X d h K T₀ f) (hg : Stacked (Fin j) d t K q 1 g)
    (a b : ZMod X) :
    |𝔼 x, v x * (f (x+a)*g (x+b))| ≤ ε := by
  obtain ⟨u,hu,χ,hχ,hi,hf⟩ := hf.slide a
  obtain ⟨u',hu',ψ,hψ,hi',hg⟩ := hg.move b
  let z (i : Option (Fin j)) := i.elim u u'
  have hl (i : Option (Fin j)) (x : ZMod X) : |z i x| ≤ 1 := by
    cases i;exact cube.mp hu _;exact hu' _ _
  have hp := hc (route _ h t) (fun i => by cases i;exact hh;exact ht)
    (fun i => by cases i;exact hn;exact htn) z hl (χ*ψ)
    (by simpa only [one_mul] using cube_mult hχ hψ)
    (inv_times (inv_widen (wheel_chain (le_max_left ..)) hi)
      (inv_widen (wheel_chain (le_max_right ..)) hi'))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hp T₀.pos.le).trans_eq
    (mul_div_cancel₀ _ T₀.pos.ne'))
  rw [←abs_of_pos T₀.pos,←abs_mul,mul_expect]
  refine congrArg abs (expect_congr rfl ?_)
  intro x _
  rw [hf,show g (x+b) = _ from congrFun hg x]
  simp only [Pi.mul_apply,Fintype.prod_option,weave,z,route,Option.elim_none,Option.elim_some]
  change v x * (T₀.radius * (χ x * _) * (ψ x * (∏ i, strideTest X d K t (u' i) x))) = _
  ring


end
end Linnik2.Cubes.Full.Half

end

/- FabricSwitch -/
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

variable {i : ℕ} {p₀ : Setting}

theorem Run.joint_local (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < t) (hK : 0 < K) (b j q : ℕ) (T₀ : Envelope) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in o.models,
    JointTest d h b t K j q T₀ (ownBase x - localBase m x) ε := by
  filter_upwards [masked_change (I:=Option (Fin j)) hd hK (div_pos he T₀.pos)
    (wheel_pos (Nat.factorial_pos (max T₀.index q))),eventually_ge_atTop h,
    eventually_ge_atTop t] with m hm h₁ h₂
  refine o.on_ring (P₀:=fun n X [_] => JointTest d h b t K j q T₀
    (wheelRaw n X-wheelRaw m X) ε) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  filter_upwards [hm n hn,(span_grows hd).eventually_ge_atTop 1] with X hX hx
  let : NeZero (Skew.Band.Mean.span d X) := ⟨by omega⟩
  intro _ hW f hf g hg
  have hc : MaskCredit m d K j (wheel (max T₀.index q).factorial)
      (wheelRaw n X-wheelRaw m X) (ε/T₀.radius) := hX hW
  rw [joint,expect_comm]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ =>
    hc.sample hh ht h₁ h₂ hf hg _ _)

lemma joint_sub [NeZero X] (p r f g : ZMod X → ℝ) (a b : J → ZMod X) :
    joint (p-r) a b f g = joint p a b f g - joint r a b f g := by
  simp only [joint,Pi.sub_apply,sub_mul,expect_sub_distrib]

lemma JointTest.chain [NeZero X] {w : ZMod X → ℝ}
    (hv : JointTest d h b t K j q T₀ (v-χ) (ε/2))
    (hw : JointTest d h b t K j q T₀ (χ-w) (ε/2))
    (hf : ProbeShape X d h K T₀ f) (hg : Built q d t K j g A) :
    |joint v (ray _ d h) (ray _ d b) f g -
      joint w (ray _ d h) (ray _ d b) f g| ≤ A*ε := by
  rw [←joint_sub,Coupling.move]
  apply hg.pair_bound
  intro u hu
  have hn := hv _ hf _ hu
  have hm := hw _ hf _ hu
  rw [joint_sub] at hn hm
  rw [←Coupling.move,joint_sub]
  exact (abs_sub_le ..).trans ((add_le_add hn hm).trans_eq (add_halves ε))


end
end Linnik2.Cubes.Full.Half

end

/- FabricPrice -/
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

variable {i : ℕ} {p₀ : Setting}

structure Backing (p₀ : Setting) (i : ℕ) : Prop where
  low : p₀.first ≤ i
  tight : p₀.rate i ≤ 0.01
  serves : Serves (Option Unit) (p₀.narrow i)

lemma choose_backing : ∃ p₀ i, Backing p₀ i := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨i,⟨h,h'⟩,_,h₁⟩ := (p.affordable.and (p.arbitrary (Option Unit))).exists
  exact ⟨p,i,h,h',h₁⟩

lemma Backing.supports (hi : Backing p₀ i) (o : Run s (k+1) l η) :
    ∀ᶠ x in o.models, ∀ z, 0 ≤ narrowAt p₀ i x z ∧
      classPrime l x z ≤ (w.totient:ℝ)*(4.001*Setting.fee i)*narrowAt p₀ i x z := by
  refine o.sitewise (P:=fun n N [_] => ∀ z, 0 ≤ p₀.narrow i n N z ∧
    P (wheel n.factorial*N) z * color l z ≤ (w.totient:ℝ)*(4.001*Setting.fee i)*p₀.narrow i n N z) ?_
  filter_upwards [hi.serves.nn] with n hn
  filter_upwards [hn,p₀.prime_dom n,p₀.wide_le hi.low n] with N hN hp hw
  intro _ z
  refine ⟨hN _,?_⟩
  rw [mul_comm (P _ z),mul_assoc,mul_assoc]
  exact mul_le_mul (color_le l _) ((hp _).trans
    (mul_le_mul_of_nonneg_left (hw _) (by norm_num))) (P_range _).1 (Nat.cast_nonneg _)

lemma Backing.marginals (hi : Backing p₀ i) (o : Run s (k+1) l η)
    (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ᶠ x in o.models,
    marginal d h r (narrowAt p₀ i x) ≤ C ∧ marginal d h r (localBase q x) ≤ C := by
  obtain ⟨A,hA,h₁⟩ := Setting.jet_moment hi.low hi.tight hd hh hr
  obtain ⟨D,_,h₂⟩ := o.marginals hd hh hr
  refine ⟨max A D, lt_of_lt_of_le hA (le_max_left _ _),fun q => ?_⟩
  filter_upwards [o.sitewise (P:=fun n N [_] =>
    marginal d h r (p₀.narrow i n N) ≤ A) (Eventually.of_forall h₁),h₂ q] with x hx hy
  exact ⟨hx.trans (le_max_left _ _),hy.2.trans (le_max_right _ _)⟩

lemma Backing.prices (hi : Backing p₀ i) (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, ∀ᶠ x in o.models, ∀ f : x.Func, (𝔼 z, f z ^ 8) ≤ ε →
    sideCost d h t (narrowAt p₀ i x) f ≤ A^8 ∧ sideCost d h t (localBase q x) f ≤ A^8 := by
  obtain ⟨B,hB,h₁⟩ := hi.marginals o hd hh (by decide : 2 ≤ 8)
  obtain ⟨D,hD,h₂⟩ := hi.marginals o hd ht (by decide : 3 ≤ 8)
  refine ⟨1+B*ε*D^2,by positivity,fun q => ?_⟩
  filter_upwards [hi.supports o,h₁ q,h₂ q] with x hx hy hz
  intro f hf
  exact ⟨sideCost_le (fun z => (hx z).1) hB hD he hy.1 hz.1 hf,
    sideCost_le (raw_nn q _) hB hD he hy.2 hz.2 hf⟩


end
end Linnik2.Cubes.Full.Half

end

/- FabricTransfer -/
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

variable {i : ℕ} {p₀ : Setting}
theorem Backing.transfer (hi : Backing p₀ i) (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (hY : DeepShape o d h Y) (hm : HasMoment o Y 8) (hZ : Fabric o d t Y')
    (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models,
      |jointAt d h b (narrowAt p₀ i) Y Y' x - jointAt d h b (localBase q) Y Y' x| ≤ ε := by
  obtain ⟨L,hL,h₀⟩ := hm
  obtain ⟨A,hA,h₁⟩ := hi.prices o hd hh hb hL
  let δ := (ε/8)/A
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨j,hj,hj'⟩ := hZ (δ^2) (by positivity)
  let : NeZero j := ⟨hj.ne'⟩
  obtain ⟨K,hK⟩ := exists_gt (depthBill j)
  obtain ⟨r,U,hT₁⟩ := hj' K
  have hU : 0 < |U|+1 := by positivity
  obtain ⟨D,hD,h₂⟩ := hi.prices o hd hb hh (pow_pos hU 8)
  let κ := (ε/8)/D
  have hκ : 0 < κ := by unfold κ;positivity
  obtain ⟨T₀,hT₀⟩ := hY.close K (κ^2) (by positivity)
  let e := ε/2/(|U|+1)
  have he' : 0 < e := div_pos (half_pos he) hU
  have he'' := half_pos he'
  have hjoint := o.joint_own hi.serves hd hh hb ht hK r T₀ he''
  filter_upwards [o.joint_local hd hh ht ((Nat.zero_le _).trans_lt hK) b j r T₀ he''] with q hq
  filter_upwards [h₀,h₁ q,h₂ q,hT₀,hT₁,hq,hi.supports o,o.span hd,hjoint]
    with x hm h₁ h₂ hf hg hc hp hs hj'
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  obtain ⟨hf₁,hf₂⟩ := h₁ _ hm
  have ht₁ : U ≤ |U|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hg₁,hg₂⟩ := h₂ g (expect_le univ_nonempty fun z _ => by
    rw [←Even.pow_abs (show Even 8 by decide)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((cube.mp hg.cap z).trans ht₁) _)
  have h' := (hj'.chain hc hf hg).trans ((mul_le_mul_of_nonneg_right ht₁ he'.le).trans_eq
    (mul_div_cancel₀ _ hU.ne'))
  refine (Coupling.transfer (f:=Y x) ⟨fun z => (hp z).1,hf₁,hg₁⟩
    ⟨raw_nn q _,hf₂,hg₂⟩ hA.le hD.le hδ.le hκ.le hf' hg' h').trans_eq ?_
  unfold δ κ
  rw [mul_div_cancel₀ _ hA.ne',mul_div_cancel₀ _ hD.ne']
  ring


end
end Linnik2.Cubes.Full.Half

end

/- FabricTaper -/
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

variable {i : ℕ} {p₀ : Setting}

abbrev Curtains := ℕ → FieldAt

structure Taper (Y : Curtains) : Prop where
  range : ∀ n x z, 0 ≤ Y n x z ∧ Y n x z ≤ 1
  mono : ∀ n m, n ≤ m → ∀ x z, Y m x z ≤ Y n x z

def Thin (o : Run s m l η) (f : ℕ → Sample → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ x in o.models, |f j x| ≤ ε

variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

lemma thin_of_drop (o : Run s (k+1) l η)
    (hs : ∀ j x, 0 ≤ S j x ∧ S j x ≤ 1)
    (hv : ∀ᶠ x in o.models, ∀ j, 0 ≤ V₀ j x ∧ ∀ m, j ≤ m → V₀ m x ≤ V₀ j x)
    (hd : 0 < δ)
    (h : ∀ j, ∃ m, j ≤ m ∧ ∀ᶠ x in o.models, ε < V₀ j x → δ ≤ S j x - S m x) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x in o.models, |V₀ j x| ≤ ε := by
  have h₀ (n : ℕ) : ∀ j, ∃ m, j ≤ m ∧ ∀ᶠ x in o.models, ε < V₀ m x → n*δ ≤ S j x := by
    induction n with
    | zero =>
      intro j
      exact ⟨j,le_rfl,Eventually.of_forall fun x _ => by simpa using (hs j x).1⟩
    | succ n ih =>
      intro j
      obtain ⟨r,hr,hr'⟩ := h j
      obtain ⟨m,hm,hm'⟩ := ih r
      refine ⟨m,hr.trans hm,?_⟩
      filter_upwards [hr',hm',hv] with x hx hy hz
      intro h'
      have h₁ := hx (h'.trans_le ((hz j).2 m (hr.trans hm)))
      push_cast
      linarith only [h₁,hy h']
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,_,hm⟩ := h₀ n 0
  filter_upwards [eventually_ge_atTop m] with j hj
  filter_upwards [hv,hm] with x hx hy
  rw [abs_of_nonneg (hx j).1]
  by_contra! h'
  have h'₁ := hy (h'.trans_le ((hx m).2 j hj))
  exact ((div_lt_iff₀ hd).mp hn).not_ge (h'₁.trans (hs 0 x).2)



end
end Linnik2.Cubes.Full.Half

end

/- FabricDrop -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

lemma Thin.below (h : Thin o V₀)
    (hs : ∀ᶠ j : ℕ in atTop, ∀ᶠ x in o.models, 0 ≤ S j x ∧ S j x ≤ R*V₀ j x) :
    Thin o S := by
  intro ε he
  filter_upwards [h _ (div_pos he (show 0 < |R|+1 by positivity)),hs] with j hj hb
  filter_upwards [hj,hb] with x hx hy
  rw [abs_of_nonneg hy.1]
  refine hy.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity)).mp hx)

lemma Taper.avg (ht : Taper Y₃) (j : ℕ) (x : Sample) :
    0 ≤ (𝔼 z, Y₃ j x z) ∧ (𝔼 z, Y₃ j x z) ≤ 1 :=
  ⟨expect_nonneg fun z _ => (ht.range j x z).1,
    expect_le univ_nonempty fun z _ => (ht.range j x z).2⟩

lemma Taper.drop (ht : Taper Y₃) (hj : j ≤ m) (x : Sample) :
    Model.size (Y₃ j x-Y₃ m x) ≤ (𝔼 z, Y₃ j x z) - (𝔼 z, Y₃ m x z) := by
  rw [←expect_sub_distrib]
  refine expect_le_expect fun z _ => ?_
  have hv := sub_nonneg.mpr (ht.mono _ _ hj x z)
  rw [Pi.sub_apply,sq]
  exact mul_le_of_le_one_right hv ((sub_le_self _ (ht.range m x z).1).trans (ht.range j x z).2)

lemma Taper.control (ht : Taper Y₃) {x : Sample} (hp : ∀ z, 0 ≤ Y' x z)
    (hf : ∀ z, 0 ≤ Y x z) (d h b j : ℕ) :
    0 ≤ jointAt d h b Y' Y (Y₃ j) x ∧
    ∀ m, j ≤ m → jointAt d h b Y' Y (Y₃ m) x ≤ jointAt d h b Y' Y (Y₃ j) x := by
  refine ⟨joint_pos hp hf (fun z => (ht.range j x z).1) _ _,?_⟩
  intro m hm
  exact expect_le_expect fun z _ => expect_le_expect fun _ _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.mono _ _ hm x _) (hf _)) (hp _)


end
end Linnik2.Cubes.Full.Half

end

/- FabricWheel -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

def constant : FieldAt := fun _ => 1

lemma Thin.local (hf : Thin o (fun n => jointAt d h b constant Y (Y₃ n)))
    (ht : Taper Y₃) (hy : ∀ x z, 0 ≤ Y x z) (q : ℕ) :
    Thin o (fun n => jointAt d h b (localBase q) Y (Y₃ n)) := by
  refine hf.below (R:=residueMass q.factorial) (Eventually.of_forall fun n =>
    Eventually.of_forall fun x => ⟨(ht.control (Y':=localBase q) (x:=x)
      (raw_nn _ _) (hy x) _ _ _ _).1,?_⟩)
  have hw (z : x.Space) : localBase q x z ≤ residueMass q.factorial :=
    (le_abs_self _).trans (cube.mp (raw_cap q _) z)
  exact dominate _ _ (fun z => by simpa only [constant,Pi.one_apply,mul_one] using hw z)
    (hy x) (fun z => (ht.range n x z).1)

lemma Taper.joint_delta (ht : Taper Y₃) (hj : j ≤ m) (x : Sample)
    (ha : 0 ≤ A) (he : 0 ≤ ε) (hp : ∀ z, 0 ≤ Y' x z)
    (hc : sideCost d h b (Y' x) (Y x) ≤ A^8)
    (hu : (𝔼 z, Y₃ j x z) - (𝔼 z, Y₃ m x z) ≤ ε^2) :
    jointAt d h b Y' Y (Y₃ j) x - jointAt d h b Y' Y (Y₃ m) x ≤ A*ε := by
  have hh := joint_small hp ha he hc ((ht.drop hj x).trans hu)
  simpa only [jointAt,joint,Pi.sub_apply,mul_sub,expect_sub_distrib] using le_of_abs_le hh


end
end Linnik2.Cubes.Full.Half

end

/- FabricPass -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}
theorem Backing.pass (hi : Backing p₀ i) (hd : 0 < d) (hh : 0 < h)
    (hb : 0 < b) (ht : 0 < t)
    (hY : Profile o d h Y) (hZ : Taper Y₃) (hz : ∀ n, Fabric o d t (Y₃ n))
    (hf : Thin o (fun n => jointAt d h b constant Y (Y₃ n))) :
    Thin o (fun n => jointAt d h b (narrowAt p₀ i) Y (Y₃ n)) := by
  obtain ⟨L,hL,h₀⟩ := hY.eighth
  obtain ⟨A,hA,h₁⟩ := hi.prices o hd hh hb hL
  intro ε he
  let δ := ε/3/A
  have hδ : 0 < δ := by unfold δ;positivity
  have he' : 0 < ε/3 := by positivity
  refine thin_of_drop o hZ.avg ?_ (pow_pos hδ 2) ?_
  · filter_upwards [hi.supports o] with x hx
    exact hZ.control (Y':=narrowAt p₀ i) (x:=x) (fun z => (hx z).1) (hY.pos x) _ _ _
  intro j
  obtain ⟨q,hq⟩ := (hi.transfer hd hh hb ht (hY.smooth.deep hd) hY.eighth (hz j) he').exists
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop j).and ((hf.local hZ hY.pos q) _ he')).exists
  refine ⟨m,hm,?_⟩
  filter_upwards [h₀,h₁ q,hq,hm'] with x hx hy hc hv
  intro h
  by_contra! hd'
  have ht' := hZ.joint_delta hm x hA.le hδ.le (Y':=localBase q) (raw_nn q _)
    (hy _ hx).2 hd'.le
  rw [show A*δ=ε/3 from mul_div_cancel₀ _ hA.ne'] at ht'
  linarith only [le_of_abs_le hc,le_of_abs_le hv,h,ht']


end
end Linnik2.Cubes.Full.Half

end

/- FabricEndpoint -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

lemma Taper.gate (ht : Taper Y₃) (hY : Profile o d h Y)
    (hd : 0 < d) (hθ : 0 < θ) (hl : θ ≤ 1) (b : ℕ) :
    ∀ᶠ x in o.models, ∀ j,
      θ*overlap (rawPrime d b l) (Y₃ j) x ≤
       θ^2/2 + jointAt d h b (classPrime l) Y (Y₃ j) x := by
  filter_upwards [hY.gate θ hθ.le hl _ (show 0 < θ^2/4 by positivity),o.span hd] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  intro j
  have h₀ := barrier (ray x.modulus d h) (ray x.modulus d b)
    (classPrime_pos l x) (hY.pos x) (fun z => (ht.range j x z).1) θ
  rw [pair_adj,pair_symm] at h₀
  apply h₀.trans
  refine add_le_add ?_ le_rfl
  have h₁ := Fusion.gate_mean hθ.le hx
  change pair (shift (-(ray _ d h)) (classPrime l x)) _ ≤ _ at h₁
  rw [←Coupling.marginal] at h₁
  refine le_trans ?_ (h₁.trans_eq (by ring))
  refine expect_le_expect fun z _ => expect_le_expect fun r _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Fusion.gate_nn hθ.le _) (ht.range j x _).2)
    (classPrime_pos _ _ _)

theorem Taper.endpoint (ht : Taper Y₃) (hY : Profile o d h Y) (hd : 0 < d)
    (hf : Thin o (fun n => jointAt d h b (classPrime l) Y (Y₃ n))) :
    Thin o (fun j => overlap (rawPrime d b l) (Y₃ j)) := by
  intro ε he
  let θ := min ε 1
  have hθ : 0 < θ := lt_min he zero_lt_one
  filter_upwards [hf _ (show 0 < θ^2/2 by positivity)] with j hj
  filter_upwards [hj,ht.gate hY hd hθ (min_le_right _ _) b] with x hx hy
  have hz : 0 ≤ overlap (rawPrime d b l) (Y₃ j) x := expect_nonneg fun z _ =>
    mul_nonneg (primeRay_pos ..) (ht.range j x z).1
  rw [abs_of_nonneg hz]
  apply le_trans _ (min_le_left ε 1)
  exact le_of_mul_le_mul_left ((hy j).trans ((add_le_add le_rfl (le_of_abs_le hx)).trans_eq
    (by rw [add_halves, sq]))) hθ


end
end Linnik2.Cubes.Full.Half

end

/- FabricSpread -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

theorem Profile.spread (hY : Profile o d h Y) (hB : Profile o d b Y')
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (hZ : Taper Y₃) (hz : ∀ n, Fabric o d t (Y₃ n))
    (hf : Thin o (fun n => jointAt d h b constant Y (Y₃ n))) :
    Thin o (fun j => overlap Y' (Y₃ j)) := by
  obtain ⟨p,i,hi⟩ := choose_backing
  have hc : Thin o (fun n => jointAt d h b (classPrime l) Y (Y₃ n)) := by
    refine (hi.pass hd hh hb ht hY hZ hz hf).below
      (R:=(w.totient:ℝ)*(4.001*Setting.fee i)) (Eventually.of_forall fun n => ?_)
    filter_upwards [hi.supports o] with x hx
    exact ⟨joint_pos (classPrime_pos l x) (hY.pos x) (fun z => (hZ.range n x z).1) _ _,
      dominate _ _ (fun z => (hx z).2) (hY.pos x) (fun z => (hZ.range n x z).1)⟩
  intro ε he
  filter_upwards [hZ.endpoint hY hd hc _ (half_pos he)] with j hj
  filter_upwards [hj,hB.on_fabric hd hb ht (hz j) _ (half_pos he)] with x hx hy
  rw [pair_sub] at hy
  have h := abs_sub_le (pair (Y' x) (Y₃ j x)) (pair (rawPrime d b l x) (Y₃ j x)) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h
  exact h.trans ((add_le_add hy hx).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- FabricGate -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

abbrev backward (d t : ℕ) (Y : FieldAt) : FieldAt := fun x =>
  shift (-(ray x.modulus d t)) (Y x)

lemma fabric_gate (hd : 0 < d) (ht : 0 < t) (hy : HasMoment o Y 4) :
    Fabric o d t (fun x => Fusion.gate 1 ∘ backward d t Y x) := by
  obtain ⟨D,hD,hd'⟩ := hy
  intro ε he
  let L := Real.sqrt (D/(ε/4))
  have hL : 0 < L := by unfold L;positivity
  have hc : D/L^2 ≤ ε/4 := by
    rw [show L^2 = D/(ε/4) from Real.sq_sqrt (by positivity),div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hD.ne']
  have h₀ := stable_continuous hd ht hL
    (show Continuous (Fusion.gate 1) by unfold Fusion.gate;fun_prop)
  obtain ⟨j,hj,h₁⟩ := ((eventually_gt_atTop 0).and
    (h₀ _ (show 0 < ε/4 by positivity))).exists
  refine ⟨j,hj,fun K => ?_⟩
  obtain ⟨A,hA⟩ := h₁ K
  obtain ⟨q,hq⟩ := hA.exists
  refine ⟨q,A,?_⟩
  filter_upwards [hd',o.span hd,o.tends.eventually_ge_atTop q,o.space_tends.eventually hq]
    with x hx hs hn hX
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have hw : wheel q.factorial ∣ x.modulus :=
    (wheel_chain hn).trans (dvd_mul_right _ _)
  obtain ⟨f,hf,hl⟩ := bounded_near hL hx
  obtain ⟨g,hg,he'⟩ := hX hw 0 (cube.mpr fun _ => by simp) (fun _ _ => rfl)
    1 (cube.mpr fun _ => by simp) (fun _ _ => rfl) f hf
  let a := -(ray x.modulus d t)
  have ha := (shift_short a _).trans (hl.trans hc)
  rw [map_sub] at ha
  have h₂ := (gate_lip 1 _ _).trans ha
  have h₃ : Model.size (Fusion.gate 1 ∘ shift a f - g) ≤ ε/4 := by
    refine le_trans (b:=wsize (ridge q x.modulus d t) (Fusion.gate 1 ∘ shift a f - g))
      (expect_le_expect fun z _ => le_mul_of_one_le_left (sq_nonneg _) (ridge_pos ..)) ?_
    simpa only [wsize,Pi.sub_apply,Pattern,Pi.zero_apply,Pi.one_apply,one_mul,zero_add,
      comp_apply] using he'
  refine ⟨_,hg,(size_break _ (Fusion.gate 1 ∘ shift a f) _).trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two)
    (mul_le_mul_of_nonneg_left h₃ zero_le_two)).trans_eq (by ring)



end
end Linnik2.Cubes.Full.Half

end

/- FabricShadow -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

def shadow (Y : FieldAt) : Curtains := fun n x =>
  Fusion.gate 1 ∘ (((n:ℝ)+1) • Y x)

lemma Taper.shadow (hy : ∀ x z, 0 ≤ Y x z) : Taper (Half.shadow Y) where
  range _ _ _ := ⟨Fusion.gate_nn zero_le_one _, min_le_left ..⟩
  mono n m h x z := by
    simp only [Half.shadow,comp_apply,Pi.smul_apply,smul_eq_mul,Fusion.gate]
    exact min_le_min_left _ (max_le_max (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) _) (hy x z)) _) le_rfl)

lemma HasMoment.times (hY : HasMoment o Y r) (hA : 0 < A) :
    HasMoment o (fun x => A • Y x) r := by
  obtain ⟨D,hD,hd⟩ := hY
  refine ⟨A^r*D,by positivity,?_⟩
  filter_upwards [hd] with x hx
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_expect]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

lemma fabric_shadow (hd : 0 < d) (ht : 0 < t) (hy : HasMoment o Y 4) (n : ℕ) :
    Fabric o d t (shadow (backward d t Y) n) := by
  unfold shadow backward
  simpa only [backward,map_smul] using
    fabric_gate hd ht (hy.times (show 0 < (n:ℝ)+1 by positivity))

lemma thin_shadow (o : Run s (k+1) l η) (hy : ∀ x z, 0 ≤ Y x z) :
    Thin o (fun n => overlap Y (shadow Y n)) := by
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h : 1 ≤ ((n:ℝ)+1)*ε :=
    (div_le_iff₀ he).mp ((hm.le.trans (Nat.cast_le.mpr hn)).trans
      (le_add_of_nonneg_right zero_le_one))
  refine Eventually.of_forall fun x => ?_
  rw [abs_of_nonneg (Fusion.pair_nn _ _ (hy x) (fun z => (Taper.shadow hy |>.range n x z).1))]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=x.Space)) ε]
  apply expect_le_expect
  intro z _
  simp only [shadow,comp_apply,Pi.smul_apply,smul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  rw [← mul_assoc]
  exact (Fusion.gate_quarter zero_le_one _).trans ((by norm_num : (1:ℝ)^2/4 ≤ 1).trans h)



end
end Linnik2.Cubes.Full.Half

end

/- FabricPropagate -/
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

variable {i : ℕ} {p₀ : Setting}
variable {S V₀ : ℕ → Sample → ℝ} {Y₃ : Curtains}

lemma backward_pos (d t : ℕ) (hy : ∀ x z, 0 ≤ Y x z) (x : Sample) (z : x.Space) :
    0 ≤ backward d t Y x z :=
  expect_nonneg fun _ _ => hy x _

/-- Support of a simultaneous displacement lies in that of the independent displacements. -/
theorem Profile.propagate (hY : Profile o d h Y) (hB : Profile o d (h+t) Y')
    (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) :
    Thin o (fun n => overlap Y' (shadow (backward d t Y) n)) := by
  have h := backward_pos d t hY.pos
  apply hY.spread hB hd hh (by omega) ht (Taper.shadow h)
    (fabric_shadow hd ht (hY.moment (by decide)))
  intro ε he
  filter_upwards [thin_shadow o h _ he] with m hm
  filter_upwards [hm] with x hx
  rw [jointAt,constant,flat,ray_diff,pair_adj,pair_symm]
  exact hx

theorem Profile.below (hY : Profile o d h Y) (hB : Profile o d (h+t) Y')
    (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in o.models,
      (𝔼 z, if backward d t Y x z ≤ δ then Y' x z else 0) ≤ ε := by
  obtain ⟨n,hn⟩ := (hY.propagate hB hd hh ht _ (half_pos he)).exists
  have hp : 0 < (n:ℝ)+1 := by positivity
  refine ⟨(1/2)/((n:ℝ)+1),by positivity,?_⟩
  filter_upwards [hn] with x hx
  apply le_trans _ (show 2*overlap Y' (shadow (backward d t Y) n) x ≤ ε from
    by linarith only [le_of_abs_le hx])
  rw [overlap,Model.pair,mul_expect]
  apply expect_le_expect
  intro z _
  split
  next hz =>
    have h₁ : 1/2 ≤ shadow (backward d t Y) n x z := by
      simp only [shadow,comp_apply,Pi.smul_apply,smul_eq_mul,Fusion.gate]
      exact le_min (by norm_num) (le_max_of_le_left (by
        linarith only [(le_div_iff₀ hp).mp hz]))
    linarith only [mul_le_mul_of_nonneg_left h₁ (hB.pos x z)]
  next =>
    exact mul_nonneg zero_le_two (mul_nonneg (hB.pos x z) (Fusion.gate_nn zero_le_one _))



end
end Linnik2.Cubes.Full.Half

end

/- RibbonFirst -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G] [Fintype G]
variable (a : I → G) (b : J → G) (e h g : G → ℝ)

def data (z : G) (i : I) (j : J) := e (z-a i-b j)

def bilinear := 𝔼 x, (e x * (Model.shift a h x) * (Model.shift b g x))

def cut := 𝔼 z, 𝔼 j, (𝔼 i, g (z-a i)*data a b e z i j)^2

theorem parent :
    bilinear a b e h g =
    𝔼 z, 𝔼 j, h (z-b j) * 𝔼 i, g (z-a i)*data a b e z i j := by
  unfold bilinear Model.shift
  simp only [LinearMap.coe_mk,AddHom.coe_mk,mul_expect,expect_mul]
  rw [expect_comm,expect_comm (M := ℝ) (s := univ (α:=G)) (t := univ (α:=J))]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm,expect_comm (s:=univ (α:=G))]
  refine expect_congr rfl fun i _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (a i+b j)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight,data]
  rw [show x+(a i+b j)-b j=x+a i by abel,show x+(a i+b j)-a i=x+b j by abel]
  rw [add_sub_cancel_right]
  ring

theorem cs_pair {K L : Type*} [Fintype K] [Fintype L] (u v : K → L → ℝ) :
    (𝔼 x, 𝔼 i, u x i*v x i)^2 ≤ (𝔼 x, 𝔼 i, (u x i)^2)*(𝔼 x, 𝔼 i, (v x i)^2) := by
  have c := expect_mul_sq_le_sq_mul_sq univ
    (fun x : K × L => u x.1 x.2) (fun x => v x.1 x.2)
  rw [←univ_product_univ,expect_product,expect_product,expect_product] at c
  exact c

theorem translated (u : G → ℝ) (t : G) :
    (𝔼 x, u (x-t)) = 𝔼 x, u x :=
  Fintype.expect_equiv (Equiv.subRight t) _ _ (fun _ => rfl)

variable [Nonempty J]
theorem first :
    (bilinear a b e h g)^2 ≤ (𝔼 x, (h x)^2) * cut a b e g := by
  rw [parent]
  refine le_trans (cs_pair (fun z j => h (z-b j))
    (fun z j => 𝔼 i, g (z-a i)*data a b e z i j)) ?_
  have hh : (𝔼 z, 𝔼 j, h (z-b j)^2) = 𝔼 x, h x ^2 := by
    rw [expect_comm]
    simp_rw [translated (fun x => h x^2)]
    exact expect_const univ_nonempty _
  rw [hh]
  exact le_rfl


end
end Linnik2.Ribbon

end

/- RibbonFourth -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G] [Fintype G]
variable (a : I → G) (b : J → G) (e h g : G → ℝ)

def edge (z : G) (i j : I) := 𝔼 t, data a b e z i t * data a b e z j t
def volume := 𝔼 z, 𝔼 i, 𝔼 j, (edge a b e z i j)^2

theorem children :
    cut a b e g =
      𝔼 z, 𝔼 i, 𝔼 j, g (z-a i)*g (z-a j) * edge a b e z i j := by
  refine expect_congr rfl fun z _ => ?_
  simp_rw [Model.sq_exp]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  rw [edge,mul_expect]
  exact expect_congr rfl fun t _ => by ring

theorem inputs [Nonempty I] :
    (𝔼 z, 𝔼 i, 𝔼 j, (g (z-a i)*g (z-a j))^2) ≤ 𝔼 z, g z^4 := by
  rw [expect_comm]
  refine le_trans ?_ (expect_const (univ_nonempty (α:=I)) _).le
  refine expect_le_expect fun i _ => ?_
  rw [expect_comm]
  refine le_trans ?_ (expect_const (univ_nonempty (α:=I)) _).le
  refine expect_le_expect fun j _ => ?_
  have h₁ := translated (fun x => g x ^4) (a i)
  have h₂ := translated (fun x => g x ^4) (a j)
  calc
    _ ≤ 𝔼 z, (g (z-a i)^4 + g (z-a j)^4) * (1/2:ℝ) :=
      expect_le_expect fun z _ => by nlinarith [sq_nonneg (g (z-a i)^2-g (z-a j)^2)]
    _ = _ := by rw [←expect_mul,expect_add_distrib,h₁,h₂]; ring

variable [Nonempty I]

theorem second :
    (cut a b e g)^2 ≤ (𝔼 z, g z^4) * volume a b e := by
  have p := cs_pair (fun z (ij : I × I) => g (z-a ij.1)*g (z-a ij.2))
    (fun z ij => edge a b e z ij.1 ij.2)
  simp only [←univ_product_univ,expect_product] at p
  rw [children]
  exact p.trans (mul_le_mul_of_nonneg_right (inputs a g)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _))

theorem fourth [Nonempty J] :
    (bilinear a b e h g)^4 ≤
      (𝔼 x, h x^2)^2 * (𝔼 z, g z^4) * volume a b e := by
  rw [show 4=2*2 by rfl,pow_mul]
  have p := pow_le_pow_left₀ (sq_nonneg _) (first a b e h g) 2
  rw [mul_pow] at p
  rw [mul_assoc]
  exact p.trans (mul_le_mul_of_nonneg_left (second a b e g) (sq_nonneg _))



end
end Linnik2.Ribbon

end

/- RibbonOrders -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

abbrev Tor := AddCircle (1:ℝ)

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}

theorem killed (x : Tor) (h : d ∣ n) (he : d • x = 0) : n • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he) h)

theorem killed_gcd {x : Tor} (hq : q • x = 0) (hr : r • x = 0) :
    q.gcd r • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr))

theorem kill_count (hd : 0 < d) (S : Finset Tor) (h : ∀ x ∈ S, d • x = 0) :
    S.card ≤ d := by
  classical
  have hs : S ⊆ (range d).image (fun k : ℕ => (↑((k:ℝ) / (d:ℝ) * 1) : Tor)) := by
    intro x hx
    obtain ⟨k,hk,he⟩ := (AddCircle.nsmul_eq_zero_iff (u:=x) hd).mp (h x hx)
    exact mem_image.mpr ⟨k,mem_range.mpr hk,he⟩
  exact le_trans (card_le_card hs) (le_trans card_image_le (card_range d).le)

theorem killed_mul (x : Tor) (hx : q • x = 0) (n : ℕ) : q • (n • x) = 0 := by
  rw [←mul_smul,Nat.mul_comm,mul_smul,hx,smul_zero]

theorem mutual_divisor (hq : q • x = 0) (hd : d • y = 0)
    (hr : r • (y-x) = 0) :
    q.gcd d • r • x = 0 ∧ q.gcd d • r • y = 0 := by
  rw [smul_sub,sub_eq_zero] at hr
  have hy := killed_mul y hd r
  rw [hr] at hy
  rw [hr]
  exact ⟨killed_gcd (killed_mul x hq r) hy,killed_gcd (killed_mul x hq r) hy⟩

theorem lcm_relation (hx : addOrderOf x = q) (hy : addOrderOf y = d)
    (hr : r • (y-x) = 0) : q.lcm d ∣ q.gcd d*r := by
  subst q d
  obtain ⟨hu,hv⟩ := mutual_divisor (addOrderOf_nsmul_eq_zero x)
    (addOrderOf_nsmul_eq_zero y) hr
  rw [←mul_smul] at hu hv
  exact Nat.lcm_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)

theorem shared (hx : addOrderOf x = q) (hy : addOrderOf y = d)
    (hq : 0 < q) (hr : 0 < r) (hu : r ≤ 2*q)
    (hyx : r • (y-x) = 0) : d ≤ 2*(q.gcd d)^2 := by
  have hg : 0 < q.gcd d := Nat.gcd_pos_of_pos_left d hq
  have ha := Nat.le_of_dvd (Nat.mul_pos hg hr) (lcm_relation hx hy hyx)
  apply le_of_mul_le_mul_left _ hq
  calc
    q*d = q.gcd d * q.lcm d := (Nat.gcd_mul_lcm q d).symm
    _ ≤ q.gcd d * (q.gcd d * (2*q)) :=
      Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring


end
end Linnik2.Ribbon

end

/- RibbonCount -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}

theorem fibers {I J : Type*} [DecidableEq J] {S : Finset I} {T : Finset J}
    {f : I → J} (hm : ∀ i ∈ S, f i ∈ T)
    (hc : ∀ j ∈ T, (S.filter (fun i => f i = j)).card ≤ K) :
    S.card ≤ T.card * K := by
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at he
  exact he.symm.le.trans ((sum_le_sum hc).trans_eq (by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]))

theorem shared_range {g : ℕ} (hg : 0 < g) (hd : d ≤ H^2)
    (ha : d ≤ 2*g^2) (he : g ∣ d) : d/g ≤ 2*H := by
  apply le_of_mul_le_mul_left _ hg
  rw [Nat.mul_div_cancel' he]
  by_cases h : g ≤ H
  · nlinarith
  · nlinarith

theorem nearby {S : Finset Tor} (hx : addOrderOf x = q) (hq : 0 < q)
    (hs : ∀ y ∈ S, 0 < addOrderOf y ∧ addOrderOf y ≤ H^2 ∧
      0 < addOrderOf (y-x) ∧ addOrderOf (y-x) ≤ 2*q) :
    S.card ≤ q.divisors.card * (2*H+1) * H^2 := by
  classical
  let label (y : Tor) := (q.gcd (addOrderOf y),addOrderOf y / q.gcd (addOrderOf y))
  let T := q.divisors ×ˢ range (2*H+1)
  have hm : ∀ y ∈ S, label y ∈ T := by
    intro y hy
    obtain ⟨_,hD,hr,hu⟩ := hs y hy
    have h := shared hx rfl hq hr hu (addOrderOf_nsmul_eq_zero (y-x))
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le (shared_range
        (Nat.gcd_pos_of_pos_left _ hq) hD h (Nat.gcd_dvd_right _ _)))⟩
  rw [show q.divisors.card * (2*H+1) = T.card by simp only [T,card_product,card_range] ]
  refine fibers hm fun p _ => ?_
  have hp (y : Tor) (h : label y = p) : p.1*p.2 = addOrderOf y := by
    subst p
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  by_cases h : (S.filter fun y => label y = p).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    have h₃ := hp y h₂
    obtain ⟨hD,hE,_⟩ := hs y h₁
    apply le_trans _ hE
    refine kill_count hD _ fun z hz => ?_
    rw [←h₃,hp z (mem_filter.mp hz).2]
    exact addOrderOf_nsmul_eq_zero z
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _



end
end Linnik2.Ribbon

end

/- RibbonPair -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {I : Type*} {S : Finset I} {u v : I → Tor}

theorem common_pair (h : ∀ i ∈ S, q • u i = 0 ∧ r • v i = 0 ∧ u i + v i = y)
    (hi : Set.InjOn u (S : Set I)) (hq : 0 < q) : S.card ≤ q.gcd r := by
  classical
  obtain hh|⟨i,hm⟩ := S.eq_empty_or_nonempty
  · simp [hh]
  let f := fun j => u j-u i
  have he : Set.InjOn f (S : Set I) :=
    fun _ ha _ hb he => hi ha hb (sub_left_inj.mp he)
  rw [←card_image_of_injOn he]
  refine kill_count (Nat.gcd_pos_of_pos_left _ hq) _ ?_
  intro z hz
  obtain ⟨j,hj,hz⟩ := mem_image.mp hz
  obtain ⟨qj,rj,sj⟩ := h j hj
  obtain ⟨qi,ri,si⟩ := h i hm
  subst z
  apply killed_gcd
  · rw [show f j = u j-u i from rfl,smul_sub,qj,qi,sub_zero]
  · have hj : f j = v i-v j := by
      unfold f
      calc
        _ = (u j+v j)-(u i+v i)+(v i-v j) := by abel
        _ = _ := by rw [sj,si,sub_self,zero_add]
    rw [hj,smul_sub,ri,rj,sub_zero]

def bands (Q : ℕ) (x : Tor) := Q ≤ addOrderOf x ∧ addOrderOf x ≤ 2*Q

def cutDiv (Q K : ℕ) := ∀ d : ℕ, d ≤ (2*Q)^2 → d.divisors.card ≤ K

theorem fixed_pair (hq : 0 < Q) (hK : cutDiv Q K)
    (hi : Set.InjOn u (S : Set I))
    (h : ∀ i ∈ S, bands Q (u i) ∧ bands Q (v i) ∧ u i + v i = y ∧
      (addOrderOf (u i)).lcm (addOrderOf (v i)) = R)
    (hR : R ≤ (2*Q)^2) :
    S.card * R ≤ K^2 * (2*Q)^2 := by
  classical
  let f := fun i => (addOrderOf (u i),addOrderOf (v i))
  by_cases h₀ : R = 0
  · simp [h₀]
  have hm : ∀ i ∈ S, f i ∈ R.divisors ×ˢ R.divisors := by
    intro i hi
    have hs := (h i hi).2.2.2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hs ▸ Nat.dvd_lcm_left _ _,h₀⟩,
      Nat.mem_divisors.mpr ⟨hs ▸ Nat.dvd_lcm_right _ _,h₀⟩⟩
  let A := fun p => S.filter fun i => f i = p
  have he := sum_fiberwise_of_maps_to hm (fun _ => R)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at he
  rw [←he]
  refine le_trans (b := ∑ _p ∈ R.divisors ×ˢ R.divisors, (2*Q)^2) ?_ ?_
  · refine sum_le_sum fun p _ => ?_
    change (A p).card * R ≤ _
    obtain h₁|⟨i,h₁⟩ := (A p).eq_empty_or_nonempty
    · simp [h₁]
    obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
    subst p
    obtain ⟨⟨hp,hh⟩,⟨_,hg⟩,_,hw⟩ := h i h₂
    have hb : (A (f i)).card ≤ (addOrderOf (u i)).gcd (addOrderOf (v i)) := by
      refine common_pair (u:=u) (v:=v) (y:=y) ?_
        (hi.mono (filter_subset _ _)) (hq.trans_le hp)
      intro j hj
      obtain ⟨hj,hji⟩ := mem_filter.mp hj
      change (_,_) = (_,_) at hji
      obtain ⟨ha,hb⟩ := Prod.mk.inj hji
      rw [←ha,←hb]
      exact ⟨addOrderOf_nsmul_eq_zero _,addOrderOf_nsmul_eq_zero _,(h j hj).2.2.1⟩
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [←hw,Nat.gcd_mul_lcm,sq]
    exact Nat.mul_le_mul hh hg
  · simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_product]
    rw [sq K]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hK R hR) (hK R hR))



end
end Linnik2.Ribbon

end

/- RibbonExact -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}

def jointD (x y : Tor) := (addOrderOf x).lcm (addOrderOf y)

theorem joint_ok (hq : 0 < Q) (hx : bands Q x) (hy : bands Q y) :
    0 < jointD x y ∧ jointD x y ≤ (2*Q)^2 ∧ addOrderOf (x+y) ∣ jointD x y := by
  have hp := Nat.lcm_pos (hq.trans_le hx.1) (hq.trans_le hy.1)
  refine ⟨hp,?_,addOrderOf_dvd_iff_nsmul_eq_zero.mpr ?_⟩
  · unfold jointD
    rw [sq]
    apply le_trans _ (Nat.mul_le_mul hx.2 hy.2)
    rw [←Nat.gcd_mul_lcm]
    exact Nat.le_mul_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (hq.trans_le hx.1))
  · unfold jointD
    rw [smul_add,killed x (Nat.dvd_lcm_left _ _) (addOrderOf_nsmul_eq_zero x),
      killed y (Nat.dvd_lcm_right _ _) (addOrderOf_nsmul_eq_zero y),add_zero]

def charge (Q K : ℕ) : ℝ :=
  ((K:ℝ)^2 * ((2*Q:ℕ):ℝ)^2) * (1 + Real.log (((2*Q)^2:ℕ):ℝ))

theorem exact_pairs {I : Type*} {S : Finset I} {u v : I → Tor}
    (hq : 0 < Q) (hK : cutDiv Q K) (hi : Set.InjOn u (S : Set I))
    (h : ∀ i ∈ S, bands Q (u i) ∧ bands Q (v i) ∧ u i + v i = y) :
    (S.card:ℝ) * addOrderOf y ≤ charge Q K := by
  let B := (2*Q)^2
  let d := addOrderOf y
  let l := fun i => jointD (u i) (v i)
  let f := fun i => l i / d
  have hb (i : I) (hi : i ∈ S) : 0 < l i ∧ l i ≤ B ∧ d ∣ l i := by
    obtain ⟨ha,hb,he⟩ := h i hi
    simpa only [he] using joint_ok hq ha hb
  have hm : ∀ i ∈ S, f i ∈ Icc 1 B := by
    intro i hx
    obtain ⟨hp,hu,hd⟩ := hb i hx
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp),
      (Nat.div_le_self _ d).trans hu⟩
  have he := sum_fiberwise_of_maps_to hm (fun _ => (d:ℝ))
  simp only [sum_const,nsmul_eq_mul] at he
  change (S.card:ℝ) * d ≤ _
  rw [←he,charge]
  have hh := harmonic_le_one_add_log B
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  let T := S.filter fun i => f i = t
  change (T.card:ℝ) * (d:ℝ) ≤ _
  by_cases h0 : T.Nonempty
  · have hd (i : I) (hi : i ∈ T) : l i = d*t := by
      obtain ⟨hs,hf⟩ := mem_filter.mp hi
      rw [←hf]
      exact (Nat.mul_div_cancel' (hb i hs).2.2).symm
    obtain ⟨i,him⟩ := h0
    have hr : d*t ≤ (2*Q)^2 := (hd i him) ▸ (hb i (mem_filter.mp him).1).2.1
    have a := fixed_pair (u:=u) (v:=v) (y:=y) (S:=T) hq hK (hi.mono (filter_subset _ _))
      (fun i hi => by
        obtain ⟨hp,hj,he⟩ := h i (mem_filter.mp hi).1
        exact ⟨hp,hj,he,hd i hi⟩) hr
    rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (mem_Icc.mp ht).1 : (0:ℝ) < t),
      mul_assoc]
    exact_mod_cast a
  · rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,zero_mul]
    positivity



end
end Linnik2.Ribbon

end

/- RibbonSpace -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}

theorem reduced_gap (hx : x ≠ 0) (hq : 0 < q) (h : q • x = 0) :
    1 ≤ (q:ℝ)*‖x‖ := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hh := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (addOrderOf_pos_iff.mp hp) hx
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_of_dvd hq hd) (norm_nonneg _))

def height (R : ℕ) (x : Tor) := 0 < addOrderOf x ∧ addOrderOf x ≤ R

theorem gap (hx : height q x) (hy : height r y) (hne : x+y ≠ 0) :
    1 ≤ (q:ℝ)*r*‖x+y‖ := by
  have hh : (addOrderOf x * addOrderOf y) • (x+y) = 0 := by
    rw [smul_add,killed x (dvd_mul_right _ _) (addOrderOf_nsmul_eq_zero _),
      killed y (dvd_mul_left _ _) (addOrderOf_nsmul_eq_zero _),add_zero]
  refine (reduced_gap hne (Nat.mul_pos hx.1 hy.1) hh).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul hx.2 hy.2) (norm_nonneg _)

theorem height_neg (hx : height R x) : height R (-x) := by simpa [height] using hx

theorem gap_dist (hx : height R x) (hy : height R y) (hne : x ≠ y) :
    1 ≤ (R:ℝ)^2*dist x y := by
  rw [dist_eq_norm,sub_eq_add_neg,sq]
  exact gap hx (height_neg hy) (sub_eq_add_neg x y ▸ sub_ne_zero.mpr hne)

theorem representative (x : Tor) : ∃ t : ℝ, (↑t : Tor) = x ∧ |t| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    refine ⟨t - round t,?_,(UnitAddCircle.norm_eq (x:=t)).symm⟩
    rw [AddCircle.coe_sub]
    have hh : (↑(↑(round t):ℝ) : Tor) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round t,by simp⟩
    rw [hh,sub_zero]

theorem coe_control (t : ℝ) : ‖(↑t:Tor)‖ ≤ |t| := by
  by_cases h : |t| ≤ |(1:ℝ)|/2
  · exact ((AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr h).le
  · exact (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero).trans (le_of_not_ge h)



end
end Linnik2.Ribbon

end

/- RibbonWindow -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}

theorem window_size {S : Finset Tor} {δ : ℝ}
    (h : ∀ y ∈ S, height R y ∧ ‖x+y‖ ≤ δ) :
    S.card ≤ ⌊(R:ℝ)^2*(2*δ)⌋₊+1 := by
  choose t ht hn using fun y : Tor => representative (x+y)
  let b : Tor → ℝ := fun y => (R:ℝ)^2*(t y+δ)
  have ht' (y : Tor) (hy : y ∈ S) : |t y| ≤ δ := (hn y).trans_le (h y hy).2
  have hb (y : Tor) (hy : y ∈ S) : 0 ≤ b y ∧ b y ≤ (R:ℝ)^2*(2*δ) := by
    obtain ⟨hu,hv⟩ := abs_le.mp (ht' y hy)
    exact ⟨mul_nonneg (sq_nonneg _) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩
  have hi : Set.InjOn (fun y => ⌊b y⌋₊) (S : Set Tor) := by
    intro y hy z hz hq
    change ⌊b y⌋₊ = ⌊b z⌋₊ at hq
    by_contra hne
    have he := gap_dist (h y hy).1 (h z hz).1 hne
    have ha : dist y z ≤ |t y - t z| := by
      have hh := coe_control (t y-t z)
      rw [AddCircle.coe_sub,ht,ht,add_sub_add_left_eq_sub] at hh
      simpa only [dist_eq_norm] using hh
    have hs : |b y-b z| < 1 := by
      have b₁ := Nat.lt_floor_add_one (b y)
      have b₂ := Nat.lt_floor_add_one (b z)
      have b₃ := Nat.floor_le (hb y hy).1
      have b₄ := Nat.floor_le (hb z hz).1
      rw [hq] at b₁ b₃
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    unfold b at hs
    rw [←mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (sq_nonneg _)] at hs
    exact (he.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))).not_gt hs
  rw [←card_image_of_injOn hi]
  apply le_trans _ (card_range _).le
  apply card_le_card
  intro k hk
  obtain ⟨y,hy,hk⟩ := mem_image.mp hk
  subst k
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hb y hy).2))


end
end Linnik2.Ribbon

end

/- RibbonBill -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

def pay (S : Finset Tor) (r w : Tor → ℝ) (δ : ℝ) :=
  ∑ y ∈ S, ∑ z ∈ S, if ‖y+z‖ ≤ δ then r y*r z*w y else 0

theorem graph_row (h : ∀ y ∈ S, height R y)
    (v : Tor → ℝ) (hv : ∀ y ∈ S, 0 ≤ v y) (δ : ℝ) :
    (∑ y ∈ S, ∑ z ∈ S, if ‖y+z‖ ≤ δ then v y else 0) ≤
      ((⌊(R:ℝ)^2*(2*δ)⌋₊+1:ℕ):ℝ) * ∑ y ∈ S, v y := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hv y hy)
  exact_mod_cast window_size (x:=y) (R:=R) (δ:=δ)
    (S:=S.filter fun z => ‖y+z‖ ≤ δ)
    (fun z hz => ⟨h z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)

theorem graph_pay (h : ∀ y ∈ S, height R y)
    (hw : ∀ y ∈ S, 0 ≤ w y) (hv : ∀ y ∈ S, 0 ≤ v y)
    (hl : ∀ y ∈ S, w y ≤ v y)
    (hr : ∀ y ∈ S, ∀ z ∈ S, ‖y+z‖ ≤ δ → w y ≤ v z) :
    pay S r₀ w δ ≤ ((⌊(R:ℝ)^2*(2*δ)⌋₊+1:ℕ):ℝ) *
      ∑ y ∈ S, r₀ y^2*v y := by
  let F := fun y => r₀ y^2*v y
  have ho := graph_row h F (fun y hy => mul_nonneg (sq_nonneg _) (hv y hy)) δ
  have ht : (∑ y ∈ S, ∑ z ∈ S, if ‖y+z‖ ≤ δ then F z else 0) ≤
      ((⌊(R:ℝ)^2*(2*δ)⌋₊+1:ℕ):ℝ) * ∑ y ∈ S, F y := by
    rw [sum_comm]
    exact (sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [add_comm y z]).trans_le ho
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  conv_rhs => rw [two_mul]
  apply le_trans _ (add_le_add ho ht)
  unfold pay
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  split_ifs with hnear
  · change _ ≤ (r₀ y)^2*v y + (r₀ z)^2*v z
    have hj : 2*(r₀ y*r₀ z) ≤ r₀ y^2 + r₀ z^2 := by nlinarith [sq_nonneg (r₀ y-r₀ z)]
    rw [←mul_assoc]
    apply (mul_le_mul_of_nonneg_right hj (hw y hy)).trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl y hy) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hr y hy z hz hnear) (sq_nonneg _))
  · norm_num



end
end Linnik2.Ribbon

end

/- RibbonCone -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

theorem summable (h : height R y) {a : ℝ}
    (ha : 0 ≤ a) (hc : a*addOrderOf y ≤ C) :
    a^2 ≤ ∑ j ∈ Icc 1 (2*R), if addOrderOf y ≤ j then 8*C^2/(j:ℝ)^3 else 0 := by
  let d := addOrderOf y
  have h₁ : 0 < d := h.1
  have h₂ : d ≤ R := h.2
  have hb : a^2 = ∑ _j ∈ Ico d (2*d), a^2/(d:ℝ) := by
    have hd : 0 < (d:ℝ) := by positivity
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*d-d=d by omega,
      mul_div_cancel₀ _ hd.ne']
  rw [hb]
  refine le_trans (b:=∑ j ∈ Ico d (2*d), if addOrderOf y ≤ j then 8*C^2/(j:ℝ)^3 else 0) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
    simp only [show addOrderOf y ≤ j from h₃, ↓reduceIte]
    apply (div_le_div_iff₀ (by positivity) (by
      have : 0 < j := h₁.trans_le h₃
      positivity)).mpr
    have h₅ : (j:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast h₄.le
    calc
      _ ≤ a^2 * (2*(d:ℝ))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₅ _) (sq_nonneg _)
      _ = 8*(a*d)^2*d := by ring
      _ ≤ _ := by
        have hb : (a*(d:ℝ))^2 ≤ C^2 :=
          pow_le_pow_left₀ (mul_nonneg ha (Nat.cast_nonneg _)) hc _
        gcongr
  · apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
      exact mem_Icc.mpr ⟨h₁.trans_le h₃,by omega⟩
    · intro j _ _
      split_ifs <;> positivity


end
end Linnik2.Ribbon

end

/- RibbonDensity -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

def Density (S : Finset Tor) (v : Tor → ℝ) (P : ℝ) :=
  ∀ j : ℕ, 0 < j → (∑ y ∈ S with addOrderOf y ≤ j, v y) ≤ P * (j:ℝ)^2

theorem density_price (h : ∀ y ∈ S, height R y) (hv : ∀ y ∈ S, 0 ≤ v y)
    (ha : ∀ y ∈ S, 0 ≤ r₀ y) (hc : ∀ y ∈ S, r₀ y*addOrderOf y ≤ C)
    {P : ℝ} (hs : Density S v P) (hp : 0 ≤ P) :
    (∑ y ∈ S, r₀ y^2*v y) ≤
      8*C^2*P*(1+Real.log ((2*R:ℕ):ℝ)) := by
  have hh := harmonic_le_one_add_log (2*R)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_right (summable (h y hy) (ha y hy) (hc y hy)) (hv y hy)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : 0 < j := (mem_Icc.mp hj).1
  simp_rw [ite_mul,zero_mul]
  rw [←sum_filter,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs j hj') (by positivity : 0 ≤ 8*C^2/(j:ℝ)^3)).trans_eq ?_
  have ht : (0:ℝ) < j := by exact_mod_cast hj'
  field_simp

def fee (R : ℕ) (δ C P : ℝ) : ℝ :=
  ((⌊(R:ℝ)^2*(2*δ)⌋₊+1:ℕ):ℝ) * (8*C^2*P*(1+Real.log ((2*R:ℕ):ℝ)))

theorem dense_fee (h : ∀ y ∈ S, height R y)
    (hw : ∀ y ∈ S, 0 ≤ w y) (hv : ∀ y ∈ S, 0 ≤ v y)
    (hl : ∀ y ∈ S, w y ≤ v y)
    (hr : ∀ y ∈ S, ∀ z ∈ S, ‖y+z‖ ≤ δ → w y ≤ v z)
    (ha : ∀ y ∈ S, 0 ≤ r₀ y) (hc : ∀ y ∈ S, r₀ y*addOrderOf y ≤ C)
    {P : ℝ} (hs : Density S v P) (hp : 0 ≤ P) :
    pay S r₀ w δ ≤ fee R δ C P :=
  (graph_pay h hw hv hl hr).trans (mul_le_mul_of_nonneg_left
    (density_price h hv ha hc hs hp) (Nat.cast_nonneg _))



end
end Linnik2.Ribbon

end

/- RibbonSample -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open Conjectures.Goldbach.AnalyticLargeSieve_aux

def freq (c : ℕ → ℂ) (N : ℕ) (x : Tor) :=
  ∑ n ∈ Ico 0 N, c n * fourier (n:ℤ) x

lemma freq_at (c : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    freq c N (t : Tor) = ∑ n ∈ Ico 0 N, c n * Ex ((n:ℝ)*t) := by
  unfold freq
  refine sum_congr rfl fun n _ => ?_
  rw [fourier_coe_apply,Ex]
  push_cast
  congr 2
  ring

lemma sum_image_bound {I J : Type*} [DecidableEq J] (f : I → J)
    (s : Finset I) (g : J → ℝ) (hg : ∀ y ∈ s.image f, 0 ≤ g y) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  have hm : ∀ i ∈ s, f i ∈ s.image f := fun i hi => mem_image_of_mem _ hi
  rw [←sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨i,hi,he⟩ := mem_image.mp hy
  subst y
  exact single_le_sum (f:=fun x => g (f x)) (fun x hx => hg _ (hm x (mem_filter.mp hx).1))
    (mem_filter.mpr ⟨hi,rfl⟩)

theorem sieve (c : ℕ → ℂ) (N : ℕ) (h : ∀ x ∈ S, height Q x) :
    (∑ x ∈ S, ‖freq c N x‖^2) ≤
      (Real.pi * N + (Q:ℝ)^2) * ∑ n ∈ Ico 0 N, ‖c n‖^2 := by
  classical
  have h₀ := large_sieve 0 N Q c
  rw [zero_add] at h₀
  refine le_trans ?_ h₀
  have hm : ∀ x ∈ S, addOrderOf x ∈ Icc 1 Q :=
    fun x hx => mem_Icc.mpr ⟨(h x hx).1,(h x hx).2⟩
  rw [←sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun d hd => ?_
  let f := fun a : ℕ => (↑((a:ℝ)/d) : Tor)
  let A := (range d).filter fun a => Nat.Coprime a d
  have ht : S.filter (fun x => addOrderOf x = d) ⊆ A.image f := by
    intro x hx
    have hdp : 0 < d := (mem_Icc.mp hd).1
    obtain ⟨a,ha,hc,he⟩ := (AddCircle.addOrderOf_eq_pos_iff (u:=x) hdp).mp (mem_filter.mp hx).2
    rw [mul_one] at he
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,hc⟩,he⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)) ?_
  refine le_trans (sum_image_bound (f:=f) (s:=A)
    (g:=fun x => ‖freq c N x‖^2) (fun _ _ => sq_nonneg _)) ?_
  exact le_of_eq (sum_congr rfl fun a _ => by unfold f; rw [freq_at])



end
end Linnik2.Ribbon

end

/- RibbonFare -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

theorem height_size (h : ∀ y ∈ S, height Q y) : S.card ≤ Q^2 := by
  have hm : ∀ y ∈ S, addOrderOf y ∈ Icc 1 Q := fun y hy =>
    mem_Icc.mpr ⟨(h y hy).1,(h y hy).2⟩
  have hc (d : ℕ) (hd : d ∈ Icc 1 Q) :
      (S.filter fun y => addOrderOf y = d).card ≤ Q := by
    refine le_trans (kill_count (mem_Icc.mp hd).1 _ ?_) (mem_Icc.mp hd).2
    intro y hy
    rw [←(mem_filter.mp hy).2]
    exact addOrderOf_nsmul_eq_zero y
  exact (fibers hm hc).trans_eq (by rw [Nat.card_Icc,sq];simp)

def spend (N : ℕ) (c : ℕ → ℂ) := ∑ n ∈ Ico 0 N, ‖c n‖^2

theorem fare {c : ℕ → ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ y ∈ S, 0 < addOrderOf y ∧ N ≤ (addOrderOf y)^2) :
    Density S (fun y => ‖freq c N y‖^2+ε) ((Real.pi+1)*spend N c+ε) := by
  have h₀ : 0 ≤ spend N c := sum_nonneg fun _ _ => sq_nonneg _
  intro j hj
  have hs : ∀ y ∈ S.filter (fun y => addOrderOf y ≤ j), height j y := fun y hy =>
    ⟨(h y (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
  by_cases hh : (S.filter fun y => addOrderOf y ≤ j).Nonempty
  · obtain ⟨y,hy⟩ := hh
    have hu : (N:ℝ) ≤ (j:ℝ)^2 := by
      exact_mod_cast (h y (mem_filter.mp hy).1).2.trans (Nat.pow_le_pow_left (hs y hy).2 2)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_mul]
    apply add_le_add
    · apply le_trans (sieve c N hs)
      conv_rhs => rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ h₀
      rw [add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu Real.pi_pos.le) le_rfl
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast height_size hs) he
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
    positivity



end
end Linnik2.Ribbon

end

/- RibbonPoints -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

abbrev Edge := Tor × Tor
def pos (p : Edge) := p.1+p.2
def pool (S : Finset Tor) := S ×ˢ S
def strand (S : Finset Tor) (y : Tor) := (pool S).filter fun p => pos p = y
def mult (S : Finset Tor) (y : Tor) : ℝ := (strand S y).card
def layer (S : Finset Tor) (H : ℕ) :=
  ((pool S).image pos).filter fun y => H^2 < addOrderOf y
def broad (S : Finset Tor) (H : ℕ) :=
  (pool S).filter fun p => H^2 < addOrderOf (pos p)

variable (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x)

include hq hs in
theorem node (p : Edge) (h : p ∈ pool S) : height ((2*Q)^2) (pos p) := by
  obtain ⟨hu,hv⟩ := mem_product.mp h
  obtain ⟨hp,hr,hd⟩ := joint_ok hq (hs _ hu) (hs _ hv)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans hr⟩

include hq hs in
theorem headroom (hy : y ∈ layer S H) : height ((2*Q)^2) y := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hy).1
  exact he ▸ node hq hs p hp

include hq hs in
theorem mult_bound (hK : cutDiv Q K) (y : Tor) :
    mult S y * addOrderOf y ≤ charge Q K := by
  have hu : ∀ p ∈ strand S y, bands Q p.1 ∧ bands Q p.2 ∧ p.1+p.2 = y := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨hs _ (mem_product.mp hm).1,hs _ (mem_product.mp hm).2,he⟩
  refine exact_pairs (u:=Prod.fst) (v:=Prod.snd) hq hK ?_ hu
  intro p hp t ht he
  refine Prod.ext he ?_
  have hb := (hu p hp).2.2.trans (hu t ht).2.2.symm
  exact add_left_cancel (he ▸ hb : t.1+p.2=t.1+t.2)

theorem broad_map : ∀ p ∈ broad S H, pos p ∈ layer S H := by
  intro p hp
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image_of_mem _ hu,hv⟩

theorem broad_strand (hy : y ∈ layer S H) :
    (broad S H).filter (fun p => pos p = y) = strand S y := by
  ext p
  simp only [mem_filter,broad,strand]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ (mem_filter.mp hy).2⟩,h.2⟩⟩



end
end Linnik2.Ribbon

end

/- RibbonPrice -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

theorem broad_sum (F : Tor → ℝ) :
    (∑ p ∈ broad S H, F (pos p)) = ∑ y ∈ layer S H, mult S y * F y := by
  rw [←sum_fiberwise_of_maps_to (broad_map (S:=S) (H:=H))]
  refine sum_congr rfl fun y hy => ?_
  rw [broad_strand hy]
  have hx : ∑ p ∈ strand S y, F (pos p) = ∑ _p ∈ strand S y, F y :=
      sum_congr rfl fun p hp => congrArg F (mem_filter.mp hp).2
  rw [hx,sum_const,nsmul_eq_mul,mult]

def cross (S : Finset Tor) (H : ℕ) (w : Tor → ℝ) (δ : ℝ) :=
  ∑ p ∈ broad S H, ∑ q ∈ broad S H, if ‖pos p+pos q‖ ≤ δ then w (pos p) else 0

theorem cross_eq : cross S H w δ = pay (layer S H) (mult S) w δ := by
  unfold cross pay
  rw [broad_sum (fun y => ∑ q ∈ broad S H, if ‖y+pos q‖ ≤ δ then w y else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [broad_sum (fun z => if ‖y+z‖ ≤ δ then w y else 0),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

def expense (Q K : ℕ) (δ P : ℝ) := fee ((2*Q)^2) δ (charge Q K) P

theorem price (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hw : ∀ y ∈ layer S H, 0 ≤ w y)
    (hv : ∀ y ∈ layer S H, 0 ≤ v y)
    (hl : ∀ y ∈ layer S H, w y ≤ v y)
    (hr : ∀ y ∈ layer S H, ∀ z ∈ layer S H, ‖y+z‖ ≤ δ → w y ≤ v z)
    {P : ℝ} (hD : Density (layer S H) v P) (hp : 0 ≤ P) :
    cross S H w δ ≤ expense Q K δ P := by
  rw [cross_eq]
  exact dense_fee (fun _ hy => headroom hq hs hy) hw hv hl hr
    (fun _ _ => Nat.cast_nonneg _) (fun y _ => mult_bound hq hs hK y) hD hp



end
end Linnik2.Ribbon

end

/- RibbonLow -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

def near (S : Finset Tor) (x : Tor) (H : ℕ) :=
  S.filter fun y => addOrderOf (x+y) ≤ H^2
def smallCost (K H : ℕ) := K * (2*H+1) * H^2

theorem near_size (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (x : Tor) (hx : x ∈ S) :
    (near S x H).card ≤ smallCost K H := by
  let A := (near S x H).image (fun y => x+y)
  have he : (near S x H).card = A.card :=
    (card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h :
      Set.InjOn (fun y : Tor => x+y) (near S x H : Set Tor))).symm
  have h₀ := hs x hx
  rw [he]
  unfold smallCost
  have hd : addOrderOf x ≤ (2*Q)^2 := h₀.2.trans (Nat.le_self_pow (by decide) _)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK _ hd)))
  refine nearby (x:=x) rfl (hq.trans_le h₀.1) ?_
  intro z hz
  obtain ⟨y,hy,he⟩ := mem_image.mp hz
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  subst z
  have hp := hs y hy
  rw [add_sub_cancel_left]
  exact ⟨(node hq hs (x,y) (mem_product.mpr ⟨hx,hy⟩)).1,hc,hq.trans_le hp.1,
    hp.2.trans (Nat.mul_le_mul_left 2 h₀.1)⟩

abbrev Cell := Edge × Edge
def panel (S : Finset Tor) := pool S ×ˢ pool S
def turn (p : Cell) : Cell := ((p.1.1,p.2.1),p.1.2,p.2.2)
def total (p : Cell) := pos p.1 + pos p.2
def low (S : Finset Tor) (H : ℕ) :=
  (panel S).filter (fun p =>
    addOrderOf (pos p.1) ≤ H^2 ∧ addOrderOf (pos (turn p).1) ≤ H^2 ∧ total p = 0)

theorem facts {p : Cell} (hp : p ∈ panel S) :
    p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S := by
  simp only [panel,pool,mem_product] at hp
  exact ⟨hp.1.1,hp.1.2,hp.2⟩

theorem in_turn {p : Cell} (hp : p ∈ panel S) : turn p ∈ panel S := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := facts hp
  exact mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,mem_product.mpr ⟨h₂,h₄⟩⟩

theorem total_turn (p : Cell) : total (turn p) = total p := by
  simp only [turn,total,pos]
  abel



end
end Linnik2.Ribbon

end

/- RibbonMini -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

theorem last_eq {p t : Cell} (h₁ : total p = 0) (h₂ : total t = 0)
    (hx : p.1.1=t.1.1) (hy : p.1.2=t.1.2) (hz : p.2.1=t.2.1) : p = t := by
  have h := h₁.trans h₂.symm
  simp only [total,pos,hx,hy,hz,add_right_inj] at h
  exact Prod.ext (Prod.ext hx hy) (Prod.ext hz h)

theorem low_fiber (S : Finset Tor) (x : Tor) (H : ℕ) :
    ((low S H).filter fun p => p.1.1=x).card ≤ (near S x H).card^2 := by
  let T := (low S H).filter fun p => p.1.1=x
  let f := fun p : Cell => (p.1.2,p.2.1)
  have hi : Set.InjOn f (T : Set Cell) := by
    intro p hp t ht he
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    obtain ⟨ht,hy⟩ := mem_filter.mp ht
    exact last_eq (mem_filter.mp hp).2.2.2 (mem_filter.mp ht).2.2.2 (hx.trans hy.symm)
      (Prod.mk.inj he).1 (Prod.mk.inj he).2
  rw [←card_image_of_injOn hi,sq,←card_product]
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,hi⟩ := mem_image.mp hi
  subst i
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  obtain ⟨hp,ha,hb,_⟩ := mem_filter.mp hp
  obtain ⟨_,hy,hz,_⟩ := facts hp
  subst x
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hy,ha⟩,mem_filter.mpr ⟨hz,hb⟩⟩

theorem low_bound (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K) :
    (low S H).card ≤ (2*Q)^2 * smallCost K H ^2 := by
  have hm : ∀ p ∈ low S H, p.1.1 ∈ S := fun p hp => (facts (mem_filter.mp hp).1).1
  have he : S.card ≤ (2*Q)^2 :=
    height_size fun x hx => ⟨hq.trans_le (hs x hx).1,(hs x hx).2⟩
  refine le_trans (fibers (K:=smallCost K H ^2) hm ?_) (Nat.mul_le_mul_right _ he)
  exact fun x hx => (low_fiber S x H).trans (Nat.pow_le_pow_left (near_size hq hs hK x hx) 2)

theorem low_cancel (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x)
    (hδ : ((H:ℝ)^2) * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    {p : Cell} (hp : p ∈ panel S) (ht : ‖total p‖ ≤ δ)
    (ha : addOrderOf (pos p.1) ≤ H^2 ∨ addOrderOf (pos p.2) ≤ H^2) :
    total p = 0 := by
  have hl := node hq hs p.1 (mem_product.mp hp).1
  have hr := node hq hs p.2 (mem_product.mp hp).2
  by_contra hn
  have he : 1 ≤ ((H^2:ℕ):ℝ)*(((2*Q)^2:ℕ):ℝ)*‖total p‖ := by
    rcases ha with h|h
    · exact gap ⟨hl.1,h⟩ hr hn
    · unfold total
      rw [add_comm (pos p.1)]
      exact gap ⟨hr.1,h⟩ hl (by rw [add_comm]; exact hn)
  rw [Nat.cast_pow,Nat.cast_pow] at he
  exact hδ.not_ge (he.trans (mul_le_mul_of_nonneg_left ht (by positivity)))



end
end Linnik2.Ribbon

end

/- RibbonTurn -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

def marked (p : Cell) (H : ℕ) :=
  H^2 < addOrderOf (pos p.1) ∧ H^2 < addOrderOf (pos p.2)
def collect (H : ℕ) (w : Tor → ℝ) (δ : ℝ) (p : Cell) :=
  if marked p H ∧ ‖total p‖ ≤ δ then w (pos p.1) else 0

theorem collect_sum :
    (∑ p ∈ panel S, collect H w δ p) = cross S H w δ := by
  have h : (panel S).filter (fun p => marked p H) = broad S H ×ˢ broad S H := by
    ext p
    rw [mem_filter]
    simp only [panel,broad,marked,mem_filter,mem_product]
    tauto
  unfold collect
  simp only [ite_and]
  rw [←sum_filter,h,sum_product]
  rfl

theorem swap_panel (f : Cell → ℝ) :
    (∑ p ∈ panel S, f (turn p)) = ∑ p ∈ panel S, f p := by
  refine sum_bij (fun p _ => turn p) (fun _ hp => in_turn hp) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ he => congrArg turn he
  · exact fun p hp => ⟨turn p,in_turn hp,rfl⟩

theorem collect_nn (hw : ∀ x, 0 ≤ w x) (δ : ℝ) (p : Cell) :
    0 ≤ collect H w δ p := by
  unfold collect
  split_ifs
  · exact hw _
  · exact le_rfl

theorem not_marked (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x)
    (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    {p : Cell} (hp : p ∈ panel S) (ht : ‖total p‖ ≤ δ)
    (hn : ¬ marked p H) :
    total p = 0 ∧ addOrderOf (pos p.1) ≤ H^2 := by
  have hk : addOrderOf (pos p.1) ≤ H^2 ∨ addOrderOf (pos p.2) ≤ H^2 := by
    unfold marked at hn
    omega
  have hr := low_cancel hq hs hδ hp ht hk
  have he : pos p.1 = -pos p.2 := eq_neg_of_add_eq_zero_left hr
  rw [he,addOrderOf_neg] at hk ⊢
  exact ⟨hr,hk.elim id id⟩



end
end Linnik2.Ribbon

end

/- RibbonMerge -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

variable {k l : ℕ}

def slice (w : Tor → ℝ) (k : ℕ) := fun z => w z^k
def takeAt (δ : ℝ) (w v : Tor → ℝ) (k l : ℕ) (p : Cell) :=
  if ‖total p‖ ≤ δ then w (pos p.1)^k * v (pos (turn p).1)^l else 0

lemma mono_raise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (k l : ℕ) : x^k*y^l ≤ x^(k+l)+y^(k+l) := by
  rw [pow_add,pow_add]
  rcases le_total x y with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

def doublePay (H k l : ℕ) (δ : ℝ) (w : Tor → ℝ) (p : Cell) :=
  collect H (slice w (k+l)) δ p + collect H (slice w k) 0 p

lemma double_nn {p : Cell} (hw : ∀ y, 0 ≤ w y) :
    0 ≤ doublePay H k l δ w p := add_nonneg (collect_nn (fun y => pow_nonneg (hw y) _) _ _)
    (collect_nn (fun y => pow_nonneg (hw y) _) _ _)

lemma double_floor {p : Cell} (hw : ∀ y, 0 ≤ w y) (hm : marked p H)
    (ht : ‖total p‖ ≤ δ) :
    w (pos p.1)^(k+l) ≤ doublePay H k l δ w p := by
  unfold doublePay
  apply le_add_of_le_of_nonneg _ (collect_nn (fun y => pow_nonneg (hw y) _) _ _)
  simp only [collect,hm,ht,and_self,↓reduceIte,slice,le_refl]

lemma double_exact {p : Cell} (hw : ∀ y, 0 ≤ w y) (hm : marked p H)
    (ht : total p = 0) :
    w (pos p.1)^k ≤ doublePay H k l δ w p := by
  unfold doublePay
  apply le_add_of_nonneg_of_le (collect_nn (fun y => pow_nonneg (hw y) _) _ _)
  simp only [collect,hm,ht,norm_zero,le_refl,and_self,↓reduceIte,slice]


end
end Linnik2.Ribbon

end

/- RibbonPoint -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

variable {k l : ℕ}
structure Under (w : Tor → ℝ) : Prop where
  nn : ∀ y, 0 ≤ w y
  le : ∀ y, w y ≤ 1

theorem at_point (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x)
    (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1) (hw : Under w) (hv : Under v)
    {p : Cell} (hp : p ∈ panel S) :
    takeAt δ w v k l p ≤ doublePay H k l δ w p + doublePay H l k δ v (turn p) +
      if p ∈ low S H then (1:ℝ) else 0 := by
  have hx := pow_nonneg (hw.nn (pos p.1)) k
  have hy := pow_nonneg (hv.nn (pos (turn p).1)) l
  have hou := pow_le_one₀ (hw.nn (pos p.1)) (hw.le _) (n:=k)
  have hov := pow_le_one₀ (hv.nn (pos (turn p).1)) (hv.le _) (n:=l)
  have hw' := double_nn (H:=H) (k:=k) (l:=l) (δ:=δ) (p:=p) hw.nn
  have hv' := double_nn (H:=H) (k:=l) (l:=k) (δ:=δ) (p:=turn p) hv.nn
  unfold takeAt
  split_ifs with ht hl
  · exact ((mul_le_of_le_one_right hx hov).trans hou).trans (le_add_of_nonneg_left (add_nonneg hw' hv'))
  · rw [add_zero]
    have hh : ‖total (turn p)‖ ≤ δ := by rwa [total_turn]
    by_cases ha : marked p H
    · by_cases hb : marked (turn p) H
      · apply (mono_raise (hw.nn _) (hv.nn _) _ _).trans
        exact add_le_add (double_floor hw.nn ha ht)
          (by rw [Nat.add_comm]; exact double_floor hv.nn hb hh)
      · have hg := (not_marked hq hs hδ (in_turn hp) hh hb).1
        rw [total_turn] at hg
        exact (mul_le_of_le_one_right hx hov).trans
          (le_add_of_le_of_nonneg (double_exact hw.nn ha hg) hv')
    · obtain ⟨hg,hj⟩ := not_marked hq hs hδ hp ht ha
      have hb : marked (turn p) H := by
        by_contra hn
        exact hl (mem_filter.mpr ⟨hp,hj,(not_marked hq hs hδ (in_turn hp) hh hn).2,hg⟩)
      exact (mul_le_of_le_one_left hy hou).trans
        (le_add_of_nonneg_of_le hw' (double_exact hv.nn hb (by rwa [total_turn])))
  · exact add_nonneg (add_nonneg hw' hv') zero_le_one
  · exact add_nonneg (add_nonneg hw' hv') le_rfl


end
end Linnik2.Ribbon

end

/- RibbonRaise -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

variable {k l : ℕ}

def doubleCost (S : Finset Tor) (H k l : ℕ) (δ : ℝ) (w : Tor → ℝ) :=
  cross S H (slice w (k+l)) δ + cross S H (slice w k) 0

lemma double_sum :
    (∑ p ∈ panel S, doublePay H k l δ w p) = doubleCost S H k l δ w := by
  unfold doublePay doubleCost
  rw [sum_add_distrib,collect_sum,collect_sum]

def collision (S : Finset Tor) (δ : ℝ) (w v : Tor → ℝ) (k l : ℕ) :=
  ∑ p ∈ panel S, takeAt δ w v k l p

theorem bounds (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1) (hw : Under w) (hv : Under v) :
    collision S δ w v k l ≤ doubleCost S H k l δ w + doubleCost S H l k δ v +
      (((2*Q)^2 * smallCost K H ^2:ℕ):ℝ) := by
  refine (sum_le_sum (fun _ hp => at_point (k:=k) (l:=l) hq hs hδ hw hv hp)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,swap_panel,double_sum,double_sum]
  refine add_le_add le_rfl ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : ((panel S).filter fun p => p ∈ low S H) = low S H := by
    ext p
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [he]
  exact_mod_cast low_bound (H:=H) hq hs hK


end
end Linnik2.Ribbon

end

/- RibbonTotal -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

variable {P A B L : ℝ} {k l : ℕ}

structure Capture (H : ℕ) (δ : ℝ) (w : Tor → ℝ) (P : ℝ) : Prop where
  nn : 0 ≤ P
  nonneg : ∀ y, 0 ≤ w y
  have_coeff : ∃ (c : ℕ → ℂ) (N : ℕ) (ε : ℝ), 0 ≤ ε ∧ N ≤ (H^2)^2 ∧
    (∀ y, w y = ‖freq c N y‖^2) ∧ (∀ y z, ‖y+z‖ ≤ δ → w y ≤ w z + ε) ∧
    (Real.pi+1)*spend N c+ε ≤ P

theorem Capture.bound (h : Capture H δ w P)
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K) :
    cross S H w δ ≤ expense Q K δ P := by
  obtain ⟨c,N,ε,he,hN,hu,hc,hp⟩ := h.have_coeff
  let F := fun y => ‖freq c N y‖^2+ε
  refine price (v:=F) hq hs hK (fun y _ => h.nonneg y)
    (fun y _ => add_nonneg (sq_nonneg _) he)
    (fun y _ => (hu y).trans_le (le_add_of_nonneg_right he))
    (fun y _ z _ hg => (hc y z hg).trans (by rw [hu z])) ?_ h.nn
  have hh : Density (layer S H) F ((Real.pi+1)*spend N c+ε) := by
    refine fare he fun y hy => ⟨(headroom hq hs hy).1,?_⟩
    exact hN.trans (Nat.pow_le_pow_left (mem_filter.mp hy).2.le 2)
  exact fun j hj => (hh j hj).trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

def prices (Q K H : ℕ) (δ A B C P : ℝ) :=
  expense Q K δ A + expense Q K 0 B +
  (expense Q K δ C + expense Q K 0 P) +
  (((2*Q)^2 * smallCost K H ^2:ℕ):ℝ)

theorem total_price (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1) (hw : Under w) (hv : Under v)
    (hA : Capture H δ (slice w (k+l)) A) (hB : Capture H 0 (slice w k) B)
    (hC : Capture H δ (slice v (k+l)) C) (hP : Capture H 0 (slice v l) P) :
    collision S δ w v k l ≤ prices Q K H δ A B C P := by
  rw [Nat.add_comm k l] at hC
  refine (bounds hq hs hK hδ hw hv).trans ?_
  exact add_le_add (add_le_add
    (add_le_add (hA.bound hq hs hK) (hB.bound hq hs hK))
    (add_le_add (hC.bound hq hs hK) (hP.bound hq hs hK))) le_rfl



end
end Linnik2.Ribbon

end

/- RibbonWave -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}

def tone (x : Tor) (s : ℤ) : ℂ := fourier s x

@[simp] lemma tone_norm (x : Tor) (s : ℤ) : ‖tone x s‖ = 1 :=
  Circle.norm_coe _

lemma tone_add (x y : Tor) (s : ℤ) : tone (x+y) s = tone x s * tone y s := by
  simp only [tone,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma tone_sum (x : Tor) (s t : ℤ) : tone x (s+t) = tone x s * tone x t := fourier_add
lemma tone_neg (x : Tor) (s : ℤ) : tone x (-s) = conj (tone x s) := fourier_neg

lemma tone_mirror (x : Tor) (s : ℤ) : tone (-x) s = conj (tone x s) := by
  rw [←tone_neg,tone,tone,fourier_apply,fourier_apply,neg_smul,smul_neg]

lemma tone_dist (x : Tor) (n : ℕ) : ‖tone x n - 1‖ ≤ 8*n*‖x‖ := by
  obtain ⟨t,ht,hn⟩ := representative x
  rw [←hn,←ht,tone,fourier_coe_apply]
  have he : (2:ℂ)*↑Real.pi*Complex.I*↑(n:ℤ)*↑t/↑(1:ℝ) =
      Complex.I*↑(2*Real.pi*n*t:ℝ) := by push_cast;ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_four]) (Nat.cast_nonneg _)) (abs_nonneg _)

lemma tone_gap (x y : Tor) (n : ℕ) :
    ‖tone x n - conj (tone y n)‖ ≤ 8*n*‖x+y‖ := by
  have he : tone x n - conj (tone y n) = (tone (x+y) n-1)*tone (-y) n := by
    rw [sub_mul,one_mul,←tone_add,add_neg_cancel_right,tone_mirror]
  rw [he,norm_mul,tone_norm,mul_one]
  exact tone_dist _ _



end
end Linnik2.Ribbon

end

/- RibbonSymbol -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}

def symbol (a : I → ℕ) (x : Tor) := 𝔼 i, tone x (a i)
def intensity (a : I → ℕ) (x : Tor) : ℝ := ‖symbol a x‖^2
def steps (a : I → ℕ) (k : ℕ) (u : Fin k → I) := ∑ i, a (u i)

theorem symbol_pow (a : I → ℕ) (k : ℕ) (x : Tor) :
    symbol (steps a k) x = symbol a x ^ k := by
  have h : (∑ i, tone x (a i))^k = ∏ _ : Fin k, ∑ i, tone x (a i) := by simp
  simp only [symbol,expect_eq_sum_div_card,card_univ]
  rw [div_pow,h,Fintype.prod_sum,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [steps,Nat.cast_sum]
  generalize (univ : Finset (Fin k)) = t
  induction t using Finset.induction_on with
  | empty => simp [tone]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,tone_sum,ih]

theorem intensity_pow (a : I → ℕ) (k : ℕ) (x : Tor) :
    intensity (steps a k) x = slice (intensity a) k x := by
  simp only [intensity,slice,symbol_pow,norm_pow,←pow_mul,Nat.mul_comm k 2]

variable [Nonempty I]

lemma symbol_le (a : I → ℕ) (x : Tor) : ‖symbol a x‖ ≤ 1 :=
  (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun _ _ => (tone_norm _ _).le)

lemma intensity_le (a : I → ℕ) : Under (intensity a) :=
  ⟨fun _ => sq_nonneg _, fun y => pow_le_one₀ (norm_nonneg _) (symbol_le a y)⟩

lemma symbol_pair (ha : ∀ i, a i < N) (x y : Tor) :
    ‖symbol a x - conj (symbol a y)‖ ≤ 8*N*‖x+y‖ := by
  have he : conj (symbol a y) = 𝔼 i, conj (tone y (a i)) := by
    simp only [symbol,expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [he,symbol,←expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun i _ => ?_)
  refine (tone_gap _ _ (a i)).trans ?_
  gcongr
  exact (ha i).le

lemma intensity_pair (ha : ∀ i, a i < N) (x y : Tor) :
    intensity a x ≤ intensity a y + 16*N*‖x+y‖ := by
  have h := (norm_sub_norm_le (symbol a x) (conj (symbol a y))).trans (symbol_pair ha x y)
  rw [RCLike.norm_conj] at h
  have hh := mul_le_mul h (add_le_add (symbol_le a x) (symbol_le a y))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  unfold intensity
  linarith



end
end Linnik2.Ribbon

end

/- RibbonAtom -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}

def atom (a : I → ℕ) (n : ℕ) : ℂ := 𝔼 i, if a i = n then (1:ℂ) else 0

lemma atom_mem (ha : ∀ i, a i < N) (x : Tor) :
    freq (atom a) N x = symbol a x := by
  simp only [freq,atom,expect_mul]
  rw [←expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq]
  simp [ha,tone]

def tab (N : ℕ) (a : I → ℕ) (k : ℕ) (δ : ℝ) :=
  (Real.pi+1)*spend N (atom (steps a k)) + 16*N*δ

theorem capture [Nonempty I] (ha : ∀ u, steps a k u < N)
    (hN : N ≤ (H^2)^2) (hd : 0 ≤ δ) :
    Capture H δ (slice (intensity a) k) (tab N a k δ) := by
  have hh : 0 ≤ spend N (atom (steps a k)) := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by unfold tab; positivity,
    fun y => (intensity_pow a k y) ▸ (intensity_le (steps a k)).nn y,
    atom (steps a k),N,16*N*δ,by positivity,hN,?_,?_,le_rfl⟩
  · exact fun y => by rw [←intensity_pow,atom_mem ha]; rfl
  · intro y z ht
    rw [←intensity_pow,←intensity_pow]
    exact (intensity_pair ha y z).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))



end
end Linnik2.Ribbon

end

/- RibbonInvoice -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}

def invoice (a : I → ℕ) (b : J → ℕ) (Q K H N k l : ℕ) (δ : ℝ) :=
  prices Q K H δ (tab N a (k+l) δ) (tab N a k 0)
    (tab N b (k+l) δ) (tab N b l 0)

omit [Fintype I] in
lemma stepped {u : Fin k → I} (h : ∀ i, a i ≤ D) :
    steps a k u ≤ k*D := by
  unfold steps
  exact (sum_le_sum (s:=univ) (fun i _ => h (u i))).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])

theorem invoice_bound [Nonempty I] [Nonempty J]
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 ≤ δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2) :
    collision S δ (intensity a) (intensity b) k l ≤ invoice a b Q K H N k l δ := by
  refine total_price hq hs hK hδ (intensity_le a) (intensity_le b)
    (capture (fun _ => (stepped ha).trans_lt ht) hN hd)
    (capture (fun _ => ?_) hN le_rfl)
    (capture (fun _ => (stepped hb).trans_lt ht) hN hd)
    (capture (fun _ => ?_) hN le_rfl)
  · exact ((stepped ha).trans (Nat.mul_le_mul_right _ (Nat.le_add_right k l))).trans_lt ht
  · exact ((stepped hb).trans (Nat.mul_le_mul_right _ (Nat.le_add_left l k))).trans_lt ht



end
end Linnik2.Ribbon

end

/- RibbonPhase -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def blade (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (z : Z) (i : I) (j : J) :=
  κ z - a i - b j

def wave (κ : Z → ℤ) (x : Tor) := 𝔼 z, tone x (κ z)
def weight (c : Tor → ℂ) (p : Cell) := c p.1.1*c p.1.2*c p.2.1*c p.2.2
def phase (p : Cell) (u v w y z : ℤ) :=
  tone (total p) u * conj (tone (pos p.1) v * tone (pos p.2) w *
    tone (pos (turn p).1) y * tone (pos (turn p).2) z)

lemma phase_eq (p : Cell) (u v w y z : ℤ) :
    tone p.1.1 (u-v-y) * tone p.1.2 (u-v-z) * tone p.2.1 (u-w-y) * tone p.2.2 (u-w-z) =
    phase p u v w y z := by
  simp only [phase,total,turn,pos,sub_eq_add_neg,tone_sum,tone_neg,tone_add,map_mul]
  ring

lemma factor_expand (S : Finset Tor) (c : Tor → ℂ) (u v w y z : ℤ) :
    ((∑ x ∈ S, c x * tone x (u-v-y)) * (∑ x ∈ S, c x * tone x (u-w-y))) *
    ((∑ x ∈ S, c x * tone x (u-v-z)) * (∑ x ∈ S, c x * tone x (u-w-z))) =
    ∑ p ∈ panel S, weight c p * phase p u v w y z := by
  rw [mul_mul_mul_comm]
  simp only [panel,pool,sum_product]
  have m (f g : Tor → ℂ) :
      (∑ x ∈ S, f x)*(∑ x ∈ S, g x) = ∑ x ∈ S, ∑ y ∈ S, f x * g y := by
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [m,m]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
  rw [← phase_eq,weight]
  dsimp
  ring

lemma wave_le [Nonempty Z] (κ : Z → ℤ) (x : Tor) : ‖wave κ x‖ ≤ 1 :=
  (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun _ _ => (tone_norm _ _).le)



end
end Linnik2.Ribbon

end

/- RibbonLift -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def exhibit (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (c : Tor → ℂ) (p : Cell) :=
  weight c p * (wave κ (total p) * conj (symbol a (pos p.1) * symbol a (pos p.2) *
    symbol b (pos (turn p).1) * symbol b (pos (turn p).2)))

lemma conj_average {A : Type*} [Fintype A] (f : A → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

lemma real_average {A : Type*} [Fintype A] (f : A → ℝ) :
    ((𝔼 i, f i : ℝ) : ℂ) = 𝔼 i, (f i : ℂ) := by
  simp only [expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

theorem exhibit_eq (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (c : Tor → ℂ) (p : Cell) :
    exhibit κ a b c p = 𝔼 z, 𝔼 i, 𝔼 i', 𝔼 j, 𝔼 j',
      weight c p * phase p (κ z) (a i) (a i') (b j) (b j') := by
  simp only [exhibit,phase,wave,symbol,map_mul,conj_average]
  simp only [mul_assoc]
  simp only [expect_mul]
  simp only [mul_expect]

def frame (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e : ℤ → ℝ) :=
  𝔼 z, 𝔼 i, 𝔼 i', (𝔼 j, e (blade κ a b z i j) * e (blade κ a b z i' j))^2

def expands (S : Finset Tor) (c : Tor → ℂ) (e : ℤ → ℝ) :=
  ∀ r : ℤ, (e r : ℂ) = ∑ x ∈ S, c x * tone x r

theorem frame_eq (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ)
    (hc : expands S c e) :
    (frame κ a b e : ℂ) = ∑ p ∈ panel S, exhibit κ a b c p := by
  unfold expands at hc
  simp only [frame,sq,expect_mul_expect,real_average,Complex.ofReal_mul,blade,hc,
    factor_expand,expect_sum_comm,← exhibit_eq]



end
end Linnik2.Ribbon

end

/- RibbonReverse -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def back (p : Cell) : Cell := ((p.2.2,p.2.1),p.1.2,p.1.1)

lemma back_mem {p : Cell} (hp : p ∈ panel S) : back p ∈ panel S := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := facts hp
  exact mem_product.mpr ⟨mem_product.mpr ⟨h₄,h₃⟩,mem_product.mpr ⟨h₂,h₁⟩⟩

lemma back_total (p : Cell) : total (back p) = total p := by
  simp only [back,total,pos]
  abel

lemma back_sum (S : Finset Tor) (f : Cell → ℝ) :
    ∑ p ∈ panel S, f (back p) = ∑ p ∈ panel S, f p :=
  sum_bij' (fun p _ => back p) (fun p _ => back p)
    (fun _ h => back_mem h) (fun _ h => back_mem h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def share (a : I → ℕ) (b : J → ℕ) (p : Cell) :=
  ‖symbol a (pos p.1)‖ * ‖symbol b (pos (turn p).1)‖

lemma back_share (a : I → ℕ) (b : J → ℕ) (p : Cell) :
    share a b (back p) = ‖symbol a (pos p.2)‖ * ‖symbol b (pos (turn p).2)‖ := by
  simp only [share,back,turn,pos,add_comm]

lemma portion_norm (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (c : Tor → ℂ) (p : Cell) :
    ‖exhibit κ a b c p‖ =
      ‖weight c p‖ * (‖wave κ (total p)‖ * (share a b p * share a b (back p))) := by
  rw [back_share,share,exhibit,norm_mul,norm_mul,RCLike.norm_conj,norm_mul,norm_mul,norm_mul]
  ring

lemma weight_le (hc : ∀ x ∈ S, ‖c x‖ ≤ C) {p : Cell} (hp : p ∈ panel S) :
    ‖weight c p‖ ≤ C^4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := facts hp
  have hC := (norm_nonneg _).trans (hc _ h₁)
  simp only [weight,norm_mul,show C^4=C*C*C*C by ring]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hc _ h₁) (hc _ h₂)
    (norm_nonneg _) hC) (hc _ h₃) (norm_nonneg _) (by positivity))
    (hc _ h₄) (norm_nonneg _) (by positivity)



end
end Linnik2.Ribbon

end

/- RibbonBound -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def quiet (κ : Z → ℤ) (δ ε : ℝ) := ∀ x : Tor, δ < ‖x‖ → ‖wave κ x‖ ≤ ε

lemma share_nonneg (a : I → ℕ) (b : J → ℕ) (p : Cell) : 0 ≤ share a b p :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

variable [Nonempty I] [Nonempty J] [Nonempty Z]

lemma share_le (a : I → ℕ) (b : J → ℕ) (p : Cell) : share a b p ≤ 1 :=
  (mul_le_of_le_one_right (norm_nonneg _) (symbol_le ..)).trans (symbol_le ..)

lemma portion_pay (a : I → ℕ) (b : J → ℕ) (hε : 0 ≤ ε) (hκ : quiet κ δ ε)
    (p : Cell) :
    ‖wave κ (total p)‖ * (share a b p * share a b (back p)) ≤
      (takeAt δ (intensity a) (intensity b) 1 1 p +
      takeAt δ (intensity a) (intensity b) 1 1 (back p))/2 + ε := by
  have he (q : Cell) : takeAt δ (intensity a) (intensity b) 1 1 q =
      if ‖total q‖ ≤ δ then share a b q ^2 else 0 := by
    simp only [takeAt,pow_one,share,mul_pow,intensity]
  rw [he,he,back_total]
  split_ifs with ht
  · refine le_trans (mul_le_of_le_one_left (mul_nonneg (share_nonneg ..) (share_nonneg ..))
      (wave_le _ _)) ?_
    nlinarith [sq_nonneg (share a b p-share a b (back p))]
  · rw [zero_add,zero_div,zero_add]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_right (share_nonneg ..) (share_le ..)).trans (share_le ..))) (hκ _ (lt_of_not_ge ht))

theorem frame_small (a : I → ℕ) (b : J → ℕ) (hc : ∀ x ∈ S, ‖c x‖ ≤ C)
    (he : expands S c e) (hε : 0 ≤ ε) (hκ : quiet κ δ ε) :
    frame κ a b e ≤ C^4 * (collision S δ (intensity a) (intensity b) 1 1 +
      (panel S).card * ε) := by
  refine le_trans (le_abs_self _) ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real,frame_eq κ a b he]
  let t := takeAt δ (intensity a) (intensity b) 1 1
  calc
    _ ≤ ∑ p ∈ panel S, ‖exhibit κ a b c p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ panel S, C^4 * ((t p + t (back p))/2 + ε) :=
      sum_le_sum fun p hp => by
        rw [portion_norm]
        exact mul_le_mul (weight_le hc hp) (portion_pay a b hε hκ p)
          (mul_nonneg (norm_nonneg _) (mul_nonneg (share_nonneg ..) (share_nonneg ..)))
          (by positivity)
    _ = _ := by
      rw [←mul_sum,sum_add_distrib,←sum_div,sum_add_distrib,back_sum,sum_const,nsmul_eq_mul]
      change C ^ 4 * (((∑ p ∈ panel S, t p) + ∑ p ∈ panel S, t p)/2 +
        ↑(panel S).card * ε) = C ^ 4 * ((∑ p ∈ panel S, t p) + ↑(panel S).card * ε)
      ring



end
end Linnik2.Ribbon

end

/- RibbonTrace -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

lemma panel_limit (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) :
    (panel S).card ≤ (2*Q)^8 := by
  have h : S.card ≤ (2*Q)^2 :=
    height_size fun x hx => ⟨hq.trans_le (hs x hx).1,(hs x hx).2⟩
  simp only [panel,pool,card_product]
  rw [show S.card * S.card * (S.card * S.card)= S.card^4 by ring]
  simpa only [←pow_mul] using Nat.pow_le_pow_left h 4

lemma step_cost (S : Finset Tor) (a : I → ℕ) (b : J → ℕ) (k l : ℕ) (δ : ℝ) :
    collision S δ (intensity (steps a k)) (intensity (steps b l)) 1 1 =
      collision S δ (intensity a) (intensity b) k l := by
  simp only [collision,takeAt,pow_one,intensity_pow,slice]

def priceAll (a : I → ℕ) (b : J → ℕ) (Q K H N k l : ℕ) (δ ε : ℝ) :=
  invoice a b Q K H N k l δ + ((2*Q:ℕ):ℝ)^8 * ε

theorem frame_bound [Nonempty I] [Nonempty J] [Nonempty Z]
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 ≤ δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ C) (he : expands S c e) (hε : 0 ≤ ε) (hκ : quiet κ δ ε) :
    frame κ (steps a k) (steps b l) e ≤ C^4 * priceAll a b Q K H N k l δ ε := by
  refine (frame_small _ _ hc he hε hκ).trans ?_
  rw [step_cost,priceAll]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (invoice_bound hq hs hK hd hδ ha hb ht hN)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast panel_limit hq hs) hε)) (by positivity)



end
end Linnik2.Ribbon

end

/- RibbonAnchor -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def input (κ : Z → ℤ) (a : I → ℕ) (g : ℤ → ℝ) (r : ℕ) :=
  𝔼 z, 𝔼 i, g (κ z - a i)^r

def anchored (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ) :=
  𝔼 z, 𝔼 j, h (κ z - b j) * 𝔼 i, g (κ z - a i) * e (blade κ a b z i j)

def stage (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e g : ℤ → ℝ) :=
  𝔼 z, 𝔼 j, (𝔼 i, g (κ z - a i) * e (blade κ a b z i j))^2

lemma stage_eq [Nonempty I] (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e g : ℤ → ℝ) :
    stage κ a b e g =
    𝔼 z, 𝔼 i, 𝔼 i', g (κ z - a i) * g (κ z - a i') *
      𝔼 j, e (blade κ a b z i j) * e (blade κ a b z i' j) := by
  refine expect_congr rfl fun z _ => ?_
  simp_rw [Model.sq_exp]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun i' _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun j _ => by ring

lemma input_four [Nonempty I] (κ : Z → ℤ) (a : I → ℕ) (g : ℤ → ℝ) :
    (𝔼 z, 𝔼 i, 𝔼 i', (g (κ z - a i)*g (κ z - a i'))^2) ≤ input κ a g 4 := by
  refine expect_le_expect fun z _ => ?_
  simp only [mul_pow,←Model.sq_exp]
  have p := expect_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ))
    (fun i => g (κ z - a i)^2)
  simp only [one_pow,one_mul,expect_const univ_nonempty,←pow_mul] at p
  exact p

theorem anchor_fourth [Nonempty I] (κ : Z → ℤ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ) :
    (anchored κ a b e h g)^4 ≤ input κ b h 2 ^ 2 * input κ a g 4 * frame κ a b e := by
  have p : (anchored κ a b e h g)^2 ≤ input κ b h 2 * stage κ a b e g :=
    cs_pair (fun z j => h (κ z - b j)) (fun z j =>
      𝔼 i, g (κ z - a i) * e (blade κ a b z i j))
  rw [show 4=2*2 by rfl,pow_mul,mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) p 2).trans ?_
  rw [mul_pow,stage_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have q := cs_pair (fun z (ij : I × I) => g (κ z-a ij.1)*g (κ z-a ij.2))
    (fun z ij => 𝔼 j, e (blade κ a b z ij.1 j) * e (blade κ a b z ij.2 j))
  simp only [←univ_product_univ,expect_product] at q
  exact q.trans (mul_le_mul_of_nonneg_right (input_four κ a g)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _))



end
end Linnik2.Ribbon

end

/- RibbonQualified -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

theorem bilinear_bound [Nonempty I] [Nonempty J] [Nonempty Z] (h g : ℤ → ℝ)
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 ≤ δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ C) (he : expands S c e) (hε : 0 ≤ ε) (hκ : quiet κ δ ε) :
    anchored κ (steps a k) (steps b l) e h g ^ 4 ≤
      input κ (steps b l) h 2 ^ 2 * input κ (steps a k) g 4 *
      (C ^ 4 * priceAll a b Q K H N k l δ ε) :=
  (anchor_fourth _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (frame_bound hq hs hK hd hδ ha hb ht hN hc he hε hκ)
    (mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => by positivity)))



end
end Linnik2.Ribbon

end

/- RibbonLine -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

lemma tone_lower (x : Tor) : 4 * ‖x‖ ≤ ‖tone x 1 - 1‖ := by
  obtain ⟨t,ht,hn⟩ := representative x
  have hb : |t| ≤ 1/2 := hn.le.trans
    (by simpa using AddCircle.norm_le_half_period (1:ℝ) (x:=x) one_ne_zero)
  rw [←hn,←ht,tone,fourier_coe_apply]
  have he : (2:ℂ)*↑Real.pi*Complex.I*↑(1:ℤ)*↑t/↑(1:ℝ) =
      Complex.I*↑(2*Real.pi*t:ℝ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*t/2 = Real.pi*t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hx : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos,div_eq_mul_one_div]
    gcongr
  have hl := Real.mul_abs_le_abs_sin hx
  rw [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hl
  linarith

lemma tone_scale (x : Tor) (n : ℕ) : tone x n = tone x 1 ^ n := by
  induction n with
  | zero => simp [tone]
  | succ n ih => rw [Nat.cast_succ,tone_sum,ih,pow_succ]

lemma interval_sum (x : Tor) (N : ℕ) :
    ‖∑ n ∈ range N, tone x n‖ * (4 * ‖x‖) ≤ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (tone_lower x) (norm_nonneg _)) ?_
  simp only [tone_scale]
  rw [←norm_mul,geom_sum_mul]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_pow,tone_norm,one_pow,norm_one]
  norm_num



end
end Linnik2.Ribbon

end

/- RibbonPad -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}

def sweep (N : ℕ) : Fin N → ℕ := Fin.val

def pad (M N r : ℕ) (t : ℤ) : (Fin r → Fin N) × Fin M → ℤ :=
  fun j => t + steps (sweep N) r j.1 + j.2.val

lemma sweep_le (hn : 0 < N) (hd : 0 < δ) (hx : δ < ‖x‖) :
    ‖symbol (sweep N) x‖ ≤ 1/(2*N*δ) := by
  simp only [symbol,sweep,expect_eq_sum_div_card,card_univ,Fintype.card_fin,norm_div,
    Complex.norm_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun j => tone x j)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := interval_sum x N
  rw [one_mul,show (2:ℝ)*N*δ=N*(2*δ) by ring,←mul_assoc,mul_right_comm]
  refine mul_le_of_le_one_left (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_left hx.le (norm_nonneg (∑ i ∈ range N, tone x i))]

lemma pad_formula (M N r : ℕ) (t : ℤ) (x : Tor) :
    wave (pad M N r t) x =
    (tone x t * (symbol (sweep N) x)^r) * symbol (sweep M) x := by
  rw [←symbol_pow,wave,←univ_product_univ,expect_product]
  simp only [pad,tone_sum,←expect_mul,←mul_expect]
  rfl

lemma pad_quiet {M : ℕ} (hm : 0 < M) (hn : 0 < N) (hd : 0 < δ) (t : ℤ) (r : ℕ) :
    quiet (pad M N r t) δ ((1/(2*N*δ))^r) := by
  have : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  intro x hx
  rw [pad_formula,norm_mul,norm_mul,tone_norm,one_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (symbol_le ..)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (sweep_le hn hd hx) _)



end
end Linnik2.Ribbon

end

/- RibbonFlat -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}

def flat (M P r : ℕ) := pad M P r (-((r*P : ℕ) : ℤ))
def inside (X : ℕ) (h : ℤ → ℝ) := ∀ i, h i ≠ 0 → 0 ≤ i ∧ i < X

lemma flat_sum (hp : 0 < P) (s : ℤ) {f : ℤ → ℝ}
    (hf : ∀ x, f x ≠ 0 → x ∈ V ∧ 0 ≤ x+s ∧ x+s+↑(r*P : ℕ) < M) :
    (𝔼 u, f (flat M P r u - s)) = (∑ x ∈ V, f x) / M := by
  have : Nonempty (Fin P) := ⟨⟨0,hp⟩⟩
  rw [←univ_product_univ,expect_product]
  refine (expect_congr rfl (g:=fun _ => (∑ x ∈ V, f x)/(M:ℝ)) ?_).trans
    (expect_const univ_nonempty _)
  intro u _
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  congr 1
  refine sum_bij_ne_zero (fun j _ _ => flat M P r (u,j) - s) ?_ ?_ ?_ ?_
  · exact fun _ _ hn => (hf _ hn).1
  · intro j _ _ j' _ _ h
    simp only [flat,pad] at h
    exact Fin.ext (by omega)
  · intro x _ hn
    have he := (hf _ hn).2
    have hc : steps (sweep P) r u ≤ r*P := stepped (fun i : Fin P => i.isLt.le)
    let j := (x+s+↑(r*P:ℕ)-↑(steps (sweep P) r u)).toNat
    have hj : j < M := by unfold j; omega
    have h : flat M P r (u,⟨j,hj⟩) - s = x := by dsimp only [flat,pad,j]; omega
    exact ⟨⟨j,hj⟩,mem_univ _,by rwa [h],h⟩
  · exact fun _ _ _ => rfl

lemma flat_input [Nonempty I] (hp : 0 < P) (ha : ∀ i, a i ≤ D) (he : inside X e)
    (hx : X + D + r*P ≤ M) (hR : 0 < R) :
    input (flat M P r) a e R = (∑ x ∈ Ico (0:ℤ) X, e x ^ R) / M := by
  rw [input,expect_comm]
  refine (expect_congr rfl (g:=fun _ => (∑ x ∈ Ico (0:ℤ) X, e x ^ R)/(M:ℝ)) ?_).trans
    (expect_const univ_nonempty _)
  intro i _
  refine flat_sum hp (a i) (f:=fun x => e x^R) fun x hn => ?_
  obtain ⟨hx₁,hx₂⟩ := he x (fun h => hn (by rw [h,zero_pow hR.ne']))
  have hi := ha i
  exact ⟨mem_Ico.mpr ⟨hx₁,hx₂⟩,by omega,by omega⟩



end
end Linnik2.Ribbon

end

/- RibbonBlend -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}

def span (D X : ℕ) := Ico (-(D:ℤ)) X
def pointSum (D X : ℕ) (a : I → ℕ) (b : J → ℕ) (e h g : ℤ → ℝ) :=
  ∑ x ∈ span D X, e x * (𝔼 i, h (x + a i)) * (𝔼 j, g (x + b j))

lemma flat_blend (hp : 0 < P) (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (hh : inside X h) (hx : X + D + r*P ≤ M) (e g : ℤ → ℝ) :
    anchored (flat M P r) a b e h g = pointSum D X a b e h g / M := by
  unfold anchored pointSum
  simp only [mul_expect,expect_mul]
  rw [expect_comm,←expect_sum_comm]
  rw [expect_div]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm,←expect_sum_comm,expect_div]
  refine expect_congr rfl fun i _ => ?_
  let f (x : ℤ) := e x * h (x+a i) * g (x+b j)
  have hF := flat_sum (M:=M) (r:=r) (f:=f) (V:=span D X) hp (a i+b j) (by
    intro x hne
    obtain ⟨hl,hu⟩ := hh (x+a i) (fun h => hne (by simp [f,h]))
    have hi := ha i
    have hj := hb j
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,by omega⟩)
  refine Eq.trans ?_ hF
  refine expect_congr rfl fun u _ => ?_
  unfold f blade
  rw [sub_add_eq_sub_sub,show flat M P r u - a i - b j + a i =
    flat M P r u - b j by abel,sub_add_cancel]
  ring


end
end Linnik2.Ribbon

end

/- RibbonInterval -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}

def mass (X : ℕ) (h : ℤ → ℝ) (m : ℕ) := ∑ x ∈ Ico (0:ℤ) X, h x^m

lemma clear_range {B C U V M : ℝ} (hM : 0 < M)
    (hp : (B / M)^4 ≤ (U / M)^2 * (V / M) * C) :
    B^4 ≤ U^2 * V * C * M := by
  field_simp at hp
  nlinarith

theorem interval_bound [Nonempty I] [Nonempty J]
    (hq : 0 < Q) (hs : ∀ x ∈ S, bands Q x) (hK : cutDiv Q K)
    (hd : 0 < δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ C) (he : expands S c e)
    (hh : inside X h) (hg : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+l)*D + r*P ≤ M) :
    pointSum ((k+l)*D) X (steps a k) (steps b l) e h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 *
      (C^4 * priceAll a b Q K H N k l δ ((1/(2*P*δ))^r)) * M := by
  have : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin P) := ⟨⟨0,hp⟩⟩
  have h₁ (i : Fin k → I) : steps a k i ≤ (k+l)*D :=
    (stepped ha).trans (Nat.mul_le_mul_right _ (Nat.le_add_right k l))
  have h₂ (i : Fin l → J) : steps b l i ≤ (k+l)*D :=
    (stepped hb).trans (Nat.mul_le_mul_right _ (Nat.le_add_left l k))
  have hA := bilinear_bound h g hq hs hK hd.le hδ ha hb ht hN hc he
    (by positivity : 0 ≤ (1/(2*P*δ))^r) (pad_quiet hm hp hd (-↑(r*P:ℕ)) r)
  change anchored (flat M P r) _ _ _ _ _ ^ 4 ≤
    input (flat M P r) _ _ 2 ^ 2 * input (flat M P r) _ _ 4 * _ at hA
  rw [flat_blend hp h₁ h₂ hh hx,flat_input hp h₂ hh hx (by decide),
    flat_input hp h₁ hg hx (by decide)] at hA
  exact clear_range (by positivity) hA



end
end Linnik2.Ribbon

end

/- RibbonHeat -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}

def chain (L : ℕ) (w : ℂ) := ∑ i ∈ range L, w ^ (2^i:ℕ)

lemma chain_step (L : ℕ) (w : ℂ) :
    chain (L+1) w = w + chain L (w^2) := by
  unfold chain
  rw [sum_range_succ',add_comm]
  simp only [pow_zero,pow_one,pow_succ',pow_mul]

def heat (L : ℕ) (u v w : ℂ) := Real.exp ((v*w + u*chain L w).re)
def next (p : ℂ) := p^2 / 4

lemma half_energy (p w : ℂ) (hw : ‖w‖ = 1) :
    (p*w).re ^ 2 / 2 = ‖p‖^2 / 4 + (next p * w^2).re := by
  have h : (p*w).re * (p*w).re + (p*w).im * (p*w).im = ‖p‖^2 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_mul,hw,mul_one]
  rw [next,div_mul_eq_mul_div,←mul_pow,show (4:ℂ)=↑(4:ℝ) by norm_num,
    Complex.div_ofReal_re,sq (p*w),Complex.mul_re (p*w) (p*w)]
  linarith

lemma heat_sum (L : ℕ) (u v w : ℂ) (hw : ‖w‖ = 1) :
    (heat (L+1) u v w + heat (L+1) u v (-w))/2 ≤
      Real.exp (‖v+u‖^2/4) * heat L u (next (v+u)) (w^2) := by
  let t := ((v+u)*w).re
  let b := (u*chain L (w^2)).re
  have h : (heat (L+1) u v w + heat (L+1) u v (-w))/2 =
      Real.cosh t * Real.exp b := by
    simp only [heat,chain_step,neg_sq,mul_add,mul_neg,Complex.add_re,Complex.neg_re]
    simp only [t,b,Real.cosh_eq,add_mul,Complex.add_re]
    rw [←add_assoc,←add_assoc,Real.exp_add,Real.exp_add (-(v*w).re+ -(u*w).re),
      neg_add]
    ring
  rw [h]
  refine (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq t)
    (Real.exp_pos _).le).trans_eq ?_
  rw [show t^2/2 = _ from half_energy (v+u) w hw,Real.exp_add,mul_assoc,
    heat,Complex.add_re,Real.exp_add]



end
end Linnik2.Ribbon

end
