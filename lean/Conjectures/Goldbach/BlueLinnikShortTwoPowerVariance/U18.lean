import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U17
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger018 for the common LinnikFiveUnconditional environment.

/- MergeVanishing -/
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

def classPrime (l : (ZMod w)ˣ) : FieldAt := fun x => P x.modulus * color l

lemma classPrime_pos (l : (ZMod w)ˣ) (x : Sample) (z : x.Space) : 0 ≤ classPrime l x z :=
  mul_nonneg (P_range z).1 (color_nn l z)

lemma Run.covers (o : Run s (k+1) l η) :
    ∀ᶠ x in o.models, ∀ z, classPrime l x z ≤ (w.totient*toll Bool) * cover x z := by
  filter_upwards [o.supports] with x hx
  intro z
  rw [mul_assoc,mul_comm (w.totient:ℝ)]
  exact mul_le_mul (hx z).2 (color_le l _) (color_nn l _) ((P_range _).1.trans (hx z).2)

lemma Fades.local_pair (hf : Fades o (overlap Y (forward d j Y')))
    (hy : ∀ x z, 0 ≤ Y x z) (hz : ∀ x z, 0 ≤ Y' x z) (h q : ℕ) :
    Fades o (jointAt d h (h+j) (localBase q) Y Y') := by
  refine hf.bound (R:=residueMass q.factorial) (Eventually.of_forall ?_)
  intro x
  refine ⟨joint_pos (raw_nn q _) (hy x) (hz x) _ _,?_⟩
  have hw (z : x.Space) : localBase q x z ≤ residueMass q.factorial :=
    (le_abs_self _).trans (cube.mp (raw_cap q _) z)
  have h' := cap (ray _ d h) (ray _ d (h+j)) hw (hy x) (hz x)
  rw [ray_diff] at h'
  exact h'

lemma Fades.sieve_pair (hf : Fades o (overlap Y (forward d j Y')))
    (hy : ∀ x z, 0 ≤ Y x z) (hz : ∀ x z, 0 ≤ Y' x z)
    (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hY : DeepShape o d h Y) (hm : HasMoment o Y 8) (hZ : DeepShape o d t Y') :
    Fades o (jointAt d h (h+j) (classPrime l) Y Y') := by
  have hc : Fades o (jointAt d h (h+j) cover Y Y') :=
    Fades.vary (hf.local_pair hy hz h) fun _ he =>
      double_transfer hd hh (by omega) ht hY hm hZ he
  refine hc.bound (R:=w.totient*toll Bool) ?_
  filter_upwards [o.covers] with x hx
  exact ⟨joint_pos (classPrime_pos l x) (hy x) (hz x) _ _,
    dominate _ _ hx (hy x) (hz x)⟩


end
end Linnik2.Cubes.Full.Half

end

/- MergeThreshold -/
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

lemma Run.mixed_bound (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h)
    (hy : HasMoment o Y 4) :
    ∃ D : ℝ, ∀ᶠ x in o.models, pair (rawPrime d h l x) (fun z => Y x z ^ 2) ≤ D := by
  obtain ⟨A,_,h₁⟩ := o.raw_moment hd hh (by decide : 2 ≤ 8)
  obtain ⟨B,_,h₂⟩ := hy
  refine ⟨Real.sqrt (A*B),?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  have hv : Model.size (fun z => Y x z ^ 2) ≤ B := by
    simp only [Model.size,←pow_mul]
    exact hy
  exact (le_abs_self _).trans (pair_abs_bound hx hv)

lemma small_margin {x y : ℝ} (ht : 0 < θ)
    (h : θ*x ≤ Real.sqrt (θ*(θ^2/4+3*θ^2/4)*D)+y)
    (hy : y ≤ θ^2) :
    x ≤ Real.sqrt (θ*D)+θ := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,←sq]
  refine h.trans (add_le_add ?_ hy)
  rw [show θ*(θ^2/4+3*θ^2/4)*D = θ^2*(θ*D) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

lemma Fades.threshold (hg : Fades o g₁)
    (hx : ∀ x, 0 ≤ g₀ x)
    (hm : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ᶠ x in o.models,
      θ*g₀ x ≤ Real.sqrt (θ*(θ^2/4+3*θ^2/4)*D)+g₁ x) :
    Fades o g₀ := by
  intro ε he
  obtain ⟨θ,ht,h₁,h₂⟩ := tiny_continuous (f:=fun t => Real.sqrt (t*D)+t)
    (by fun_prop) (by simp) he
  filter_upwards [hg _ (pow_pos ht 2),hm θ ht h₁] with x h₀ h
  rw [abs_of_nonneg (hx x)]
  exact (small_margin ht h (le_of_abs_le h₀)).trans h₂


end
end Linnik2.Cubes.Full.Half

end

/- MergeCollapse -/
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

theorem Profile.collapse (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hZ : DeepShape o d t Y') (hy : ∀ x z, 0 ≤ Y' x z) (hz : HasMoment o Y' 4)
    (hf : Fades o (overlap Y (forward d j Y'))) :
    Fades o (overlap (rawPrime d (h+j) l) Y') := by
  have hj : 0 < h+j := by omega
  obtain ⟨D,hD⟩ := o.mixed_bound hd hj hz
  have hc := hf.sieve_pair hY.pos hy hd hh ht (hY.smooth.deep hd) hY.eighth hZ
  refine hc.threshold (D:=D) (fun x => expect_nonneg fun z _ =>
    mul_nonneg (primeRay_pos ..) (hy x z)) ?_
  intro θ hθ h₀
  filter_upwards [hY.gate θ hθ.le h₀ _ (show 0 < 3*θ^2/4 by positivity),hD,o.span hd]
    with x hx ho hp
  let : NeZero (span d x.modulus) := ⟨hp.ne'⟩
  have hm := margin (a:=ray x.modulus d h) (b:=ray x.modulus d (h+j))
    (classPrime_pos l x) (hY.pos x) (hy x) hθ.le hx ho
  rw [pair_adj,pair_symm] at hm
  exact hm

theorem Profile.triple_double (hY : Profile o d h Y) (hZ : Profile o d t Y')
    (hA : Profile o d (h+j) Y₀)
    (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (hj : 0 < j)
    (hf : Fades o (triple d j α₀ (rawPrime d h l) (rawPrime d t l))) :
    Fades o (overlap Y₀ (opposite α₀ Y')) := by
  have hr := hZ.smooth.opposite_deep hd α₀
  have h' := hY.endpoints hZ hd hh ht hj hf
  have h₁ := hY.collapse (j:=j) hd hh ht hr (fun x z => hZ.pos x _)
    ((hZ.moment (by decide : 4 ≤ 8)).opposite α₀) h'
  exact hA.replace hd (by omega) hd ht hr h₁


end
end Linnik2.Cubes.Full.Half

end

/- JetSite -/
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

lemma broad_amp (hd : 0 < d) (hW : 0 < W) :
    ∀ᶠ N : ℕ in atTop, Shell.euler (primes (broadY N))/(↑(d*span d (W*N):ℕ):ℝ) ≤ ampPrice := by
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp broad_grows
  filter_upwards [h₁.eventually euler_range,broad_grows.eventually_ge_atTop 1,broad_bounds,
    (dilation hW).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hy hb h
  have hh : broadY N ≤ W*N := hb.2.1.trans (Nat.le_mul_of_pos_left N hW)
  have hx := (log_le_log (by positivity) (Nat.cast_le.mpr hh :
    (broadY N:ℝ) ≤ (↑(W*N:ℕ):ℝ))).trans (span_lower d (W*N) hd h)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hd h)),Nat.cast_mul]
  exact hN.2.trans ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq (by unfold ampPrice;ring))

namespace Setting
def rate (p₀ : Setting) (i : ℕ) := (p₀.width:ℝ)*Bins.carry i

lemma affordable (p₀ : Setting) :
    ∀ᶠ i : ℕ in atTop, p₀.first ≤ i ∧ p₀.rate i ≤ 0.01 :=
  (eventually_ge_atTop _).and ((Hybrid.carry_limit p₀.width).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<0.01)))

def jetCost (i r : ℕ) :=
  Bins.Jet.bound (Fin r) i (2*uniformK*exp (40*i))+2

lemma jet_site (hi : p₀.first ≤ i) (hc : p₀.rate i ≤ 0.01) (hr : r ≤ 8)
    (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Strong.Jet.Local (Fin r) (p₀.leftPart i (band B (broadY N)) (broadY N)) N (jetCost i r) := by
  have hg := p₀.fit_tail hi
  filter_upwards [broad_bounds,eventually_ge_atTop 1,broad_grows.eventually (hg.ratio _ hB)]
    with N hy hn hm
  intro _
  let z := ⌊(broadY N:ℝ)^(p₀.rate i)⌋₊
  have hz : z^(4*Fintype.card (Fin r)) ≤ N := by
    rw [Fintype.card_fin]
    have hh : 0 ≤ p₀.rate i := hg.pos
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le (by positivity :
      (0:ℝ) ≤ (broadY N:ℝ)^(p₀.rate i))).trans
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hy.2.1) hh)) _).trans ?_
    rw [←rpow_mul_natCast (Nat.cast_nonneg _)]
    apply rpow_le_self_of_one_le (by exact_mod_cast hn)
    have h : (↑(4*r:ℕ):ℝ) ≤ 32 := by exact_mod_cast (by omega : 4*r ≤ 32)
    exact (mul_le_mul hc h (by positivity) (by norm_num)).trans (by norm_num)
  have hy' : 1 ≤ broadY N := le_trans (by decide) hy.1
  exact Strong.Jet.local_estimate p₀.pos (zero_le_one.trans hg.cost)
    (fun A h => Nat.le_floor (hg.bounds _ _ hy' (fun p => top p) A h)) rfl hz hm

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- JetMarginal -/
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

theorem Setting.jet_moment (hi : p₀.first ≤ i) (hc : p₀.rate i ≤ 0.01)
    (hd : 0 < d) (hh : 0 < h) (hr : r ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      marginal d h r (p₀.narrow i n N) ≤ C := by
  obtain ⟨q,hq,h₀⟩ := ((Strong.rows_ready (by decide : 0 < 16)).and
    (eventually_ge_atTop (2*h))).exists
  let U := (d:ℝ)^r * (jetCost i r*(2:ℝ)^r * Strong.budget q.factorial r ampPrice)
  refine ⟨|U|+1,by positivity,fun n => ?_⟩
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have ht := dilation hw
  have hl : Tendsto (fun X => d*span d X) atTop atTop := (dilation hd).comp (span_grows hd)
  filter_upwards [ht.eventually (hl.eventually hq),broad_amp hd hw,
    ht.eventually (amp_inside hd (2*h)),ht.eventually (span_capacity hd),
    broad_grows.eventually_ge_atTop (wheel n.factorial),jet_site hi hc hr hb,
    ht.eventually ((span_grows hd).eventually_ge_atTop 1)] with N h₁ h₂ h₃ h₄ h₅ hj hs
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (d*span d (wheel n.factorial*N)) := ⟨(Nat.mul_pos hd (NeZero.pos _)).ne'⟩
  have hx := h₄.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hd) 2))
  have hz := Strong.Jet.full_moment h₁ (Nat.mul_pos (by decide : 0 < 2) hh) h₀
    ampPrice_pos h₂ (by omega : 2*r ≤ 16) h₃ hx hb h₅ hj
  have hp (x) : 0 ≤ p₀.narrow i n N x := mul_nonneg (scale_nn ..)
    (div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band ..).law hj.zero)))
  have hu : U ≤ |U|+1 := (le_abs_self U).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hu)
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (shift_positive _ hp _) (sparse_major hd hp h x) r


end
end Linnik2.Cubes.Full.Half

end

/- LaneDuo -/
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
variable {t : ℕ} {a₁ : I → ℕ}

def Woven (a : I → ℕ) (d k n : ℕ) (D : ℝ) (v : ZMod X → ℝ) :=
  ∃ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) ∧
    ∃ χ ∈ Cube (ZMod X) D, Invariant (wheel n.factorial) χ ∧
      v = χ*weave d (k:=k) (fun i _ => a i) u

abbrev Duo (a : I → ℕ) (n d k : ℕ) (v : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  Allow n d k (fun i : Bool × I => fun _ => a i.2) v ε

variable [NeZero X]

omit [DecidableEq I] in
lemma Duo.mixed (hc : Duo a₁ n d k v ε)
    (hR : 0 < R) (hf : Woven a₁ d k n R f) (hg : Woven a₁ d k n R g) :
    Damped (wheel n.factorial) v f g (R*(R*ε)) := by
  obtain ⟨u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨v',hv,ψ,hψ,hψ',rfl⟩ := hg
  have hh : Damped (wheel n.factorial) v (weave d (k:=k) (fun i _ => a₁ i) u)
      (weave d (k:=k) (fun i _ => a₁ i) v') ε := by
    apply damped_of_unit
    intro s t w hw hw'
    let z (p : Bool × I) (x : ZMod X) := if p.1 then u p.2 (x+s) else v' p.2 (x+t)
    have h₂ := hc z (fun p x => by unfold z;split;exact hu _ _;exact hv _ _) w hw hw'
    simpa only [Model.pair,Pi.mul_apply,weave,Fintype.prod_prod_type,Fintype.prod_bool,z,
      ↓reduceIte,Bool.false_eq_true,full_move] using h₂
  exact ((hh.product hχ hχ' hR).flip.product hψ hψ' hR).flip

omit [DecidableEq I] in
lemma Duo.square [NeZero (span d X)] (hc : Duo a₁ n d k v ε)
    (hR : 0 < R) (hf : Woven a₁ d k n R f) (hg : Woven a₁ d k n R g) (b : ℕ) :
    |wsize v (shift (ray X d b) (f-g))| ≤ 4*R^2*ε := by
  have F := (hc.mixed hR hf hf).sub (hc.mixed hR hg hf)
  have G := (hc.mixed hR hf hg).sub (hc.mixed hR hg hg)
  let a := ray X d b
  exact ((((F.flip.sub G.flip).move a).flip.move a).diagonal).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- LanePad -/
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
variable {t : ℕ} {a₁ : I → ℕ}

def route (I : Type*) (h t : ℕ) (i : Option I) : ℕ := i.elim h (fun _ => t)

omit [DecidableEq I] in
lemma Stacked.leave [NeZero (span d X)] (hf : Stacked I d t k n R f) (h : ℕ) :
    Woven (route I h t) d k n R f := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  let v (i : Option I) : ZMod X → ℝ := i.elim 1 u
  refine ⟨v,fun i x => ?_,_,hχ,hi,?_⟩
  · cases i
    · exact abs_one.le
    exact hu _ _
  funext x
  simp [Pi.mul_apply,weave,Fintype.prod_option,v,route,fullTest,probeList,expect_const univ_nonempty]

omit [DecidableEq I] in
lemma Stacked.enter [NeZero (span d X)] (hf : Stacked Unit d h k n R f) (t : ℕ) :
    Woven (route I h t) d k n R f := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  let v (i : Option I) : ZMod X → ℝ := i.elim (u ()) (fun _ => 1)
  refine ⟨v,fun i x => ?_,_,hχ,hi,?_⟩
  · cases i
    · exact hu _ _
    exact abs_one.le
  funext x
  simp [Pi.mul_apply,weave,Fintype.prod_option,v,route,fullTest,probeList,expect_const univ_nonempty]

omit [DecidableEq I] in
lemma Affordable.twin (ha : Affordable I n N d k h Z R δ)
    (hh : 0 < h) (hn : h ≤ n) (ht : 0 < t) (htn : t ≤ n)
    (hf : Stacked I d t k n R F) (hg : Stacked I d h k n R G)
    (he : wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ) (u : ZMod N) :
    wsize Z (shift (ray _ d h) (F-G)) ≤ δ+δ ∧
    wsize (moveBy (up (wheel n.factorial) u) Z) (shift (ray _ d h) (F-G)) ≤ δ+δ := by
  refine ⟨(ha _ _ (hf.layer ht htn) (hg.layer hh hn)).trans (add_le_add he le_rfl),?_⟩
  rw [wsize_move,shift_move]
  refine (ha _ _ ((hf.move _).layer ht htn) ((hg.move _).layer hh hn)).trans ?_
  rw [←shift_move,wheel_move]
  exact add_le_add he le_rfl


end
end Linnik2.Cubes.Full.Half

end

/- LaneTrial -/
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
variable {t : ℕ} {a₁ : I → ℕ}

omit [DecidableEq I] in
lemma lane_trial [NeZero (span d (wheel n.factorial*N))]
    (z : ZMod N) (hh : 0 < h) (hn : h ≤ n) (ht : 0 < t) (htn : t ≤ n)
    (hz : ∀ x, 0 ≤ Z x)
    (hm : (𝔼 x, Z x) ≤ 4) (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (ha : Affordable I n N d k h Z' R δ)
    (hc : Credit Unit n d k h (duplex n.factorial Z z) ε)
    (hc' : Duo (route I h t) n d k (duplex n.factorial Z' z) σ)
    (hR : 1 ≤ R) (hf : Stacked I d t k n 1 F)
    (hg : Stacked I d h k n R G) (hg' : Stacked Unit d h k n R G)
    (he : wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ) :
    |Model.pair (duplex n.factorial Z z) (shift (ray _ d h) F)| ≤ invoice R D δ ε σ := by
  have hr := zero_lt_one.trans_le hR
  have hs := duplex_delta z hz hD hu
    ((le_abs_self _).trans (hc'.square hr ((hf.grow hR).leave h) (hg'.enter t) h))
    (ha.twin hh hn ht htn (hf.grow hR) hg he z)
  rw [map_sub] at hs
  exact debit (Credit.mass z hz hm hc) hs (hc.linear hr hg' h)


end
end Linnik2.Cubes.Full.Half

end

/- LanePlan -/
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
variable {t : ℕ} {a₁ : I → ℕ}

def LiftPlan (I : Type*) [Fintype I] (n N d k h t : ℕ) [NeZero N] (R δ : ℝ) :=
  ∀ F : Dom n N → ℝ, Stacked I d t k n 1 F →
  ∃ G, Stacked I d h k n R G ∧ Stacked Unit d h k n R G ∧
    wsize (omegaW n.factorial) (shift (ray _ d h) (F-G)) ≤ δ

lemma lift_stack [Nonempty I] (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      LiftPlan I n N d k h t R ε := by
  obtain ⟨D,hD,h₀⟩ := project_mask hd hk hd hh he k
  obtain ⟨r,hr⟩ := h₀.exists
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  filter_upwards [hr,eventually_ge_atTop t,eventually_ge_atTop r] with n hn hl hrn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hS
  intro _ F hf
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  obtain ⟨g,hg,v,hv,hv',he'⟩ := hN (fun _ _ => t) (fun _ _ => ht) (fun _ _ => hl)
    u hu χ hχ hi
  have hi' := inv_widen (wheel_chain hrn) hv'
  refine ⟨_,?_,?_,he'⟩
  · exact (stacked_stride hD k hg hv hi').grow (le_max_right _ _)
  · exact (stacked_stride hD k hg hv hi').grow (le_max_right _ _)

def TwinPass (I : Type*) [Fintype I] (n N d k h t : ℕ) [NeZero N]
    (ℓ : Fin k → ℕ) (Z : Dom n N → ℝ) (ε : ℝ) :=
  ∃ ρ, Pays n N k ε ρ ∧ ∀ z, ∀ F : Dom n N → ℝ, Stacked I d t k n 1 F →
    |Model.pair (twinWeight n N ℓ Z z) (shift (ray _ d h) F)| ≤ ρ z

omit [DecidableEq I] in
theorem LiftPlan.panel [NeZero (span d (wheel n.factorial*N))] [NeZero (seats n N)]
    (hp : LiftPlan I n N d k h t R δ) (hh : 0 < h) (hn : h ≤ n)
    (ht : 0 < t) (htn : t ≤ n) (hz : ∀ x, 0 ≤ Z x)
    (hm : (𝔼 x, Z x) ≤ 4) (hD : 1 ≤ D) (hu : ∀ x, Z x ≤ D*Z' x)
    (ha : Affordable I n N d k h Z' R δ)
    (hc : ∃ ρ, Pays n N k (δ/(4*R^2)) ρ ∧ ∀ z,
      Credit Unit n d k h (twinWeight n N ℓ Z z) (ρ z))
    (hc' : ∃ τ, Pays n N k (δ/(4*R^2)) τ ∧ ∀ z,
      Duo (route I h t) n d k (twinWeight n N ℓ Z' z) (τ z))
    (hR : 1 ≤ R) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : δ+Real.sqrt (17*(D^2*(9*δ))) ≤ ε) :
    TwinPass I n N d k h t ℓ Z ε := by
  obtain ⟨ρ,hρ,hρ'⟩ := hc
  obtain ⟨τ,hτ,hτ'⟩ := hc'
  refine ⟨_,invoice_pays hR hd hd' hρ hτ he,?_⟩
  intro z F hf
  obtain ⟨G,hg,hg',he'⟩ := hp F hf
  exact lane_trial _ hh hn ht htn hz hm hD hu ha (hρ' z) (hτ' z) hR hf hg hg' he'


end
end Linnik2.Cubes.Full.Half

end

/- LaneCross -/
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
variable {t : ℕ} {a₁ : I → ℕ}

namespace Setting
theorem cross_pass [Nonempty I] (hi : Serves (Option Unit) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (ht' : 0 < t) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hk' : 2*exponent (Vertex (Option (Bool × Option I))) < k)
    (hu : 2*exponent (Vertex (Option Unit)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ ℓ : Fin k → ℕ, Side n ℓ → TwinPass I n N d k h t ℓ (p.narrow i n N) ε := by
  obtain ⟨j,⟨_,hA⟩,⟨_,hB⟩,hij⟩ := ((p.arbitrary (Bool × I)).and
    ((p.arbitrary (Option (Bool × Option I))).and (eventually_ge_atTop i))).exists
  obtain ⟨δ,hδ,hδ',hprice⟩ := tiny_continuous
    (f:=fun t => t + Real.sqrt (17*((fee j)^2*(9*t)))) (by fun_prop) (by simp) he
  obtain ⟨R,hR,hP⟩ := lift_stack hd hh ht' hk hδ
  have hr := zero_lt_one.trans_le hR
  have h₀ : 0 < δ/(4*R^2) := by positivity
  have h₁ := subfee hR hδ'
  filter_upwards [hP,hi.mass_bound,hi.nn,hA.error hd hk hδ hr h,
    hi.rescaled hd hu h₀ h₁,hB.rescaled hd hk' h₀ h₁,eventually_ge_atTop h,eventually_ge_atTop t]
      with n hn hm hp ha hc hb hl ht0
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm,hp,ha,hc,hb,p.narrow_le hij n,ht.eventually
    ((span_grows hd).eventually_ge_atTop 1),ht.eventually
    ((span_grows (Nat.factorial_pos n)).eventually_ge_atTop 1)]
      with N hN hM hY hA' hC hB' hW hS hT
  intro _ ℓ hℓ
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (seats n N) := ⟨Nat.ne_of_gt hT⟩
  exact LiftPlan.panel hN hh hl ht' ht0 hY (from_mass hM) (fee_ge_one j) hW hA'
    (hC ℓ hℓ (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hl))
    (hB' ℓ hℓ (fun z _ => route I h t z.2)
      (fun z _ => by cases z.2; exact hh; exact ht') (fun z _ => by cases z.2; exact hl; exact ht0))
    hR hδ.le hδ' hprice

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- LaneTwist -/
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
variable {t : ℕ} {a₁ : I → ℕ}

variable {u : RangeX n N d → Dom n N → ℝ}

omit [DecidableEq I] in
theorem TwinPass.drift_sq [NeZero (span d (wheel n.factorial*N))]
    (hp : TwinPass (Bool × I) n N d k h t ℓ Z ε)
    (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ)
    (hf : Stacked I d t k n 1 F) (hu : ∀ j x, |u j x| ≤ 1) :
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

omit [DecidableEq I] in
theorem TwinPass.small [NeZero (span d (wheel n.factorial*N))]
    (hp : TwinPass (Bool × I) n N d k h t ℓ Z (ε^2))
    (he : 0 < ε) (hz : NeutralOn n.factorial Z) (hℓ : Side n ℓ)
    (hf : Stacked I d t k n 1 F) (hu : ∀ j x, |u j x| ≤ 1)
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


variable {ψ : RangeX n N d → Dom n N → ℝ}
omit [DecidableEq I] in
lemma lift_along [NeZero b] [NeZero (span d (wheel n.factorial*N))]
    (hp : ∀ ℓ : Fin k → ℕ, Side n ℓ → TwinPass (Bool × I) n N d k h t ℓ Z (ε^2))
    (he : 0 < ε) (hz : NeutralOn n.factorial Z)
    (hf : Stacked I d t k n 1 F) (hu : ∀ j x, |u j x| ≤ 1)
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

/- LaneCompare -/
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
variable {t : ℕ} {a₁ : I → ℕ}

def lanes (I : Type*) [Fintype I] [DecidableEq I] :=
  2*exponent (Vertex (Option (Bool × Option I)))

namespace Setting
theorem lane_compare [Nonempty I] (hi : Serves (Option Unit) (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (ht₀ : 0 < t) (hk : 2*exponent (Vertex (Bool × Bool × I)) < k)
    (hk' : lanes (Bool × I) < k)
    (ht : 2*exponent (Vertex (Option Unit)) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ F : Dom n N → ℝ, Stacked I d t k n 1 F →
    ∀ q : ℕ, 0 < q → q ≤ n →
    ∀ u : RangeX n N d → Dom n N → ℝ, (∀ j x, |u j x| ≤ 1) →
    ∀ ψ : RangeX n N d → Dom n N → ℝ, (∀ j, ψ j ∈ Cube (Dom n N) 1) →
    (∀ j, Invariant (wheel n.factorial) (ψ j)) →
      |along (p.narrow i n N-omegaW n.factorial) (ray _ d h) F
        (fun j => ψ j * strideTest _ d k q (u j))| ≤ ε := by
  have h₀ := half_pos he
  filter_upwards [cross_pass hi hd hh ht₀ hk hk' ht (pow_pos h₀ 2),hi.mass_bound,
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
  have h₁ := lift_along hN h₀ hz hf hu hv hv' hd hb.symm hq hq'
  have h₂ := along_price (ray _ d h) hM hf.bound hv (fun j => hX.2.2 q (u j) (hu j))
  exact h₂.trans ((add_le_add h₁ le_rfl).trans_eq (by ring))

end Setting

end
end Linnik2.Cubes.Full.Half

end

/- BankBase -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

inductive Built (n d h k j : ℕ) : (ZMod X → ℝ) → ℝ → Prop
  | atom {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
    (hχ : χ ∈ Cube (ZMod X) 1) (hi : Invariant (wheel n.factorial) χ)
    (hu : ∀ i, u i ∈ Cube (ZMod X) 1) : Built n d h k j (χ*tower d k h u) 1
  | plus {g g' : ZMod X → ℝ} {a b : ℝ}
    (hg : Built n d h k j g a) (hg' : Built n d h k j g' b) :
    Built n d h k j (g+g') (a+b)
  | scale {g : ZMod X → ℝ} {a : ℝ} (s : ℝ) (hg : Built n d h k j g a) :
    Built n d h k j (s • g) (|s| * a)

lemma Built.nn (hf : Built n d h k j f A) : 0 ≤ A := by
  induction hf <;> positivity

variable [NeZero X]

def Bill (n d h k j : ℕ) (v : ZMod X → ℝ) (ε : ℝ) :=
  ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ →
  ∀ u : Bool × Fin j → ZMod X → ℝ, (∀ i, u i ∈ Cube (ZMod X) 1) →
    |pair v (χ*weave d (k:=k) (fun _ _ => h) u)| ≤ ε

lemma Bill.product (hv : Bill n d h k j v ε) {u u' : Fin j → ZMod X → ℝ}
    (hχ : χ ∈ Cube (ZMod X) 1) (hi : Invariant (wheel n.factorial) χ)
    (hu : ∀ i, u i ∈ Cube (ZMod X) 1)
    (hψ : ψ ∈ Cube (ZMod X) 1) (hi' : Invariant (wheel n.factorial) ψ)
    (hu' : ∀ i, u' i ∈ Cube (ZMod X) 1) :
    |pair v ((χ*tower d k h u)*(ψ*tower d k h u'))| ≤ ε := by
  let z (i : Bool × Fin j) := if i.1 then u i.2 else u' i.2
  have hz (i : Bool × Fin j) : z i ∈ Cube (ZMod X) 1 := by
    unfold z
    split
    · exact hu _
    · exact hu' _
  have hh := hv _ (by simpa only [one_mul] using cube_mult hχ hψ) (inv_times hi hi') z hz
  rw [mul_mul_mul_comm]
  have hid : tower d k h u * tower d k h u' = weave d (k:=k) (fun _ _ => h) z := by
    funext x
    rw [Pi.mul_apply,tower,tower,weave,Fintype.prod_prod_type,Fintype.prod_bool]
    rfl
  rwa [hid]

lemma Bill.bilinear (hv : Bill n d h k j v ε)
    (hf : Built n d h k j f A) (hg : Built n d h k j g E) :
    |pair v (f*g)| ≤ A*E*ε := by
  have aux {a b c : ZMod X → ℝ} : pair v ((a+b)*c) = pair v (a*c) + pair v (b*c) := by
    simp only [Model.pair,add_mul,Pi.add_apply,mul_add,expect_add_distrib]
  induction hf with
  | plus _ _ h₁ h₂ =>
    rw [aux,add_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  | scale s _ ih =>
    rw [smul_mul_assoc,pair_right,abs_mul,mul_assoc (|s|),mul_assoc (|s|)]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | atom hχ hi hu =>
    rw [one_mul]
    induction hg with
    | atom hψ hi' hu' => rw [one_mul];exact hv.product hχ hi hu hψ hi' hu'
    | plus _ _ h₁ h₂ =>
      rw [mul_comm,aux,mul_comm _ (_ * tower _ _ _ _),mul_comm _ (_ * tower _ _ _ _),add_mul]
      exact (abs_add_le ..).trans (add_le_add h₁ h₂)
    | scale s _ ih =>
      rw [mul_smul_comm,pair_right,abs_mul,mul_assoc (|s|)]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- BankNear -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

def Near [NeZero X] (n d h k j : ℕ) (f : ZMod X → ℝ) (A ε : ℝ) :=
  ∃ g, Built n d h k j g A ∧ wsize (ridge n X d h) (f-g) ≤ ε

variable [NeZero X]

lemma ridge_nn (n X d h : ℕ) (x : ZMod X) : 0 ≤ ridge n X d h x :=
  zero_le_one.trans (ridge_pos n X d h x)

lemma Near.plus (hf : Near n d h k j f A (ε/4)) (hg : Near n d h k j g E (ε/4)) :
    Near n d h k j (f+g) (A+E) ε := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨_,hu.plus hv,?_⟩
  have hp := wsize_path (ridge_nn n X d h) (f+g) (u+g) (u+v)
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub] at hp
  exact hp.trans (by linarith only [he,he'])

lemma Near.scale (s : ℝ) (hf : Near n d h k j f A δ) (hs : s^2*δ ≤ ε) :
    Near n d h k j (s • f) (|s| * A) ε := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,hu.scale s,le_trans (b:=s^2*wsize (ridge n X d h) (f-u)) ?_
    ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans hs)⟩
  rw [←smul_sub,wsize,wsize,mul_expect]
  exact le_of_eq (expect_congr rfl fun x _ => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm])

lemma Near.path (hf : Near n d h k j f A (ε/4))
    (hg : wsize (ridge n X d h) (g-f) ≤ ε/4) :
    Near n d h k j g A ε := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨_,hu,(wsize_path (ridge_nn n X d h) g f u).trans (by linarith only [he,hg])⟩

lemma Near.base {u : Fin j → ZMod X → ℝ}
    (hχ : χ ∈ Cube (ZMod X) 1) (hi : Invariant (wheel n.factorial) χ)
    (hu : ∀ i, u i ∈ Cube (ZMod X) 1) (he : 0 < ε) :
    Near n d h k j (MixPower d h k 0 χ f u) 1 ε := by
  rw [MixPower,pow_zero,one_mul]
  exact ⟨_,.atom hχ hi hu,by simpa [wsize] using he.le⟩

omit [NeZero X] in
lemma append_cube (hg : g ∈ Cube (ZMod X) A) (hA : 0 < A)
    {u : Fin j → ZMod X → ℝ} (hu : ∀ i, u i ∈ Cube (ZMod X) 1) :
    ∀ i, (Fin.cons (A⁻¹ • g) u : Fin (j+1) → ZMod X → ℝ) i ∈ Cube (ZMod X) 1 := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hA)]
    exact (inv_mul_le_iff₀ hA).mpr (by rw [mul_one];exact cube.mp hg _)
  | succ i => rw [Fin.cons_succ];exact hu i


end
end Linnik2.Cubes.Full.Half

end

/- BankAdvance -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

theorem approx_mixed (k t r : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D) (he : 0 < ε) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ →
      ∀ f ∈ Cube (ZMod X) D, ∀ u : Fin r → ZMod X → ℝ, (∀ i, u i ∈ Cube (ZMod X) 1) →
        Near n d h k (t+r) (MixPower d h k t χ f u) A ε := by
  induction t generalizing r ε with
  | zero =>
    rw [zero_add]
    refine ⟨1,Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_⟩
    intro _ _ _ hχ hi _ _ _ hu
    exact Near.base hχ hi hu he
  | succ t ih =>
    let δ := ε/4/(D^t)^2
    have hδ : 0 < δ := by unfold δ;positivity
    obtain ⟨A,hA,h₁⟩ := ray_image k hd hh hD hδ
    obtain ⟨q,hq⟩ := h₁.exists
    obtain ⟨E,hE⟩ := ih (r+1) (show 0 < ε/4/A^2 by positivity)
    rw [show t.succ+r=t+(r+1) by omega]
    refine ⟨|A| * E,?_⟩
    filter_upwards [hE,eventually_ge_atTop q] with n hn hqn
    filter_upwards [hn,hq n hqn,(span_grows hd).eventually_ge_atTop 1] with X hX hN hx
    intro _ hw χ hχ hi f hf u hu
    let : NeZero (span d X) := ⟨by omega⟩
    obtain ⟨g,hg,v,hv,hv',hv''⟩ := hN hw f hf
    have hc := hX hw _ (by simpa only [one_mul] using cube_mult hχ hv)
      (inv_times hi (inv_widen (wheel_chain hqn) hv')) f hf _ (append_cube hg hA hu)
    have ha := Near.scale A hc (le_of_eq (mul_div_cancel₀ (ε/4) (pow_ne_zero 2 hA.ne')))
    rw [←mix_scale,smul_inv_smul₀ hA.ne'] at ha
    apply ha.path
    rw [mix_extend]
    refine (wsize_mult (ridge_nn n X d h) (MixPower.cube_bound (d:=d) k t h hχ hf hu) _).trans
      ((mul_le_mul_of_nonneg_left hv'' (sq_nonneg _)).trans_eq ?_)
    exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- BankStable -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable {Φ Ψ : ℝ → ℝ → ℝ → ℝ}

def Pattern (d h : ℕ) (Φ : ℝ → ℝ → ℝ → ℝ) (χ ψ f : ZMod X → ℝ) (x : ZMod X) :=
  Φ (χ x) (ψ x) (shift (-(ray X d h)) f x)

def Stable (d h : ℕ) (D : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∃ A : ℝ,
  ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ →
    ∀ ψ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) ψ →
    ∀ f ∈ Cube (ZMod X) D, Near n d h k j (Pattern d h Φ χ ψ f) A ε

lemma Stable.plus (hΦ : Stable d h D Φ) (hΨ : Stable d h D Ψ) :
    Stable d h D (fun a b t => Φ a b t + Ψ a b t) := by
  intro ε he
  filter_upwards [hΦ _ (show 0 < ε/4 by positivity),hΨ _ (show 0 < ε/4 by positivity)]
    with j h₁ h₂
  intro k
  obtain ⟨A,ha⟩ := h₁ k
  obtain ⟨E,hb⟩ := h₂ k
  refine ⟨A+E,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  filter_upwards [hn,hn'] with X hX hX'
  intro _ hw χ hχ hi ψ hψ hi' f hf
  exact (hX hw χ hχ hi ψ hψ hi' f hf).plus (hX' hw χ hχ hi ψ hψ hi' f hf)

lemma Stable.scale (c : ℝ) (hΦ : Stable d h D Φ) :
    Stable d h D (fun a b t => c * Φ a b t) := by
  intro ε he
  let δ := ε/(c^2+1)
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [hΦ _ hδ] with j h₁
  intro k
  obtain ⟨A,ha⟩ := h₁ k
  refine ⟨|c| * A,?_⟩
  filter_upwards [ha] with n hn
  filter_upwards [hn] with X hX
  intro _ hw χ hχ hi ψ hψ hi' f hf
  have hh : c^2*δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  exact Near.scale c (hX hw χ hχ hi ψ hψ hi' f hf) hh

lemma stable_mono (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (t : ℕ) (F : ℝ → ℝ → ℝ) (hF : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |F a b| ≤ 1) :
    Stable d h D (fun a b x => F a b * x ^ t) := by
  intro ε he
  filter_upwards [eventually_ge_atTop t] with j hj
  intro k
  obtain ⟨A,hA⟩ := approx_mixed k t (j-t) hd hh hD he
  rw [Nat.add_sub_of_le hj] at hA
  refine ⟨A,?_⟩
  filter_upwards [hA] with n hn
  filter_upwards [hn,(span_grows hd).eventually_ge_atTop 1] with X hX hs
  intro _ hw χ hχ hi ψ hψ hi' f hf
  let : NeZero (span d X) := ⟨by omega⟩
  let μ (x : ZMod X) := F (χ x) (ψ x)
  have hv : μ ∈ Cube (ZMod X) 1 := cube.mpr fun x =>
    hF _ _ (cube.mp hχ x) (cube.mp hψ x)
  have hv' : Invariant (wheel n.factorial) μ := by
    intro x y
    simp only [μ,hi x y,hi' x y]
  have ht := hX hw μ hv hv' f hf (fun _ => 1) (fun _ => cube.mpr (fun _ => by simp))
  rw [MixPower,tower_one,mul_one] at ht
  exact ht


end
end Linnik2.Cubes.Full.Half

end

/- BankPoly -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable {Φ Ψ : ℝ → ℝ → ℝ → ℝ}

theorem stable_power (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (m t : ℕ) (F : ℝ → ℝ → ℝ) (hF : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |F a b| ≤ 1) :
    Stable d h D (fun a b x => F a b * (a+b*x)^m * x ^ t) := by
  induction m generalizing t F with
  | zero =>
    simpa only [pow_zero,mul_one] using stable_mono hd hh hD t F hF
  | succ m ih =>
    have h₁ := ih t (fun a b => F a b * a) fun a b ha hb => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (hF a b ha hb)
    have h₂ := ih (t+1) (fun a b => F a b * b) fun a b ha hb => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (hF a b ha hb)
    have he : (fun a b x : ℝ => F a b * (a+b*x)^m.succ * x^t) =
        fun a b x => F a b * a * (a+b*x)^m * x^t + F a b * b * (a+b*x)^m * x^(t+1) := by
      funext a b x
      rw [pow_succ,pow_succ]
      ring
    rw [he]
    exact h₁.plus h₂

theorem stable_poly (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (p : Polynomial ℝ) : Stable d h D (fun a b x => p.eval (a+b*x)) := by
  induction p using Polynomial.induction_on' with
  | monomial t c =>
    have ht := stable_power hd hh hD t 0 (fun _ _ => 1) (by intros;norm_num)
    simpa only [Polynomial.eval_monomial,one_mul,pow_zero,mul_one] using ht.scale c
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.plus hq


end
end Linnik2.Cubes.Full.Half

end

/- BankContinuous -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable {Φ Ψ : ℝ → ℝ → ℝ → ℝ}

theorem stable_continuous (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    {G : ℝ → ℝ} (hc : Continuous G) : Stable d h D (fun a b x => G (a+b*x)) := by
  intro ε he
  obtain ⟨δ,hδ,_,hc'⟩ := tiny_continuous (f:=fun t => 2*t^2)
    (by fun_prop) (by norm_num) (show 0 < ε/4 by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-(1+D)) (1+D) G hc.continuousOn δ hδ
  filter_upwards [stable_poly hd hh hD p _ (show 0 < ε/4 by positivity)] with j hj
  intro k
  obtain ⟨A,hA⟩ := hj k
  refine ⟨A,?_⟩
  filter_upwards [hA] with n hn
  filter_upwards [hn,(span_grows hd).eventually_ge_atTop 1] with X hX hs
  intro _ hw χ hχ hi ψ hψ hi' f hf
  let : NeZero (span d X) := ⟨by omega⟩
  apply (hX hw χ hχ hi ψ hψ hi' f hf).path
  apply le_trans _ ((congrArg (· * δ^2) (ridge_mean (d:=d) hw h)).le.trans hc')
  refine wsize_bounded (ridge_nn n X d h) (cube.mpr ?_)
  intro x
  rw [Pi.sub_apply,Pattern,Pattern,abs_sub_comm]
  apply le_of_lt (hp _ _)
  apply abs_le.mp
  exact (abs_add_le ..).trans (add_le_add (cube.mp hχ x)
    (by simpa only [Pi.mul_apply,one_mul] using cube.mp (cube_mult hψ
      (cube_shift (-(ray X d h)) hf)) x))


end
end Linnik2.Cubes.Full.Half

end

/- BankBill -/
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
variable {Y Y' : FieldAt}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable {o : Run s (k+1) l η}

theorem Profile.bill (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h)
    [NeZero j] (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, Bill x.level d h K j (rawPrime d h l x-Y x) ε := by
  have hm := o.access (masked_test w (k+1) hd hk hd hh (half_pos he))
  filter_upwards [hm,o.tends.eventually_ge_atTop h,o.span hd,hY.error _ (half_pos he)]
    with x hx hn h₀ hc
  let : NeZero (span d x.modulus) := ⟨h₀.ne'⟩
  intro χ hχ hi u hu
  let a : Bool × Fin j → Fin K → ℕ := fun _ _ => h
  have hv : χ*weave d a u ∈ Cube x.Space 1 := by
    simpa only [one_mul] using cube_mult hχ (weave_bound (b:=d) a (fun i => cube.mp (hu i)))
  have h₁ := hx a (fun _ _ => hh) (fun _ _ => hn) u (fun i => cube.mp (hu i)) χ hχ hi
  rw [Sample.err,error_adj] at h₁
  have h₂ := physical (g:=rawTrace d h l x - Y x) hv
  rw [pair_symm,one_mul] at h₂
  have heq : pair (rawPrime d h l x - Y x) (χ*weave d a u) =
      pair (rawPrime d h l x - rawTrace d h l x) (χ*weave d a u) +
      pair (rawTrace d h l x - Y x) (χ*weave d a u) := by
    simp only [pair_sub]
    ring
  change |pair (rawPrime d h l x - Y x) (χ*weave d a u)| ≤ ε
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add h₁ (h₂.trans hc)).trans_eq (add_halves _))

def atRay (d h : ℕ) (Y : Stream) : FieldAt := fun x =>
  shift (-(ray _ d h)) (Y x.level x.period)

def Setting.owed (p : Setting) (d h K j : ℕ) (ε : ℝ) (n N : ℕ) [NeZero N] :=
  Bill n d h K j (shift (-(ray _ d h)) (p.wide n N - omegaW n.factorial)) ε

theorem Setting.bill (p : Setting) (o : Run s (k+1) l η)
    (hd : 0 < d) (hh : 0 < h) [NeZero j]
    (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < K)
    (hu : 2*exponent (Vertex Unit) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, p.owed d h K j ε x.level x.period := by
  refine o.sitewise (P:=p.owed d h K j ε) ?_
  filter_upwards [p.exchange hd hh hk hu he,eventually_ge_atTop h] with n hn hhn
  filter_upwards [hn] with N hN
  intro _ χ hχ hi u hb
  rw [pair_symm,←pair_adj]
  exact hN (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hhn) u (fun i => cube.mp (hb i)) χ hχ hi


end
end Linnik2.Cubes.Full.Half

end

/- BankDelta -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable [NeZero X]

lemma wsize_taylor (v f g : ZMod X → ℝ) :
    wsize v f - wsize v g = 2*pair (v*f) (f-g) - wsize v (f-g) := by
  simp only [wsize,Model.pair,Pi.mul_apply,Pi.sub_apply,mul_expect,←expect_sub_distrib]
  exact expect_congr rfl fun _ _ => by ring

lemma wsize_above (hv : ∀ x, 0 ≤ v x) (hv' : Model.size v ≤ L)
    (hf : f ∈ Cube (ZMod X) 1) (hg : Model.size (f-g) ≤ δ) :
    wsize v f ≤ wsize v g + 2*Real.sqrt (L*δ) := by
  have hx : Model.size (v*f) ≤ L := by
    rw [mul_comm,←wsize_one]
    have ht := wsize_mult (v:=(1 : ZMod X → ℝ)) (fun _ => zero_le_one) hf v
    rw [one_pow,one_mul,wsize_one v] at ht
    exact ht.trans hv'
  have h₁ : pair (v*f) (f-g) ≤ Real.sqrt (L*δ) := Real.le_sqrt_of_sq_le
    ((expect_mul_sq_le_sq_mul_sq univ _ _).trans
      (mul_le_mul hx hg (size_nn _) ((size_nn _).trans hx)))
  linarith only [wsize_taylor v f g,wsize_nn hv (f-g),h₁]

lemma wsize_below (hv : ∀ x, 0 ≤ v x) (hv' : (𝔼 x, v x) ≤ 1)
    (hf : f ∈ Cube (ZMod X) 1) (hg : wsize v (f-g) ≤ δ) :
    wsize v g ≤ wsize v f + (2*Real.sqrt δ+δ) := by
  have hx := wsize_bounded hv hf
  rw [one_pow,mul_one] at hx
  have h₁ : -pair (v*f) (f-g) ≤ Real.sqrt δ := by
    apply Real.le_sqrt_of_sq_le
    rw [neg_sq]
    exact (wcs hv f (f-g)).trans
      ((mul_le_of_le_one_left (wsize_nn hv _) (hx.trans hv')).trans hg)
  linarith only [wsize_taylor v f g,hg,h₁]


end
end Linnik2.Cubes.Full.Half

end

/- BankCharge -/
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
variable {Y Y' : FieldAt}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable {o : Run s (k+1) l η}

variable [NeZero X]

def Charge (n d h K j : ℕ) (f g : ZMod X → ℝ) (δ : ℝ) :=
  ∀ A : ℝ, ∀ v, Built n d h K j v A → wsize f v ≤ 4.001*wsize g v + A^2*δ

lemma Bill.square (hv : Bill n d h k j (f-g) ε) (ht : Built n d h k j v A) :
    wsize f v ≤ wsize g v + A^2*ε := by
  have hc := (le_abs_self _).trans (hv.bilinear ht ht)
  rw [pair_sub] at hc
  simpa only [Model.pair,Pi.mul_apply,wsize,sq,add_comm (A*A*ε)] using
    (sub_le_iff_le_add.mp hc)

lemma charge_compose (hu : Bill n d h K j (f-v) (δ/6))
    (hw : Bill n d h K j (χ-g) (δ/6))
    (hh : ∀ x, v x ≤ 4.001*χ x) (hδ : 0 < δ) :
    Charge n d h K j f g δ := by
  intro A z hz
  have he : wsize v z ≤ 4.001*wsize χ z := wmono hh z
  linarith only [hu.square hz,hw.square hz,he,mul_nonneg (sq_nonneg A) hδ.le]

def terrain (n X d h : ℕ) := shift (-(ray X d h)) (wheelRaw n X)

omit [NeZero X] in
lemma terrain_nn (n X d h : ℕ) (x : ZMod X) : 0 ≤ terrain n X d h x :=
  shift_positive _ (raw_nn _ _) _

lemma terrain_mean [NeZero (span d X)] (hw : wheel n.factorial ∣ X) (h : ℕ) :
    (𝔼 x, terrain n X d h x) = 1 := by
  rw [terrain,shift_avg,raw_mean hw]

def testToll (L δ : ℝ) := 2*Real.sqrt (L*δ) + 4.001*(2*Real.sqrt δ+δ)

lemma Charge.local_test [NeZero (span d X)] (hw : wheel n.factorial ∣ X)
    (hc : Charge n d h K j f (terrain n X d h) δ) (hf : ∀ x, 0 ≤ f x)
    (h₀ : Model.size f ≤ L) (hv : v ∈ Cube (ZMod X) 1) (hg : Near n d h K j v A ε) :
    wsize f v ≤ 4.001*wsize (terrain n X d h) v + testToll L ε + A^2*δ := by
  obtain ⟨G,hG,hε⟩ := hg
  have hs : Model.size (v-G) ≤ ε := by
    refine le_trans ?_ hε
    exact expect_le_expect fun x _ => le_mul_of_one_le_left (sq_nonneg _) (ridge_pos ..)
  have ht : wsize (terrain n X d h) (v-G) ≤ ε := by
    refine le_trans ?_ hε
    exact expect_le_expect fun _ _ => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  have hc' := wsize_below (terrain_nn n X d h) (terrain_mean hw h).le hv ht
  rw [testToll]
  linarith only [wsize_above hf h₀ hv hs,hc',hc _ _ hG]


end
end Linnik2.Cubes.Full.Half

end

/- Frozen -/
section
/-! Exact task hypotheses and logical checks. No claim of an unconditional solution. -/
namespace Linnik2.Frozen

def LinnikTwoUnconditional : Prop := (
∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 2 → ℕ, N = p + q + ∑ i : Fin 2, 2 ^ (a i + 1)
)

def BlueLinnikTwoPowerShiftsModThreeEqual : Prop := (
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 = 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
)

def BlueLinnikTwoPowerShiftsModThreeUnequal : Prop := (
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
)

def LinnikAdjacentBinaryExceptionCount : Prop := (
by
  classical
  exact
    let bad := fun m : ℕ => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q
    ∃ T : ℕ, ∀ X ≥ T,
      let A := (Finset.Ico X (2*X)).filter (fun m => Even m ∧ bad m ∧ bad (m+2))
      A.card ^ 9 ≤ X
)

def LinnikRomanovMajorityModThree : Prop := (
by
  classical
  exact
    let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
    ∃ T : ℕ, ∀ N ≥ T, Even N → 3 ∣ N →
      let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
      U.card < 2 * (U.filter W).card
)

def LinnikRomanovReflectionOffThree : Prop := (
by
  classical
  exact
    let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
    ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ 3 ∣ N →
      let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
      let A := U.filter W
      A.card ≤ 10 * (A.filter (fun m => W (N-m))).card
)

def LinnikSinglePowerEscapeAtDoubleMisses : Prop := (
by
  classical
  exact
    let P := fun N d : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q+d
    ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ P N 2 → ¬ P N 4 →
      let I := Finset.Icc 3 (max 3 (Nat.log 2 N / 2))
      I.card ≤ 4 * (I.filter (fun e => P N (2^e))).card
)

def LinnikSinglePowerThirdSupport : Prop := (
by
  classical
  exact
    let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      let U := (Finset.Ioo 0 N).filter Odd
      U.card < 3 * (U.filter W).card
)

def LinnikOneCarryShortPrimeFirstMoment : Prop := (
by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    let d : (Fin 1 → ℕ) → ℕ := fun e => 4*2^(e 0)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Nat.log 2 N / 4
      let A := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 L)
      c * (N : ℝ) * (L : ℝ)^1 ≤ ∑ e ∈ A.filter (fun e => d e + 4 ≤ N), R (N-d e)
)

def LinnikTwoCarryShortPrimeFirstMoment : Prop := (
by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    let d : (Fin 2 → ℕ) → ℕ := fun e => 2*2^(e 0) + 2*2^(e 1)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Nat.log 2 N / 4
      let A := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc 1 L)
      c * (N : ℝ) * (L : ℝ)^2 ≤ ∑ e ∈ A.filter (fun e => d e + 4 ≤ N), R (N-d e)
)

def LinnikThreeCarryShortPrimeFirstMoment : Prop := (
by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let R : ℕ → ℝ := fun m => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    let d : (Fin 3 → ℕ) → ℕ := fun e => 2*2^(e 0) + 2^(e 1) + 2^(e 2)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Nat.log 2 N / 4
      let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 L)
      c * (N : ℝ) * (L : ℝ)^3 ≤ ∑ e ∈ A.filter (fun e => d e + 4 ≤ N), R (N-d e)
)


theorem via_romanov : LinnikRomanovMajorityModThree → LinnikRomanovReflectionOffThree →
    LinnikTwoUnconditional := from_romanov

theorem via_escape : LinnikSinglePowerEscapeAtDoubleMisses → LinnikTwoUnconditional :=
  from_escape

theorem via_one : LinnikOneCarryShortPrimeFirstMoment → LinnikTwoUnconditional :=
  from_one_carry

theorem via_two : LinnikTwoCarryShortPrimeFirstMoment → LinnikTwoUnconditional :=
  from_two_carry

theorem short_three : LinnikThreeCarryShortPrimeFirstMoment →
    ∃ T, ∀ N ≥ T, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∃ a : Fin 3 → ℕ, (∀ i, a i ≤ Small N) ∧
      N = p + q + ∑ i : Fin 3, 2 ^ (a i + 1) := from_three_carry

end Linnik2.Frozen

end

/- LowerArc -/
section
/-!
An unconditional binary estimate retaining the size of the main term. The choice
of model and the energy computation adapt the argument of GoldbachDensity.
count_from_arc_estimates in the Goldbach Proofs GrhGoldbachExceptionDensity module.
We stop before imposing that the actual convolution vanishes.
-/

namespace Linnik2
open Finset AddCircle GoldbachDensityCircle GoldbachDensityTransfer MeasureTheory GoldbachDensity
open scoped Topology

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def damped (X n : ℕ) : ℂ :=
  ((Real.exp (-(n:ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ)

theorem arc_lower : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ m : ℕ → ℂ,
      (∀ n : ℕ, X/2 < n → n ≤ X → n % 2 = 0 → c*X ≤ ‖m n‖) ∧
      ∑ n ∈ range (X+1), ‖damped X n - m n‖^2 ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
  classical
  obtain ⟨c,hc,P₀,Hlower⟩ := majorArcCoefficient_lower
  refine ⟨c,hc,fun ε he => ?_⟩
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error LFunction_eq_zero_re hη
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound hη
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy hη
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  have hx {X : ℕ} (h : N≤X) : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  refine ⟨A,by unfold A; positivity,N,fun X hN => ?_⟩
  have h256 : (256:ℝ)≤X := (le_max_left ..).trans (hx hN)
  have h1 : (1:ℝ)≤X := by linarith
  have hp : 0<(X:ℝ) := by linarith
  obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
    Hcut X ((le_max_right ..).trans (hx hN))
  have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  refine ⟨m X Q,?_,?_⟩
  · intro n hh hn heven
    have hh' : X≤2*n := by omega
    have hreal : (X:ℝ)≤2*n := by exact_mod_cast hh'
    change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)‖
    rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
    exact Hlower _ _ _ hPQ hp (by linarith) (Nat.cast_le.mpr hn)
      (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr heven)
  · let S := (X:ℝ)^(3/4+ε/3)
    have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
      hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
      (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
      (A:=L*S)
      (fun i hi b hb => by
        obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
        exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
        exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
    have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
      (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
    have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
      (Filter.Eventually.of_forall hsup)
    have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
        ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
    simp only [hco] at hcoeff
    unfold damped
    apply hcoeff.trans
    calc
      _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
        (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
      _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
      _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
end Linnik2

end

/- Few -/
section
/-! Count all failures of a linear bound for the unsmoothed, prime-only sum R. -/
namespace Linnik2
open Finset GoldbachDensityTransfer ArithmeticFunction
open scoped Classical
noncomputable section

def Few (b : ℝ) (X : ℕ) :=
  (Ioc (X/2) X).filter fun m => Even m ∧ R m < b * (m : ℝ)

theorem damped_le (X n : ℕ) : ‖damped X n‖ ≤ mangoldtConvolution n := by
  have hn : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hwt : Real.exp (-(n:ℝ)/X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg)
      X.cast_nonneg)
  unfold damped
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hn)]
  exact mul_le_of_le_one_left hn hwt

theorem count_bad {s : Finset ℕ} {X : ℕ} {A c α : ℝ} {d : ℕ → ℝ}
    (hX : 0 < X) (hc : 0 < c) (hs : s ⊆ range (X+1))
    (hgap : ∀ n ∈ s, c*(X:ℝ) ≤ d n)
    (hm : ∑ n ∈ range (X+1), (d n)^2 ≤ A*(X:ℝ)^(2+α)) :
    (s.card : ℝ) ≤ (A/c^2)*(X:ℝ)^α := by
  have hp : 0 < (X:ℝ) := by positivity
  have ht : (s.card:ℝ)*(c*X)^2 ≤ A*(X:ℝ)^(2+α) := calc
    _ = ∑ _n ∈ s, (c*X)^2 := by simp
    _ ≤ ∑ n ∈ s, (d n)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hgap n hn) _
    _ ≤ ∑ n ∈ range (X+1), (d n)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ _ := hm
  rw [Real.rpow_add hp,Real.rpow_two] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  calc
    _ = (s.card:ℝ)*(c*X)^2 := by ring
    _ ≤ _ := ht
    _ = _ := by ring

theorem few_bound : ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
      ((Few b X).card : ℝ) ≤ C*(X:ℝ)^(1/2+ε) := by
  obtain ⟨c,hc,hc'⟩ := arc_lower
  refine ⟨c/4,by positivity, fun ε he => ?_⟩
  obtain ⟨A,hA,T,hT⟩ := hc' ε he
  obtain ⟨N,hN⟩ := removal_eventually (show 0 < c/4 by positivity)
  refine ⟨A/(c/2)^2,by positivity,2*N+T+1,fun X hX => ?_⟩
  obtain ⟨m,hmain,hmean⟩ := hT X (by omega)
  apply count_bad (by omega) (by positivity) _ _ hmean
  · exact fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hn).1).2)
  intro n hn
  obtain ⟨hn₁,heven,hR⟩ := mem_filter.mp hn
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hn₁
  have hupper : ‖damped X n‖ ≤ c/2*X := calc
    _ ≤ R n + c/4*n := (damped_le X n).trans (hN n (by omega))
    _ ≤ c/2*n := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx₂) (by positivity)
  have hm := hmain n hx₁ hx₂ (Nat.even_iff.mp heven)
  have hd := norm_sub_norm_le (m n) (damped X n)
  rw [norm_sub_rev] at hd
  linarith

end
end Linnik2

end

/- CarryCore -/
section
/-!
Any threshold for all the entries in the third carry box also holds on the
first two boxes. The diagonal and the repeated pair in the third box give
the required tests without changing the logarithmic window.
-/
namespace Linnik2
open Finset
noncomputable section

def d₁ (e : Fin 1 → ℕ) : ℕ := 4*2^(e 0)
def d₂ (e : Fin 2 → ℕ) : ℕ := 2*2^(e 0)+2*2^(e 1)
def d₃ (e : Fin 3 → ℕ) : ℕ := 2*2^(e 0)+2^(e 1)+2^(e 2)

def FullAt {j : ℕ} (d : (Fin j → ℕ) → ℕ) (b : ℝ) (N : ℕ) : Prop :=
  ∀ e ∈ Box j N, d e + 4 ≤ N ∧ b*(N:ℝ) ≤ R (N-d e)

def RichAt {j : ℕ} (d : (Fin j → ℕ) → ℕ) (b : ℝ) (N : ℕ) : Prop :=
  b * (N : ℝ) * (Small N : ℝ)^j ≤
    ∑ e ∈ (Box j N).filter (fun e => d e + 4 ≤ N), R (N-d e)

theorem box_card (j N : ℕ) : (Box j N).card = (Small N)^j := by
  simp [Box, Fintype.card_piFinset]

theorem box_mono {M N : ℕ} (h : M ≤ N) (j : ℕ) : Box j M ⊆ Box j N := by
  have h' : Small M ≤ Small N := Nat.div_le_div_right (Nat.log_mono_right h)
  intro e he
  exact Fintype.mem_piFinset.mpr fun i =>
    Icc_subset_Icc_right h' (Fintype.mem_piFinset.mp he i)

theorem full_rich {j N : ℕ} {d : (Fin j → ℕ) → ℕ} {b : ℝ}
    (h : FullAt d b N) : RichAt d b N := by
  unfold RichAt
  rw [filter_true_of_mem (fun e he => (h e he).1)]
  calc
    _ = ∑ _e ∈ Box j N, b * (N:ℝ) := by simp [box_card, mul_comm]
    _ ≤ _ := sum_le_sum fun e he => (h e he).2

theorem repeat_full {b : ℝ} {N : ℕ} (hf : FullAt d₃ b N) :
    FullAt d₁ b N ∧ FullAt d₂ b N := by
  constructor
  · intro e he
    let g : Fin 3 → ℕ := fun _ => e 0
    have hg : g ∈ Box 3 N := Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mp he 0
    have hd : d₁ e = d₃ g := by dsimp [d₁,d₃,g]; ring
    rw [hd]
    exact hf g hg
  · intro e he
    let g : Fin 3 → ℕ := fun i => if i = 0 then e 0 else e 1
    have hg : g ∈ Box 3 N := by
      apply Fintype.mem_piFinset.mpr
      intro i
      unfold g
      split
      · exact Fintype.mem_piFinset.mp he 0
      · exact Fintype.mem_piFinset.mp he 1
    have hd : d₂ e = d₃ g := by norm_num [d₂,d₃,g]; ring
    rw [hd]
    exact hf g hg

theorem d₃_small {n : ℕ} (hn : 65536 ≤ n) {e : Fin 3 → ℕ} (he : e ∈ Box 3 n) :
    Even (d₃ e) ∧ 2*d₃ e ≤ n := by
  have hl : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h (i : Fin 3) : 1 ≤ e i ∧ e i ≤ Small n := mem_Icc.mp (Fintype.mem_piFinset.mp he i)
  have hv (i : Fin 3) : Even (2^(e i)) :=
    even_two.pow_of_ne_zero (by have := h i; omega)
  refine ⟨((even_two.mul_right _).add (hv 1)).add (hv 2),?_⟩
  have hx : 2^(Small n+3) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (show Small n+3 ≤ Nat.log 2 n by unfold Small; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  rw [pow_add] at hx
  have hu (i : Fin 3) : 2^(e i) ≤ 2^(Small n) := Nat.pow_le_pow_right (by decide) (h i).2
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  unfold d₃
  omega

theorem full_rep {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 65536 ≤ n)
    (hf : FullAt d₃ b n) : Rep n := by
  have hl : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  let e : Fin 1 → ℕ := fun _ => 1
  have he : e ∈ Box 1 n := Fintype.mem_piFinset.mpr fun _ =>
    mem_Icc.mpr ⟨le_rfl,show 1 ≤ Small n by unfold Small; omega⟩
  obtain ⟨hd,hr⟩ := (repeat_full hf).1 e he
  have hnp : 0 < n := by omega
  have hh := extract_pair hd (lt_of_lt_of_le (by positivity) hr)
  apply of_two (u := 1) (v := 1)
  exact hh

end
end Linnik2

end

/- LandPrime -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


def cyclic (X m : ℕ) [NeZero X] := 𝔼 x : ZMod X, P X x * P X ((m:ZMod X)-x)

lemma prime_le [NeZero X] (x : ZMod X) : P X x ≤ primeWeight x.val := by
  unfold P Cubes.Full.prime primeWeight
  split
  · next h => rw [ite_eq_left h.1]
  split
  · exact log_natCast_nonneg _
  · exact le_rfl

lemma aligned [NeZero X] (hm : m < X) {i : ℕ} (hi : i ≤ m) :
    P X (i:ZMod X) * P X ((m:ZMod X)-i) ≤ primeWeight i * primeWeight (m-i) := by
  rw [←Nat.cast_sub hi]
  have h (j : ℕ) (hj : j ≤ m) : P X (j:ZMod X) ≤ primeWeight j :=
    (prime_le _).trans_eq (congrArg primeWeight (ZMod.val_natCast_of_lt (hj.trans_lt hm)))
  exact mul_le_mul (h i hi) (h _ (Nat.sub_le ..)) (P_range _).1 (prime_weight_nonneg _)

lemma total [NeZero X] (f : ZMod X → ℝ) :
    (𝔼 x, f x) = (∑ i ∈ range X, f (i:ZMod X)) / X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  congr 1
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x)) ?_ ?_ ?_
  · exact fun _ _ _ _ e => ZMod.val_injective X e
  · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

lemma cyclic_bound [NeZero X] (hm : m < X) :
    cyclic X m ≤ (R m + ((X-m:ℕ):ℝ)*log X^2) / X := by
  unfold cyclic
  rw [total]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f (i : ℕ) := P X (i:ZMod X) * P X ((m:ZMod X)-i)
  have h (i : ℕ) : f i ≤ log X^2 := by
    rw [sq]
    exact mul_le_mul (P_range _).2 (P_range _).2 (P_range _).1 (log_natCast_nonneg _)
  rw [←sum_range_add_sum_Ico f hm]
  refine add_le_add (sum_le_sum (fun i hi => aligned hm (Nat.lt_succ_iff.mp (mem_range.mp hi)))) ?_
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _)


end
end Linnik2.Landing

end

/- LandTriple -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


abbrev Trip (K : ℕ) := Fin K × Fin K × Fin K

def play (X H d h j t : ℕ) [NeZero X] : ℝ :=
  pair (shift (-(ray X d h)) (P X))
    (shift (ray X d j) (turn (H:ZMod X) (shift (-(ray X d t)) (P X))))

lemma play_nn [NeZero X] (H d h j t : ℕ) : 0 ≤ play X H d h j t :=
  expect_nonneg fun _ _ =>
    mul_nonneg (shift_positive _ (fun z => (P_range z).1) _)
      (shift_positive _ (fun _ => shift_positive _ (fun z => (P_range z).1) _) _)

def value (d h j t : ℕ) (i : Trip K) :=
  h*2^(d*i.1.val+1) + j*2^(d*i.2.1.val+1) + t*2^(d*i.2.2.val+1)

lemma play_eq [NeZero X] (H d h j t : ℕ) :
    play X H d h j t = 𝔼 i : Trip (span d X), 𝔼 x : ZMod X,
      P X x * P X ((H:ZMod X)-↑(value d h j t i)-x) := by
  unfold play
  rw [turn_shift,pair_symm,←pair_adj]
  simp only [Model.pair,shift_at,turn,mul_expect,←univ_product_univ,expect_product]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun j' _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun k _ => expect_congr rfl fun x _ => ?_
  simp only [ray,value,Nat.cast_add]
  congr 2
  abel

def entry (d u v b : ℕ) (i : Trip K) : Fin 3 → ℕ :=
  ![u+d*i.1.val,v+d*i.2.1.val+1,b+d*i.2.2.val+1]

lemma entry_two (d u v b : ℕ) (i : Trip K) :
    entry d u v b i 2 = b+d*i.2.2.val+1 := rfl

lemma entry_value (d u v b : ℕ) (i : Trip K) :
    value d (2^u) (2^v) (2^b) i = d₃ (entry d u v b i) := by
  rw [d₃,entry_two]
  simp only [value,entry,Matrix.cons_val_zero,Matrix.cons_val_one,pow_add]
  ring

lemma entry_inj (hd : 0 < d) (u v b : ℕ) : Function.Injective (entry (K:=K) d u v b) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  have h := And.intro (congrFun he 0) (And.intro (congrFun he 1) (congrFun he 2))
  rw [entry_two,entry_two] at h
  simp only [entry,Matrix.cons_val_zero,Matrix.cons_val_one,
    Nat.add_right_cancel_iff,Nat.add_left_cancel_iff,Nat.mul_right_inj hd.ne',Fin.val_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)


end
end Linnik2.Landing

end

/- LandRange -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


lemma low_log (hX : X ≤ 2*H) :
    log X ≤ Nat.log 2 H + (2:ℝ) := by
  have h : X ≤ 2^(Nat.log 2 H+2) := hX.trans (by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le)
  by_cases hx : X = 0
  · rw [hx,Nat.cast_zero,log_zero]
    positivity
  have hc : (X:ℝ) ≤ 2^(Nat.log 2 H+2) := by exact_mod_cast h
  apply (Real.log_le_log (by positivity) hc).trans
  rw [log_pow]
  simpa using mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (Nat.log 2 H+2))

lemma high_log (hH : 0 < H) : (Nat.log 2 H:ℝ) ≤ 2*log H := by
  have h : (2:ℝ)^(Nat.log 2 H) ≤ H := by exact_mod_cast Nat.pow_log_le_self 2 hH.ne'
  have ha := Real.log_le_log (by positivity) h
  rw [log_pow] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left
    (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 H))]

lemma fits (_hd : 0 < d) (hH : 2^(8*K+8) ≤ H) (hX : X ≤ 2*H) :
    K+d*span d X ≤ Small H := by
  have hn : Nat.log 2 X ≤ Nat.log 2 H + 2 := by
    have hc : X ≤ 2^(Nat.log 2 H+2) := hX.trans (by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le)
    exact (Nat.log_mono_right hc).trans_eq (Nat.log_pow (by decide) _)
  rw [span_exact]
  have hm := Nat.mul_div_le (Nat.log 2 X / 20) d
  have hL := Nat.le_log_of_pow_le (by decide : 1 < 2) hH
  unfold Small
  omega

lemma span_ratio (hd : 0 < d) (hs : 1 ≤ span d X) (hH : 0 < H) (hx : H ≤ X) :
    (Small H:ℝ) ≤ (4000000*(d:ℝ))*span d X := by
  have hl := (Real.log_le_log (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr hx)).trans (span_lower d X hd hs)
  have h : (Small H:ℝ) ≤ Nat.log 2 H := Nat.cast_le.mpr (Nat.div_le_self ..)
  linarith only [h,high_log hH,hl]


end
end Linnik2.Landing

end

/- LandBox -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


lemma entry_box (hd : 0 < d) (hu : 0 < u)
    (hH : 2^(8*(u+v+b+2)+8) ≤ H) (hX : X ≤ 2*H) (i : Trip (span d X)) :
    entry d u v b i ∈ Box 3 H := by
  have h := fits hd hH hX
  apply Fintype.mem_piFinset.mpr
  intro j
  apply mem_Icc.mpr
  fin_cases j
  · change 1 ≤ u+d*i.1.val ∧ u+d*i.1.val ≤ Small H
    have := Nat.mul_le_mul_left d i.1.isLt.le
    omega
  · change 1 ≤ v+d*i.2.1.val+1 ∧ v+d*i.2.1.val+1 ≤ Small H
    have := Nat.mul_le_mul_left d i.2.1.isLt.le
    omega
  · change 1 ≤ b+d*i.2.2.val+1 ∧ b+d*i.2.2.val+1 ≤ Small H
    have := Nat.mul_le_mul_left d i.2.2.isLt.le
    omega

lemma d₃_bound (hh : 0 < H) (hx : H ≤ X) {e : Fin 3 → ℕ} (he : e ∈ Box 3 H) :
    (d₃ e:ℝ) ≤ 4 * √X := by
  have h (i : Fin 3) : (2:ℕ)^e i ≤ 2^Small H :=
    Nat.pow_le_pow_right (by decide) (mem_Icc.mp (Fintype.mem_piFinset.mp he i)).2
  have hd : d₃ e ≤ 4*2^Small H := by
    have := h 0
    have := h 1
    have := h 2
    unfold d₃
    omega
  have ht : ((2:ℕ)^Small H)^2 ≤ X := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Small H * 2 ≤ Nat.log 2 H by unfold Small; omega)).trans
        ((Nat.pow_log_le_self 2 hh.ne').trans hx)
  refine (show (d₃ e:ℝ) ≤ 4 * (2:ℝ)^Small H by exact_mod_cast hd).trans ?_
  refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by norm_num)
  exact_mod_cast ht

def edge (D X : ℕ) : ℝ := (D+4*√X)*log X^2 / X

lemma wrap [NeZero X] (hh : 65536 ≤ H) (hx : H ≤ X) (hd : X ≤ H+D)
    {e : Fin 3 → ℕ} (he : e ∈ Box 3 H) :
    cyclic X (H-d₃ e) ≤ R (H-d₃ e) / X + edge D X := by
  have hp : 0 < d₃ e := by unfold d₃; positivity
  have hl : X-(H-d₃ e) ≤ D+d₃ e := by omega
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr hl
  rw [Nat.cast_add] at hl'
  unfold edge
  rw [←add_div]
  refine (cyclic_bound (by omega : H-d₃ e < X)).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hl'.trans (add_le_add le_rfl
      (d₃_bound (by omega) hx he))) (sq_nonneg _))) (by positivity)


end
end Linnik2.Landing

end

/- LandAverage -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


def boxTotal (H : ℕ) :=
  ∑ e ∈ (Box 3 H).filter (fun e => d₃ e + 4 ≤ H), R (H-d₃ e)

lemma R_nn (m : ℕ) : 0 ≤ R m :=
  sum_nonneg fun _ _ => mul_nonneg (prime_weight_nonneg _) (prime_weight_nonneg _)

lemma boxTotal_nn (H : ℕ) : 0 ≤ boxTotal H := sum_nonneg fun _ _ => R_nn _

lemma play_sum [NeZero X] (hd : 0 < d) (hu : 0 < u) (hh : 65536 ≤ H)
    (hH : 2^(8*(u+v+b+2)+8) ≤ H) (hx : H ≤ X) (hr : X ≤ 2*H)
    (hw : X ≤ H+D) (hs : 1 ≤ span d X) :
    play X H d (2^u) (2^v) (2^b) ≤
      boxTotal H / (X * (span d X:ℝ)^3) + edge D X := by
  let : NeZero (span d X) := ⟨by omega⟩
  let f (e : Fin 3 → ℕ) := R (H-d₃ e)
  let g := entry (K:=span d X) d u v b
  have hb (i) := entry_box hd hu hH hr i
  rw [play_eq]
  calc
    _ ≤ 𝔼 i : Trip (span d X), (f (g i) / X + edge D X) := by
      apply expect_le_expect
      intro i _
      have := (d₃_small hh (hb i)).2
      rw [entry_value,←Nat.cast_sub (by omega : d₃ (entry d u v b i) ≤ H)]
      exact wrap hh hx hw (hb i)
    _ ≤ _ := by
      rw [expect_add_distrib,expect_const univ_nonempty,expect_eq_sum_div_card,
        ←sum_div,div_div,card_univ,Fintype.card_prod,Fintype.card_prod,
        Fintype.card_fin]
      have hm : ∑ i : Trip (span d X), f (g i) ≤ boxTotal H := by
        rw [←sum_image (f:=f) (s:=univ) (show Set.InjOn g ↑(univ : Finset (Trip (span d X))) from (entry_inj hd u v b).injOn)]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => R_nn _)
        intro e he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        have hi : 2*d₃ (g i) ≤ H := (d₃_small hh (hb i)).2
        exact mem_filter.mpr ⟨hb i, by omega⟩
      push_cast
      rw [←mul_assoc (span d X:ℝ),←sq,←pow_succ]
      exact add_le_add (div_le_div_of_nonneg_right hm (by positivity)) le_rfl


end
end Linnik2.Landing

end

/- LandEdge -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


lemma edge_small (D : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, edge D X ≤ ε := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (D^2),eventually_ge_atTop 1,
    hh.eventually_lt_const (show 0 < ε/5 by positivity)] with X hx hp h
  simp only [Function.comp_apply,rpow_natCast,←sqrt_eq_rpow] at h
  have hd : (D:ℝ) ≤ √X := le_sqrt_of_sq_le (by exact_mod_cast hx)
  have hx' : 0 < (X:ℝ) := by positivity
  unfold edge
  apply (div_le_iff₀ hx').mpr
  calc
    _ ≤ 5 * √X * log X^2 := mul_le_mul_of_nonneg_right (by linarith only [hd]) (sq_nonneg _)
    _ ≤ 5 * √X * (ε/5 * √X) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp h).le (by positivity)
    _ = ε * X := by
      rw [show 5 * √X * (ε/5 * √X) = ε * (√X)^2 by ring,sq_sqrt hx'.le]

def loss (H : ℕ) : ℝ := boxTotal H / (H * (Small H:ℝ)^3)

lemma loss_nn (H : ℕ) : 0 ≤ loss H := div_nonneg (boxTotal_nn _) (by positivity)

lemma low_loss (h : ¬Rich d₃) (he : 0 < ε) (M : ℕ) :
    ∃ H ≥ M, Even H ∧ loss H < ε := by
  unfold Rich at h
  push Not at h
  obtain ⟨H,hH,hh,hb⟩ := h ε he (max 65536 M) (le_max_left ..)
  obtain ⟨hh',hm⟩ := max_le_iff.mp hH
  have hp : 0 < H := by omega
  have hl : 16 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by decide) hh'
  have hs : 0 < Small H := by unfold Small; omega
  refine ⟨H,hm,hh,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [←mul_assoc]
  exact hb


end
end Linnik2.Landing

end

/- LandPlay -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


lemma play_bound [NeZero X] (hd : 0 < d) (hu : 0 < u) (hh : 65536 ≤ H)
    (hH : 2^(8*(u+v+b+2)+8) ≤ H) (hx : H ≤ X) (hr : X ≤ 2*H)
    (hw : X ≤ H+D) (hs : 1 ≤ span d X) :
    play X H d (2^u) (2^v) (2^b) ≤
      loss H * (4000000*(d:ℝ))^3 + edge D X := by
  refine (play_sum hd hu hh hH hx hr hw hs).trans (add_le_add ?_ le_rfl)
  have hp : 0 < H := by omega
  have hl : 16 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by decide) hh
  have ht : 0 < Small H := by unfold Small; omega
  have hx' : 0 < X := by omega
  have hz := boxTotal_nn H
  have he := span_ratio hd hs hp hx
  unfold loss
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ boxTotal H * (X * ((4000000*(d:ℝ))*span d X)^3) := by gcongr
    _ = _ := by ring


end
end Linnik2.Landing

end

/- LandWindow -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}

open AP

def pad (n : ℕ) := wheel n.factorial * n.factorial

lemma pad_pos (n : ℕ) : 0 < pad n :=
  Nat.mul_pos (wheel_pos (Nat.factorial_pos _)) (Nat.factorial_pos _)

abbrev circumference (x : Site) := wheel x.n.factorial * x.N

def candidates (x : Site) : Finset ℕ :=
  (Icc (circumference x - pad x.n) (circumference x)).filter Even

lemma candidate {x : Site} :
    H ∈ candidates x ↔ H ≤ circumference x ∧ circumference x ≤ H + pad x.n ∧ Even H := by
  rw [candidates,mem_filter,mem_Icc,Nat.sub_le_iff_le_add]
  tauto

lemma has_target (x : Site) : ∃ H ∈ candidates x, ∀ m ∈ candidates x, loss H ≤ loss m := by
  apply exists_min_image
  refine ⟨circumference x,candidate.mpr ⟨le_rfl,Nat.le_add_right ..,?_⟩⟩
  exact (even_two.mul_right _).mul_right _

def target (x : Site) := (has_target x).choose

lemma target_bounds (x : Site) :
    target x ≤ circumference x ∧ circumference x ≤ target x + pad x.n ∧ Even (target x) :=
  candidate.mp (has_target x).choose_spec.1

lemma site_above (n M : ℕ) (he : Even H) (hm : wheel n.factorial * M ≤ H) :
    ∃ x : Site, x.n = n ∧ M ≤ x.N ∧ loss (target x) ≤ loss H := by
  let N := n.factorial * (H / pad n + 1)
  have hn : 0 < N := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  let x : Site := ⟨n,N,⟨hn.ne'⟩,dvd_mul_right ..⟩
  have hx : circumference x = pad n * (H / pad n) + pad n := by
    change wheel n.factorial * (n.factorial * (H / pad n + 1)) = _
    rw [←mul_assoc,←pad,mul_add,mul_one]
  have hy : H ≤ circumference x ∧ circumference x ≤ H + pad n := by
    rw [hx]
    have := Nat.mod_add_div H (pad n)
    have := Nat.mod_lt H (pad_pos n)
    omega
  exact ⟨x,rfl,le_of_mul_le_mul_left (hm.trans hy.1) (wheel_pos (Nat.factorial_pos _)),
    (has_target x).choose_spec.2 H (candidate.mpr ⟨hy.1,hy.2,he⟩)⟩


end
end Linnik2.Landing

end

/- LandSeek -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}

open AP

def seek : Filter Site := advances ⊓ comap (fun x => loss (target x)) (𝓝 0)

lemma seek_ne (h : ¬Rich d₃) : NeBot seek := by
  apply inf_neBot_iff.mpr
  intro S ha T hb
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp hb
  obtain ⟨ε,he,hi⟩ := Metric.mem_nhds_iff.mp hV
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ hz : NeZero N, ∀ ht : n.factorial ∣ N,
    (⟨n,N,hz,ht⟩ : Site) ∈ S at ha
  obtain ⟨n,hn⟩ := ha.exists
  obtain ⟨M,hm⟩ := eventually_atTop.1 hn
  obtain ⟨H,hH,hh,hb⟩ := low_loss h he (wheel n.factorial*M)
  obtain ⟨x,hx,hN,hℓ⟩ := site_above n M hh hH
  subst n
  refine ⟨x,hm x.N hN x.nz x.dvd,hsub (hi ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (loss_nn _)]
  exact hℓ.trans_lt hb

def poor (U : Ultrafilter Site) := Tendsto (fun x => loss (target x)) U (𝓝 0)

lemma choose_poor (h : ¬Rich d₃) :
    ∃ U : Ultrafilter Site, (U : Filter Site) ≤ advances ∧ poor U := by
  obtain ⟨U,hU⟩ := @Ultrafilter.exists_le Site _ (seek_ne h)
  exact ⟨U,hU.trans inf_le_left,map_le_iff_le_comap.mpr (hU.trans inf_le_right)⟩


end
end Linnik2.Landing

end

/- LandEven -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}

open AP

abbrev neutral : (ZMod 1)ˣ := 1
abbrev aim : Origin := fun x => ↑(target x.site)

lemma color_trivial (X : ℕ) : (color neutral : ZMod X → ℝ) = 1 := by
  funext z
  unfold color paint
  rw [ite_eq_left (Subsingleton.elim _ _)]
  simp

lemma raw_play (d h j t : ℕ) (x : Sample) :
    triple d j aim (rawPrime d h neutral) (rawPrime d t neutral) x =
    play x.modulus (target x.site) d h j t := by
  change pair (primeRay d h neutral x.modulus) (shift (ray x.modulus d j)
    (turn (target x.site:x.Space) (primeRay d t neutral x.modulus))) = _
  unfold primeRay play
  rw [color_trivial,mul_one]

lemma site_large (P : ℕ → ℕ → Prop) (h : ∀ n : ℕ, ∀ᶠ X : ℕ in atTop, P n X) :
    ∀ᶠ x in advances, P x.n (circumference x) := by
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
  apply Eventually.of_forall
  intro n
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h n)
  filter_upwards [eventually_ge_atTop M] with N hN
  intro hz ht
  exact hm _ (hN.trans (Nat.le_mul_of_pos_left N (wheel_pos (Nat.factorial_pos _))))

lemma on_run (o : Run s m neutral η) {P : Site → Prop} (hp : ∀ᶠ x in o.U, P x) :
    ∀ᶠ x in o.models, P x.site :=
  ⟨_,block_reads 1 s m 1 zero_lt_one zero_lt_one,fun _ => hp.mono fun _ hx _ _ _ _ => hx⟩


end
end Linnik2.Landing

end

/- BankIssued -/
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
variable {Y Y' : FieldAt}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

open Landing
variable {o : Run s (k+1) neutral η}

omit [NeZero N] in
lemma Setting.cover_ray (p : Setting) (d h : ℕ)
    (hP : ∀ x, P (wheel n.factorial*N) x ≤ 4.001 * p.wide n N x) :
    ∀ x, primeRay d h neutral (wheel n.factorial*N) x ≤
      4.001 * shift (-(ray _ d h)) (p.wide n N) x := by
  intro x
  rw [primeRay,color_trivial,mul_one,shift_at,shift_at,mul_expect]
  exact expect_le_expect fun _ _ => hP _

lemma Setting.owed.bill {p : Setting} (hp : p.owed d h K j ε n N) :
    Bill n d h K j (shift (-(ray _ d h)) (p.wide n N) -
      terrain n (wheel n.factorial*N) d h) ε := by
  have he : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  unfold Setting.owed at hp
  rw [terrain,he,←map_sub]
  exact hp

theorem Profile.charge (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h)
    [NeZero j] (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < K)
    (hu : 2*exponent (Vertex Unit) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, Charge x.level d h K j (Y x) (terrain x.level x.modulus d h) ε := by
  obtain ⟨p⟩ := choose_setting
  have he' : 0 < ε/6 := by positivity
  have hP := o.sitewise (P:=fun n N [_] =>
    ∀ x, P (wheel n.factorial*N) x ≤ 4.001 * p.wide n N x)
    (Eventually.of_forall p.prime_dom)
  filter_upwards [hP,hY.bill hd hh hk he',p.bill o hd hh hk hu he'] with x hx hy hz
  have ht : Bill x.level d h K j (Y x - rawPrime d h neutral x) (ε/6) := by
    intro χ hχ hi u hb
    rw [pair_sub,abs_sub_comm,←pair_sub]
    exact hy χ hχ hi u hb
  exact charge_compose ht hz.bill (p.cover_ray d h hx) he


end
end Linnik2.Cubes.Full.Half

end

/- BankTest -/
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
variable {Y Y' : FieldAt}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

open Landing
variable {o : Run s (k+1) neutral η}

lemma Run.on_ring (o : Run s (k+1) l η) {P₀ : ∀ _n X : ℕ, [NeZero X] → Prop}
    (hp : ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X → P₀ n X) :
    ∀ᶠ x in o.models, P₀ x.level x.modulus := by
  refine o.sitewise (P:=fun n N [_] => P₀ n (wheel n.factorial*N)) ?_
  filter_upwards [hp] with n hn
  filter_upwards [(dilation (wheel_pos (Nat.factorial_pos n))).eventually hn] with N hN
  intro _
  exact hN (dvd_mul_right ..)

def PriceTest (d h : ℕ) (G : ℝ → ℝ) (D ε : ℝ) (n X : ℕ) [NeZero X] (Y : ZMod X → ℝ) :=
  ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ →
    ∀ ψ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) ψ →
    ∀ f ∈ Cube (ZMod X) D,
    let g := Pattern d h (fun a b t => G (a+b*t)) χ ψ f
    wsize Y g ≤ 4.001*wsize (terrain n X d h) g + ε

theorem Profile.price_test (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    {G : ℝ → ℝ} (hc : Continuous G) (hb : ∀ x, |G x| ≤ 1) (he : 0 < ε) :
    ∀ᶠ x in o.models, PriceTest d h G D ε x.level x.modulus (Y x) := by
  obtain ⟨L,hL,h₀⟩ := hY.moment (by decide : 2 ≤ 8)
  obtain ⟨δ,hδ,_,hc'⟩ := tiny_continuous (f:=testToll L)
    (by unfold testToll;fun_prop) (by simp [testToll]) (half_pos he)
  obtain ⟨j,hj,hj'⟩ := ((stable_continuous hd hh hD hc δ hδ).and
    (eventually_ge_atTop 1)).exists
  let : NeZero j := ⟨by omega⟩
  obtain ⟨K,hk⟩ := exists_gt (max (2*exponent (Vertex (Bool × (Bool × Fin j))))
    (2*exponent (Vertex Unit)))
  obtain ⟨hK,hU⟩ := max_lt_iff.mp hk
  obtain ⟨A,ha⟩ := hj K
  obtain ⟨e,he',_,he''⟩ := tiny_continuous (f:=fun x => A^2*x)
    (by fun_prop) (by simp) (half_pos he)
  have h₁ := o.on_ring (P₀:=fun n X [_] =>
    ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ →
    ∀ ψ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) ψ →
    ∀ f ∈ Cube (ZMod X) D, Near n d h K j (Pattern d h
      (fun a b t => G (a+b*t)) χ ψ f) A δ) ha
  filter_upwards [h₀,h₁,o.span hd,hY.charge hd hh hK hU he'] with x hx h₁' hs ht
  intro χ hχ hi ψ hψ hi' f hf
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have hg := h₁' χ hχ hi ψ hψ hi' f hf
  have hq := ht.local_test (dvd_mul_right ..) (hY.pos x) hx (cube.mpr fun _ => hb _) hg
  rw [add_assoc] at hq
  exact hq.trans (add_le_add le_rfl ((add_le_add hc' he'').trans_eq (add_halves _)))


end
end Linnik2.Cubes.Full.Half

end

/- BankRise -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

def rise (δ z : ℝ) := min 1 (max (z/δ) 0)

lemma rise_range (δ z : ℝ) : 0 ≤ rise δ z ∧ rise δ z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

lemma rise_loss (hδ : 0 < δ) (x z : ℝ) :
    max x 0 ≤ x * rise δ z ^ 2 + δ + |x-z| := by
  have hc := abs_le.mp (le_refl |x-z|)
  have hs : rise δ z ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_right (rise_range δ z).1 (rise_range δ z).2).trans (rise_range δ z).2
  apply max_le
  · by_cases h : δ ≤ z
    · rw [rise,min_eq_left ((one_le_div hδ).mpr h |>.trans (le_max_left ..)),one_pow,mul_one]
      linarith only [abs_nonneg (x-z),hδ]
    have hl := lt_of_not_ge h
    by_cases hx : 0 ≤ x
    · linarith only [hc.2,hl,mul_nonneg hx (sq_nonneg (rise δ z))]
    linarith only [hδ,abs_nonneg (x-z),mul_le_mul_of_nonpos_left hs (le_of_not_ge hx)]
  by_cases h : z ≤ 0
  · rw [rise,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hδ.le),min_eq_right zero_le_one]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
    exact add_nonneg hδ.le (abs_nonneg _)
  have hl := lt_of_not_ge h
  by_cases hx : 0 ≤ x
  · exact add_nonneg (add_nonneg (mul_nonneg hx (sq_nonneg _)) hδ.le) (abs_nonneg _)
  linarith only [hc.1,hl,hδ,mul_le_mul_of_nonpos_left hs (le_of_not_ge hx)]

def excess [NeZero X] (f g : ZMod X → ℝ) :=
  𝔼 x, max (f x - 4.001*g x) 0

lemma rise_estimate [NeZero X] (hδ : 0 < δ) (f g v χ : ZMod X → ℝ) :
    let u := fun x => rise δ (v x - 4.001*χ x)
    excess f g ≤ wsize f u - 4.001*wsize g u + δ +
      (Model.mass (v-f)+4.001*Model.mass (g-χ)) := by
  dsimp only
  rw [excess,wsize,wsize,Model.mass,Model.mass,mul_expect,mul_expect,←expect_sub_distrib,
    ←expect_add_distrib]
  conv_rhs =>
    lhs
    rhs
    rw [←expect_const (univ_nonempty : (univ : Finset (ZMod X)).Nonempty) δ]
  rw [←expect_add_distrib,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply]
  have hb : |f x-4.001*g x-(v x-4.001*χ x)| ≤ |v x-f x| + 4.001*|g x-χ x| := by
    rw [show f x-4.001*g x-(v x-4.001*χ x) = (f x-v x)-4.001*(g x-χ x) by ring,
      abs_sub_comm (v x)]
    exact (abs_sub ..).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4.001)])
  refine (rise_loss hδ _ (v x-4.001*χ x)).trans ?_
  rw [sub_mul,mul_assoc (4.001:ℝ)]
  exact add_le_add le_rfl hb


end
end Linnik2.Cubes.Full.Half

end

/- BankThreshold -/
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

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

variable [NeZero X]

lemma PriceTest.threshold {y msk : ZMod X → ℝ}
    (hp : PriceTest d h (fun z => rise δ (A*z)) D δ n X y)
    (hδ : 0 < δ) (hA : 1 ≤ A) (ha : ∀ x, 4.001*|msk x| ≤ A)
    (hm : Invariant (wheel n.factorial) msk)
    (hf : f ∈ Cube (ZMod X) D) (hχ : χ ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) χ)
    (hc : Model.size (χ * shift (-(ray X d h)) f - y) ≤ δ^2)
    (hg : Model.mass (terrain n X d h-msk) ≤ δ) :
    excess y (terrain n X d h) ≤ 8*δ := by
  let a (x : ZMod X) := -(4.001*msk x)/A
  let b (x : ZMod X) := χ x/A
  have hA' := zero_lt_one.trans_le hA
  have hab : a ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    simp only [a,abs_div,abs_neg,abs_of_pos hA',abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 4.001)]
    exact (div_le_one hA').mpr (ha x)
  have hbb : b ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    simp only [b,abs_div,abs_of_pos hA']
    exact (div_le_one hA').mpr ((cube.mp hχ x).trans hA)
  have hp' := hp a hab (fun x u => by simp only [a,hm x u])
    b hbb (fun x u => by simp only [b,hi x u]) f hf
  let v := χ * shift (-(ray X d h)) f
  have heq : Pattern d h (fun a b t => rise δ (A*(a+b*t))) a b f =
      fun x => rise δ (v x-4.001*msk x) := by
    funext x
    simp only [Pattern,a,b,v,Pi.mul_apply]
    congr 1
    field_simp
    ring
  dsimp only at hp'
  rw [heq] at hp'
  have hc' : Model.mass (v-y) ≤ δ := (Model.mass_bound hc).trans_eq (Real.sqrt_sq hδ.le)
  exact (rise_estimate hδ y (terrain n X d h) v msk).trans (by
    linarith only [hδ,hc',hg,hp'])

lemma terrain_inv (hw : wheel q.factorial ∣ X) (d h : ℕ) :
    Invariant (wheel q.factorial) (terrain q X d h) := by
  intro x y
  have ht := ridge_inv hw d h x y
  simp only [ridge,Model.metric,Pi.add_apply,Pi.one_apply,add_right_inj] at ht
  exact ht


end
end Linnik2.Cubes.Full.Half

end

/- BankCap -/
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
variable {Y Y' : FieldAt}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

variable {t : ℕ} {A E F : ℝ} {ψ : ZMod X → ℝ}

open Landing
variable {o : Run s (k+1) neutral η}

def ground (d h : ℕ) : FieldAt := fun x => terrain x.level x.modulus d h

lemma Run.ground_approx (o : Run s (k+1) l η) (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models,
    Model.mass (ground d h x - terrain q x.modulus d h) ≤ ε := by
  filter_upwards [ridge_change hd hh he] with q hq
  refine o.on_ring (P₀:=fun n X [_] =>
    Model.mass (terrain n X d h - terrain q X d h) ≤ ε) ?_
  filter_upwards [eventually_ge_atTop q] with n hn
  filter_upwards [hq n hn] with X hX
  intro _ hw
  have hx := hX hw
  rw [ridge,ridge,Model.metric,Model.metric,add_sub_add_left_eq_sub] at hx
  exact hx

theorem Profile.cap (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) :
    Fades o (fun x => excess (Y x) (ground d h x)) := by
  intro ε he
  let δ := ε/8
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨B,hB⟩ := hY.smooth _ (pow_pos hδ 2)
  obtain ⟨q,hq⟩ := (o.ground_approx hd hh hδ).exists
  let A := 4.001*residueMass q.factorial
  have hA : 1 ≤ A := by
    unfold A
    linarith only [residue_ge q.factorial]
  let G (z : ℝ) := rise δ (A*z)
  have hG : Continuous G := by unfold G rise;fun_prop
  have hG' (z : ℝ) : |G z| ≤ 1 := by
    rw [abs_of_nonneg (rise_range δ (A*z)).1]
    exact (rise_range ..).2
  filter_upwards [hB,hq,o.tends.eventually_ge_atTop q,o.tends.eventually_ge_atTop B.index,
    o.span hd,hY.price_test hd hh B.pos hG hG' hδ] with x hx hq' hnx hn hs hp
  have h0 : 0 ≤ excess (Y x) (ground d h x) := expect_nonneg fun _ _ => le_max_right ..
  rw [abs_of_nonneg h0]
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have hw : wheel q.factorial ∣ x.modulus := (wheel_chain hnx).trans (dvd_mul_right ..)
  have ht : terrain q x.modulus d h ∈ Cube x.Space (residueMass q.factorial) :=
    cube_shift _ (raw_cap q _)
  obtain ⟨f,hf,χ,hχ,hi,hc⟩ := hx
  have ht' (z : x.Space) : 4.001*|terrain q x.modulus d h z| ≤ A :=
    mul_le_mul_of_nonneg_left (cube.mp ht z) (by norm_num)
  exact (hp.threshold hδ hA ht' (inv_widen (wheel_chain hnx) (terrain_inv hw d h))
    hf hχ (inv_widen (wheel_chain hn) hi) hc hq').trans_eq (by unfold δ;ring)


end
end Linnik2.Cubes.Full.Half

end

/- FabricBase -/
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

/-- Fixed-wheel, fixed-degree approximants at arbitrary depth. -/
def Fabric (o : Run s m l η) (d t : ℕ) (Y : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 0 < j ∧ ∀ K : ℕ, ∃ q : ℕ, ∃ A : ℝ,
    ∀ᶠ x in o.models, ∃ f, Built q d t K j f A ∧ Model.size (Y x-f) ≤ ε

variable [NeZero X]

lemma Built.pair_bound (hf : Built q d t K j f A)
    (hv : ∀ g : ZMod X → ℝ, Stacked (Fin j) d t K q 1 g → |pair v g| ≤ ε) :
    |pair v f| ≤ A*ε := by
  induction hf with
  | atom hc hi hu =>
    rw [one_mul]
    exact hv _ ⟨_,fun i => cube.mp (hu i),_,hc,hi,rfl⟩
  | plus _ _ ix iy =>
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib,add_mul] at *
    exact (abs_add_le ..).trans (add_le_add ix iy)
  | scale s _ ih =>
    rw [pair_right,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

omit [DecidableEq I] [NeZero X] in
lemma Stacked.widen (hf : Stacked I d t K q R f) (hq : q ≤ n) :
    Stacked I d t K n R f := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  exact ⟨_,hu,_,hχ,inv_widen (wheel_chain hq) hi,rfl⟩

omit [NeZero X] in
lemma Built.cap [NeZero (span d X)] (hf : Built q d t K j f A) :
    f ∈ Cube (ZMod X) A := by
  induction hf with
  | atom hc hi hu =>
    exact Stacked.bound (I:=Fin j) (h:=t) (d:=d) (k:=K) (n:=q)
      ⟨_,fun i => cube.mp (hu i),_,hc,hi,rfl⟩
  | plus _ _ ix iy =>
    exact cube.mpr fun x => (abs_add_le ..).trans (add_le_add (cube.mp ix x) (cube.mp iy x))
  | scale s _ ih =>
    exact cube.mpr fun x => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (cube.mp ih _) (abs_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- FabricTest -/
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
theorem Profile.stack (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    [NeZero j] (hk : 2*exponent (Vertex (Bool × Fin j)) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ f, Stacked (Fin j) d t K x.level 1 f →
    |pair (rawPrime d h l x-Y x) f| ≤ ε := by
  have hm := o.access (masked_test w (k+1) hd hk hd hh (half_pos he))
  filter_upwards [hm,o.tends.eventually_ge_atTop t,o.span hd,hY.error _ (half_pos he)]
    with x hx hn h₀ hc
  let : NeZero (span d x.modulus) := ⟨h₀.ne'⟩
  rintro _ ⟨u,hu,χ,hχ,hi,rfl⟩
  let a : Fin j → Fin K → ℕ := fun _ _ => t
  have hv : χ*weave d a u ∈ Cube x.Space 1 := by
    simpa only [one_mul] using cube_mult hχ (weave_bound (b:=d) a hu)
  have h₁ := hx a (fun _ _ => ht) (fun _ _ => hn) u hu χ hχ hi
  rw [Sample.err,error_adj] at h₁
  have h₂ := physical (g:=rawTrace d h l x - Y x) hv
  rw [pair_symm,one_mul] at h₂
  have heq : pair (rawPrime d h l x - Y x) (χ*weave d a u) =
      pair (rawPrime d h l x - rawTrace d h l x) (χ*weave d a u) +
      pair (rawTrace d h l x - Y x) (χ*weave d a u) := by
    simp only [pair_sub]
    ring
  change |pair (rawPrime d h l x - Y x) (χ*weave d a u)| ≤ ε
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add h₁ (h₂.trans hc)).trans_eq (add_halves _))

theorem Profile.on_fabric (hY : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (ht : 0 < t)
    (hZ : Fabric o d t Y') :
    Fades o (fun x => pair (rawPrime d h l x-Y x) (Y' x)) := by
  intro ε he
  obtain ⟨D,hD,hd'⟩ := hY.energy hd hh
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous (f:=fun t => Real.sqrt (D*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨j,hj,hj'⟩ := hZ _ hδ
  let : NeZero j := ⟨hj.ne'⟩
  obtain ⟨K,hK⟩ := exists_gt (2*exponent (Vertex (Bool × Fin j)))
  obtain ⟨q,A,hq⟩ := hj' K
  have he' : 0 < ε/2 / (|A|+1) := by positivity
  filter_upwards [hd',hq,hY.stack hd hh ht hK he',o.tends.eventually_ge_atTop q]
    with x hx hz hy hn
  obtain ⟨u,hu,h₂⟩ := hz
  have hp := hu.pair_bound (v:=rawPrime d h l x-Y x) (fun f hf => hy f (hf.widen hn))
  have ht' := (mul_le_mul_of_nonneg_right (show A ≤ |A|+1 from
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) he'.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  exact (pair_near hx h₂ (hp.trans ht')).trans ((add_le_add_left hc _).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- FabricAlong -/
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

def JointTest (d h b t K j q : ℕ) (T₀ : Envelope) (v : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ f : ZMod X → ℝ, ProbeShape X d h K T₀ f →
    ∀ g : ZMod X → ℝ, Stacked (Fin j) d t K q 1 g →
    |joint v (ray _ d h) (ray _ d b) f g| ≤ ε

def depthBill (j : ℕ) := max (max (2*exponent (Vertex (Bool × Bool × Fin j)))
  (lanes (Bool × Fin j))) (2*exponent (Vertex (Option Unit)))

def narrowAt (p₀ : Setting) (i : ℕ) : FieldAt := fun x => p₀.narrow i x.level x.period
def ownBase : FieldAt := fun x => localBase x.level x

theorem Run.joint_own (o : Run s (k+1) l η) (hi : Serves (Option Unit) (p₀.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    [NeZero j] (hK : depthBill j < K) (q : ℕ) (T₀ : Envelope) (he : 0 < ε) :
    ∀ᶠ x in o.models, JointTest d h b t K j q T₀ (narrowAt p₀ i x - ownBase x) ε := by
  obtain ⟨hw,hk⟩ := max_lt_iff.mp hK
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
  refine o.sitewise (P:=fun n N [_] => JointTest d h b t K j q T₀
    (p₀.narrow i n N - wheelRaw n (wheel n.factorial*N)) ε) ?_
  filter_upwards [Setting.lane_compare hi hd hb ht h₁ h₂ hk (div_pos he T₀.pos),
    eventually_ge_atTop h,eventually_ge_atTop q,eventually_ge_atTop T₀.index]
    with n hn hhn hq hw
  filter_upwards [hn] with N hN
  intro _ f hf g hg
  choose u hu χ hχ hχ' hf' using fun r => hf.slide (ray _ d h r)
  have hc := hN _ (hg.widen hq) h hh hhn u (fun i => cube.mp (hu i)) χ hχ
    (fun i => inv_widen (wheel_chain hw) (hχ' i))
  have ht' := (mul_le_mul_of_nonneg_left hc T₀.pos.le).trans_eq (mul_div_cancel₀ _ T₀.pos.ne')
  refine le_trans (le_of_eq ?_) ht'
  rw [←abs_of_pos T₀.pos,←abs_mul,joint,expect_comm,along,mul_expect]
  refine congrArg abs (expect_congr rfl ?_)
  intro r _
  rw [mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [hf',Pi.sub_apply,Pi.sub_apply,wheelRaw_eq,Pi.mul_apply]
  ring


end
end Linnik2.Cubes.Full.Half

end
