import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U29
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger030 for the common LinnikFiveUnconditional environment.

/- HazelBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma mass_damp [NeZero X] {w v : ZMod X → ℝ}
    (hv : v ∈ Cube (ZMod X) D) : wsize w v ≤ Model.mass w * D^2 := by
  rw [Model.mass,expect_mul]
  refine expect_le_expect fun y _ => ?_
  refine mul_le_mul (le_abs_self _) ?_ (sq_nonneg _) (abs_nonneg _)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cube.mp hv y) _

lemma bump_near [NeZero X] [NeZero (span d X)] (hf : f ∈ Cube (ZMod X) 1)
    (hh : Near m d h k j f A (ε/2))
    (h₀ : Model.mass (terrain n X d h - terrain m X d h) ≤ δ)
    (hd : δ*(1+|A|)^2 ≤ ε/2) :
    ∃ g, Built m d h k j g A ∧ wsize (1+terrain n X d h) (f-g) ≤ ε := by
  obtain ⟨g,hg,hg'⟩ := hh
  have hb : f-g ∈ Cube (ZMod X) (1+|A|) := cube.mpr fun y =>
    (abs_sub ..).trans (add_le_add (cube.mp hf y) ((cube.mp hg.cap y).trans (le_abs_self A)))
  refine ⟨g,hg,?_⟩
  change wsize (1+terrain m X d h) (f-g) ≤ ε/2 at hg'
  have ht : wsize ((1+terrain n X d h)-(1+terrain m X d h)) (f-g) ≤ ε/2 := by
    rw [add_sub_add_left_eq_sub]
    exact (mass_damp hb).trans ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans hd)
  rw [wsize_diff] at ht
  linarith only [ht,hg']


end
end Linnik2.Cubes.Full.Half

end

/- HazelPattern -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma fixed_trial [NeZero X] (hq : wheel q.factorial ∣ X)
    (hm : q ≤ m) (hf : f ∈ Cube (ZMod X) D)
    {g : ℝ → ℝ}
    (ht : ∀ χ ∈ Cube (ZMod X) 1, Invariant (wheel m.factorial) χ →
    ∀ ψ ∈ Cube (ZMod X) 1, Invariant (wheel m.factorial) ψ →
    ∀ u ∈ Cube (ZMod X) (residueMass q.factorial*D),
      Near m d h k j (Pattern d h (fun a b t => g (a+b*t)) χ ψ u) A ε) :
    Near m d h k j (g ∘ slope q X d h f) A ε := by
  have hh := ht 0 (cube_zero zero_le_one) (fun _ _ => rfl) _ (ridge_contraction q X d h)
    (inv_widen (wheel_chain hm) (ridge_inverse_period hq d h)) _ (cube_mult (raw_cap q X) hf)
  convert hh using 1
  funext y
  simp only [comp_apply,slope,Pattern,Pi.zero_apply,zero_add,Pi.inv_apply,div_eq_inv_mul]
  rfl

theorem fixed_fabric (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hD : 0 < D) (hF : BoundedAt 𝒱 F D) (q : ℕ)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ u, |g u| ≤ 1) :
    WeightedFabric 𝒱 d h h (fun x => g ∘ fixedFlow q d h F x) := by
  intro ε he
  have hB := mul_pos (zero_lt_one.trans_le (residue_ge q.factorial)) hD
  obtain ⟨j,hj⟩ := (stable_continuous hd hh hB hc _ (half_pos he)).exists
  refine ⟨j,fun K => ?_⟩
  obtain ⟨A,hA⟩ := hj K
  obtain ⟨δ,hδ,_,h₀⟩ := tiny_continuous (f:=fun t => t*(1+|A|)^2)
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨m,hm,hm',hm''⟩ := (hA.and ((o.ground_approx hd hh hδ).and
    (eventually_ge_atTop q))).exists
  refine ⟨m,A,?_⟩
  unfold BoundedAt at hF
  filter_upwards [hF,(o.span hd).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv,
    hm'.filter_mono hv,(o.space_tends.eventually hm).filter_mono hv] with x hf hs hn hy ht
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have hw : wheel m.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right ..)
  have hh' := fixed_trial ((wheel_chain hm'').trans hw) hm'' hf (ht hw)
  exact bump_near (cube.mpr fun _ => hg _) hh' hy h₀


end
end Linnik2.Cubes.Full.Half

end

/- HazelTest -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def lossGate (δ t : ℝ) := rise δ (-t) ^ 2

lemma gate_unit (δ u : ℝ) : |lossGate δ u| ≤ 1 := by
  have h₁ := rise_range δ (-u)
  rw [lossGate,abs_of_nonneg (sq_nonneg _),sq]
  exact (mul_le_of_le_one_right h₁.1 h₁.2).trans h₁.2

lemma gate_loss {b u v : ℝ} (hb : 0 ≤ b) (hd : 0 < δ) :
    max (-(b*u)) 0 ≤ -(b*u*lossGate δ v)+b*(2*δ)+b*(u-v)^2/δ := by
  have hl := rise_loss hd (-u) (-v)
  rw [neg_sub_neg,abs_sub_comm,neg_mul] at hl
  have hy : |u-v| ≤ δ+(u-v)^2/δ := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hd]
    linarith only [sq_nonneg (|u-v|-δ),sq_abs (u-v),sq_nonneg δ,sq_nonneg (u-v)]
  have hv : max (-u) 0 ≤ -(u*lossGate δ v)+2*δ+(u-v)^2/δ := by
    unfold lossGate
    linarith only [hl,hy]
  have hh := mul_le_mul_of_nonneg_left hv hb
  rw [mul_max_of_nonneg _ _ hb,mul_neg,mul_zero] at hh
  exact hh.trans_eq (by ring)

lemma gate_total [NeZero X] (hd : 0 < δ) (hz : ∀ x, 0 ≤ z x)
    (hm : (𝔼 x, z x) = 2) (hf : wsize z (f-g) ≤ δ^2) :
    (𝔼 x, max (-((z*f) x)) 0) ≤ -pair (z*f) (lossGate δ ∘ g)+5*δ := by
  have h := expect_le_expect (s:=univ) fun x _ => gate_loss (u:=f x) (v:=g x) (hz x) hd
  simp only [expect_add_distrib,expect_neg_distrib,←expect_mul,hm,←expect_div] at h
  have h₁ : (𝔼 x, z x*(f x-g x)^2)/δ ≤ δ := (div_le_iff₀ hd).mpr (hf.trans_eq (sq δ))
  simp only [Model.pair,Pi.mul_apply,comp_apply]
  linarith only [h,h₁]


end
end Linnik2.Cubes.Full.Half

end

/- HazelNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

theorem Lives.fixed_near (hF : Lives 𝒱 1 F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∃ A, StableBound 𝒱 1 A ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize ((1+ground d h) x) (flow d h F x-fixedFlow m d h A x) ≤ ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨A,hA,ha⟩ := hF _ hδ
  refine ⟨A,hA,?_⟩
  filter_upwards [hA.flow_close hv hd hh hδ] with m hm
  filter_upwards [ha,hm,(o.span hd).filter_mono hv] with x hx hy hs
  change wsize ((1+ground d h) x) (flow d h A x-fixedFlow m d h A x) ≤ ε/4 at hy
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  refine (dock_add (v:=flow d h A x) (ground_positive d h x)).trans ?_
  have h₁ : wsize ((1+ground d h) x) (flow d h F x-flow d h A x) ≤ ε/4 := by
    rw [flow,flow,←slope_sub]
    exact (slope_energy _ _ _).trans hx
  linarith only [h₁,hy]


abbrev diffuse (d h : ℕ) (V : FieldAt) := backShift d h (liveWeight*V)

lemma flow_id (d h : ℕ) (F : FieldAt) (x : Sample) :
    diffuse d h F x = ((1+ground d h) x)*flow d h F x := by
  funext y
  rw [Pi.mul_apply,Pi.add_apply,Pi.one_apply,Pi.add_apply,Pi.one_apply,flow,slope,ground,
    mul_div_cancel₀ _ (terrain_pos ..).ne']
  rfl

lemma runout_id (d h : ℕ) (S : Selection) (F : FieldAt) (x : Sample) :
    runout d h S F x = backShift d h (portion S) x - diffuse d h F x := by
  rw [runout,backShift,Pi.sub_apply,map_sub]
  rfl

lemma ground_two (d h : ℕ) (x : Sample) [NeZero (span d x.modulus)] :
    (𝔼 y, (1+ground d h) x y) = 2 := by
  simp only [Pi.add_apply,Pi.one_apply,expect_add_distrib,expect_const univ_nonempty]
  have hx' : (𝔼 y, ground d h x y) = 1 := terrain_mean (dvd_mul_right _ _) _
  rw [hx',one_add_one_eq_two]


end
end Linnik2.Cubes.Full.Half

end

/- HazelPositive -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def deficit (F : FieldAt) (x : Sample) := 𝔼 y, max (-(F x y)) 0

theorem Represents.shift_positive (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h) :
    FadesAt 𝒱 (deficit (diffuse d h V)) := by
  intro ε he
  let δ := ε/6
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨A,hA,ha⟩ := (hV.close.shallow hv).fixed_near hv hd hh (pow_pos hδ 2)
  obtain ⟨m,hm⟩ := ha.exists
  obtain ⟨D,hD,hb⟩ := hA.bounded hv
  have ht := fixed_fabric hv hd hh hD hb m
    (show Continuous (lossGate δ) by unfold lossGate rise;fun_prop) (gate_unit δ)
  filter_upwards [hV.fabric hv hd hh hh ht _ hδ,hm,(o.span hd).filter_mono hv]
    with x hx hy hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have h₁ := gate_total hδ (ground_positive d h x) (ground_two d h x) hy
  rw [←flow_id] at h₁
  have h₂ : 0 ≤ pair (backShift d h (portion S) x) (lossGate δ ∘ fixedFlow m d h A x) :=
    expect_nonneg fun y _ => mul_nonneg
      (Model.shift_positive _ (fun z => (portion_range S x z).1) y) (sq_nonneg _)
  rw [overlap,runout_id,Model.pair_sub] at hx
  rw [deficit,abs_of_nonneg (expect_nonneg fun _ _ => le_max_right ..)]
  have heq : 6*δ = ε := by unfold δ; ring
  linarith only [h₁,h₂,(abs_le.mp hx).2,heq]


end
end Linnik2.Cubes.Full.Half

end

/- BeechPiece -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def sliceAt (d h : ℕ) (V U : FieldAt) : FieldAt :=
  fun x y => min (max (diffuse d h V x y) 0) (leveled d h U x y)

lemma Profile.slice_range (hu : Profile o d h U) (V : FieldAt) (x : Sample) (y : x.Space) :
    0 ≤ sliceAt d h V U x y ∧ sliceAt d h V U x y ≤ leveled d h U x y :=
  ⟨le_min (le_max_right ..) (hu.leveled_nonneg x y),min_le_right ..⟩

lemma slice_error {a b c : ℝ} (hc : 0 ≤ c) :
    |a-min (max a 0) c| ≤ max (-a) 0 + max (-b) 0 + |a+b-c| := by
  have h₀ := le_max_right (-a) 0
  have h₁ := le_max_right (-b) 0
  have h₂ := le_max_left (-a) 0
  have h₃ := le_max_left (-b) 0
  rcases le_total a 0 with ha|ha
  · rw [max_eq_right ha,min_eq_left hc,sub_zero,abs_of_nonpos ha]
    linarith only [h₁,h₂,abs_nonneg (a+b-c)]
  rw [max_eq_left ha]
  rcases le_total a c with h|h
  · rw [min_eq_left h,sub_self,abs_zero]
    exact add_nonneg (add_nonneg h₀ h₁) (abs_nonneg _)
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h₀,h₃,le_abs_self (a+b-c)]

lemma diffuse_total (d h : ℕ) (V : FieldAt) (x : Sample) :
    diffuse d h V x + diffuse d h (totalDensity-V) x = rawTrace d h neutral x := by
  simp only [diffuse,backShift,Pi.mul_apply,Pi.sub_apply,←map_add,←mul_add, add_sub_cancel,totalDensity,totalResidue,Pi.add_apply,Pi.one_apply,rawTrace,traceRay,
    density,color_trivial,one_mul]
  rw [add_comm]
  rfl


end
end Linnik2.Cubes.Full.Half

end

/- BeechTotal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma Profile.level_gap (hU : Profile o d h U) (V : FieldAt) (x : Sample) :
    Model.mass (diffuse d h V x - sliceAt d h V U x) ≤
    deficit (diffuse d h V) x + deficit (diffuse d h (totalDensity-V)) x +
    (Model.mass (rawTrace d h neutral x - U x) + excess (U x) (ground d h x)) := by
  have h₀ := level_error d h U totalResidue x
  simp only [totalResidue,sub_self,mul_zero,map_zero,sub_zero] at h₀
  refine le_trans ?_ (add_le_add le_rfl h₀)
  simp only [deficit,Model.mass,←expect_add_distrib,Pi.sub_apply]
  refine expect_le_expect fun y _ => ?_
  have ht : traceAt d h totalResidue x y =
      diffuse d h V x y + diffuse d h (totalDensity-V) x y :=
    (congrFun (diffuse_total d h V x) y).symm
  rw [ht,abs_sub_comm (leveled d h U x y)]
  exact slice_error (hU.leveled_nonneg x y)

variable {o₀ : Run s (k+1) neutral η}

theorem Represents.slice_mass (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (hd : 0 < d) (hh : 0 < h)
    (hu : Profile o₀ d h U) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, Model.mass (diffuse d h V x - sliceAt d h V U x) ≤ ε := by
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [hV.shift_positive hv hd hh _ hδ,(hV.other hv hk).shift_positive hv hd hh _ hδ,
    (hu.error _ hδ).filter_mono hv,(hu.cap hd hh _ hδ).filter_mono hv] with x hx hy hz ht
  refine (hu.level_gap V x).trans ?_
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).2,hz,(abs_le.mp ht).2]


end
end Linnik2.Cubes.Full.Half

end

/- BeechConvex -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma convex_step {s y z : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (y-1)^2 ≤ s*(1*z+1*(y-s*(z+1)))^2+(1-s)*(0*z+1*(y-s*(z+1)))^2 +
      (s-1)^2 + 2*(s-1)*(y-s) := by
  linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht)) (sq_nonneg z)]

lemma convex_budget {s r y z : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hy : y ≤ Crown.jointPrice 1 1 s + 0.05)
    (hz : z ≤ Crown.jointPrice 0 1 s + 0.05) (hr : |r-s| ≤ 0.05) :
    s*y+(1-s)*z+(s-1)^2+2*(s-1)*(r-s) ≤ 5 := by
  unfold Crown.jointPrice at hy hz
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 (sub_nonneg.mpr ht)
  linarith only [mul_le_mul_of_nonneg_left hy hs,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht),
    hh,sq_nonneg (s-0.72),hs,ht]


end
end Linnik2.Cubes.Full.Half

end

/- BeechEnergy -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma class_cost (l : (ZMod w)ˣ) (S : Selection) (V : FieldAt) (x : Sample)
    (hm : (𝔼 y, painted l x y) = 1)
    (hw : ∀ y, 0 ≤ painted l x y) :
    wsize (painted l x) ((V-1) x) ≤
      localShare l S x*wsize (painted l x) (mixAt l S 1 1 V x) +
      (1-localShare l S x)*wsize (painted l x) (mixAt l S 0 1 V x) +
      (localShare l S x-1)^2 + 2*(localShare l S x-1)*(pair (painted l x) (V x)-localShare l S x) := by
  let s := localShare l S x
  have hs := share01 l S x
  have h := expect_le_expect (s:=univ) fun y _ => mul_le_mul_of_nonneg_left
    (convex_step (s:=s) (y:=V x y) (z:=totalResidue x y) hs.1 hs.2) (hw y)
  have he (y : x.Space) : painted l x y * (s-1)^2 = (s-1)^2 * painted l x y := mul_comm ..
  have ha : (𝔼 y, painted l x y * (V x y - s)) = pair (painted l x) (V x)-s := by
    simp only [mul_sub,expect_sub_distrib,←expect_mul,hm,one_mul,Model.pair]
  simp only [mul_add (painted l x _),mul_left_comm (painted l x _) s,mul_left_comm (painted l x _) (1-s),
    mul_left_comm (painted l x _) (2*(s-1)),he,expect_add_distrib,←mul_expect,ha,hm,mul_one] at h
  simp only [wsize,mixAt,totalDensity,Pi.smul_apply,multAt,Pi.sub_apply,Pi.one_apply,
    Pi.add_apply,smul_eq_mul]
  exact h


end
end Linnik2.Cubes.Full.Half

end

/- BeechBudget -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

lemma Represents.painted_cost [NeZero w] (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) :
    ∀ᶠ x in 𝒱, wsize (painted l x) ((V-1) x) ≤ 5 := by
  have he : (0:ℝ) < 0.05 := by norm_num
  filter_upwards [hV.covariance hv hk l hw 1 1 he,hV.covariance hv hk l hw 0 1 he,
    hV.local_mean hv l hw _ he,(o₀.tends.eventually_ge_atTop q).filter_mono hv]
    with x hx hy hz hn
  have hm : (𝔼 y, painted l x y) = 1 := by
    rw [painted,liveWeight,show wheelRaw x.level x.modulus =
      omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
    exact mass_unit (hw.trans (wheel_chain hn)) l
  exact (class_cost l S V x hm (fun y => (paint_le l x y).1)).trans
    (convex_budget (share01 l S x).1 (share01 l S x).2 hx hy hz)

theorem Represents.base_budget (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (q : ℕ) :
    ∀ᶠ x in 𝒱, Budget (wheel q.factorial) (primeBase x) ((V-1) x) 5 := by
  filter_upwards [eventually_all.mpr (fun l => hV.painted_cost hv hk l (dvd_refl (wheel q.factorial))),
    (o₀.tends.eventually_ge_atTop q).filter_mono hv] with x hx hn
  have h₀ : wheelRaw x.level x.modulus = omegaW x.level.factorial (N:=x.period) :=
    funext wheelRaw_eq
  simp only [painted,liveWeight,h₀] at hx
  rw [primeBase,h₀]
  exact budget_of_classes (wheel_chain hn) hx


end
end Linnik2.Cubes.Full.Half

end

/- MaplePad -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {a : J → Fin k → ℕ}

omit [Fintype I] in
lemma panel_sum (a : J → Fin k → ℕ) (g : I → ZMod X → ℝ)
    (hg : ∀ i, Panel d a D (g i)) (s : Finset I) :
    Panel d a (s.card*D) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,?_⟩
    funext y
    simp [rowSum,fullTest,probeList]
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (hg i).add ih

lemma Panel.pad (hf : Panel d a D f) (ha : ∀ i j, 0 < a i j ∧ a i j ≤ n) :
    Panel d (label (m:=k) (C:=n)) (Fintype.card J*D) f := by
  obtain ⟨u,hu,rfl⟩ := hf
  let g (i : J) := fullTest X d (a i) (u i)
  have hg (i : J) : Panel d (label (m:=k) (C:=n)) D (g i) := by
    obtain ⟨v,hv⟩ := label_of (a i) (ha i)
    unfold g
    rw [←hv]
    exact Panel.single _ _ _ (cube.mpr (hu i))
  have heq : rowSum d a u = ∑ i, g i := by funext y;simp only [rowSum,Finset.sum_apply,g]
  rw [heq,←card_univ]
  exact panel_sum _ g hg _


end
end Linnik2.Cubes.Full.Half

end

/- MapleFit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

theorem Lives.resolution (hV : Lives 𝒱 (k+1) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (he : 0 < ε) :
    ∃ Q : Resolution s, ∀ᶠ x in 𝒱, ∃ g, Q.has (k+1) g ∧
      wsize (primeBase x) (V x-g) ≤ ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨F,hF,hf⟩ := hV _ hδ
  obtain ⟨m,⟨J,hJ,a,D,hD,ha,hu⟩,hm⟩ := ((hF.panels hv hk hδ).and
    (eventually_ge_atTop s)).exists
  let n := ∑ i, ∑ j, a i j
  have hb (i j) : 0 < a i j ∧ a i j ≤ n := by
    refine ⟨ha i j, (single_le_sum (f:=a i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ?_⟩
    exact single_le_sum (f:=fun i => ∑ j, a i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨⟨m,n,Fintype.card J*D+1,hm,by positivity⟩,?_⟩
  filter_upwards [hf,hu] with x hx hy
  obtain ⟨g,hg,hg'⟩ := hy
  rw [split_combined] at hg'
  have ht := (le_add_of_nonneg_left (wsize_nn (prime_nn x) _)).trans hg'
  refine ⟨g,(hg.pad hb).raise (le_add_of_nonneg_right zero_le_one),?_⟩
  exact (dock_add (v:=F x) (live_nn x)).trans (by linarith only [hx,ht])


end
end Linnik2.Cubes.Full.Half

end

/- MapleClose -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

lemma Lives.train_close (hV : Lives 𝒱 (k+1) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (he : 0 < ε) :
    ∃ Q : Resolution s, ∃ U : FieldAt, ∃ D : ℝ, 0 < D ∧
    ∀ᶠ x in 𝒱, Q.has (k+1) (U x) ∧ (∀ z, |U x z| ≤ D) ∧
      wsize (primeBase x) (V x-U x) ≤ ε := by
  obtain ⟨Q,hQ⟩ := hV.resolution hv hk he
  let D := (Fintype.card (Table (k+1) Q.count) : ℝ) * Q.radius + 1
  have hp := Q.pos
  let R (x : Sample) (f : x.Func) := Q.has (k+1) f ∧ wsize (primeBase x) (V x-f) ≤ ε
  let U : FieldAt := fun x => if h : ∃ f, R x f then h.choose else 0
  refine ⟨Q,U,D,by unfold D;positivity,?_⟩
  filter_upwards [hQ,(o₀.span (Nat.factorial_pos Q.stage)).filter_mono hv] with x hx hs
  have h₀ : ∃ f, R x f := hx
  have hu : R x (U x) := by rw [show U x = h₀.choose from dite_eq_left h₀];exact h₀.choose_spec
  let : NeZero (span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  exact ⟨hu.1,fun z => (Resolution.cap_of_has rfl hu.1 z).trans
    (le_add_of_nonneg_right zero_le_one),hu.2⟩


end
end Linnik2.Cubes.Full.Half

end

/- MapleSettle -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

structure PieceFit (𝒱 : Ultrafilter Sample) (Z U V : FieldAt) (q : ℕ) (D δ ε : ℝ) : Prop where
  fit : ∀ᶠ x in 𝒱, (∃ z : x.Func, Shade q z ∧ V x = shadeOff (U x) z) ∧
    (∀ y, |V x y| ≤ D) ∧ wsize (primeBase x) ((Z-1) x - V x) ≤ δ
  fee : ∀ r : ℕ, ∀ᶠ x in 𝒱, Allowance r (primeBase x) ((Z-1) x - V x) ε

theorem Represents.settle (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hδ : 0 < δ) :
    ∃ Q : Resolution s, ∃ U : FieldAt, ∃ D : ℝ, 0 < D ∧
      (∀ᶠ x in 𝒱, Q.has (k+1) (U x) ∧ (∀ z, |U x z| ≤ D)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ V : FieldAt, PieceFit 𝒱 Z U V q D δ ε := by
  obtain ⟨Q,U,D,hD,hu⟩ := (hZ.close.sub (stable_one hv).lives).train_close hv hk (half_pos hδ)
  refine ⟨Q,U,D,hD,hu.mono fun _ hx => ⟨hx.1,hx.2.1⟩,fun ε he => ?_⟩
  have hi : ∀ᶠ x in 𝒱, wsize (primeBase x) (U x) ≤ D^2 := by
    filter_upwards [hu] with x hx
    rw [←one_mul (D^2),←base_mass x,expect_mul]
    exact expect_le_expect fun y _ => mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((hx.2.1 y).trans (le_abs_self _))) (raw_nn ..)
  obtain ⟨q,χ,hχ,hv'⟩ := choose_shade hi he
  refine ⟨q,fun x => shadeOff (U x) (χ x),⟨?_,?_⟩⟩
  · filter_upwards [hu,hχ,hZ.base_budget hv hk q] with x hx hχ' hb
    exact ⟨⟨_,hχ'.1,rfl⟩,hχ'.1.bound hx.2.1,
      (shade_gap (raw_nn x.level x.modulus) hb hχ'.1 hχ'.2 hx.2.2).trans_eq (by ring)⟩
  · intro r
    filter_upwards [hv' r,hZ.base_budget hv hk r] with x hx hb
    exact allowance_of_mark (raw_nn x.level x.modulus) hb hx


end
end Linnik2.Cubes.Full.Half

end

/- MapleCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

lemma Profile.slice_bound (hY : Profile o d H U) (Z : FieldAt) (x : Sample)
    (hv : ∀ z, |V x z| ≤ D) (y : x.Space) :
    |(sliceAt d H Z U x - traceAt d H V x) y| ≤ (D+6)*ground d H x y := by
  have hu : (1+V x) ∈ Cube x.Space (1+D) := cube.mpr fun z => by
    rw [Pi.add_apply,Pi.one_apply]
    exact (abs_add_le ..).trans (add_le_add (abs_one.le) (hv z))
  obtain ⟨h₁,h₂⟩ := hY.slice_range Z x y
  have h₃ := h₂.trans (level_five U d H x y)
  have h₄ : |traceAt d H V x y| ≤ ground d H x y * (1+D) := by
    rw [trace_at]
    exact shift_scaled _ (live_nn x) hu _
  rw [Pi.sub_apply]
  exact (abs_sub ..).trans ((add_le_add ((abs_of_nonneg h₁).trans_le h₃) h₄).trans_eq (by ring))

theorem Represents.slice_trace (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (hd : 0 < d) (hh : 0 < H)
    (hu : Profile o₀ d H U) (V : FieldAt) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, Model.mass (sliceAt d H Z U x - traceAt d H V x -
      shift (-(ray x.modulus d H)) (primeBase x * ((Z-1) x - V x))) ≤ ε := by
  filter_upwards [hZ.slice_mass hv hk hd hh hu he] with x hx
  have heq : shift (-(ray x.modulus d H)) (primeBase x * ((Z-1) x - V x)) =
      diffuse d H Z x - traceAt d H V x := by
    rw [diffuse,backShift,Pi.mul_apply,trace_at,←map_sub,Pi.sub_apply,Pi.one_apply]
    change _ = shift _ (primeBase x * Z x - primeBase x * (1+V x))
    rw [←mul_sub,sub_add_eq_sub_sub]
  rw [heq,sub_sub_sub_cancel_right]
  simp only [Model.mass,Pi.sub_apply] at hx ⊢
  simpa only [abs_sub_comm (sliceAt d H Z U x _)] using hx


end
end Linnik2.Cubes.Full.Half

end

/- MaplePreserve -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}
lemma PieceFit.preserve (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hV : PieceFit 𝒱 Z U V i D δ σ) (hD : 0 < D) (hc : Rates o₀ d H u j C)
    (hp : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D (D+6) R σ B K)
    (m q : ℕ) :
    ∀ᶠ x in 𝒱, wsize (wPair m q u j x) (sliceAt d H Z Y₀ x - traceAt d H V x) ≤ ε := by
  have hb := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨K,hK,hp'⟩ := hp _ hb
  obtain ⟨r,hr⟩ := (o₀.ground_approx hd hh hK).exists
  let p := m+q+r
  filter_upwards [hV.fit,hV.fee p,hZ.base_budget hv hk p,hr.filter_mono hv,
    hZ.slice_trace hv hk hd hh hY V hK,(hc m q r).filter_mono hv,
    (o₀.tends.eventually_ge_atTop p).filter_mono hv] with x hfit ha hz hground hm hx hn
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have h₀ := aligned_wheels (m:=m) (q:=q) (r:=r) (by unfold p;omega)
    (by unfold p;omega) (by unfold p;omega) hw d H u j
  exact hx.preserve h₀ hp' (by positivity) hb
    (fun z => (le_abs_self _).trans (cube.mp (raw_cap m _) z)) hz ha hfit.2.1 hfit.2.2
    (hY.slice_bound Z _ hfit.2.1) hm hground


end
end Linnik2.Cubes.Full.Half

end

/- MapleFilter -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

lemma PieceFit.relax (h : PieceFit 𝒱 Z U V i D δ σ) (hd : δ ≤ ε) (ha : σ ≤ α) :
    PieceFit 𝒱 Z U V i D ε α := by
  refine ⟨h.fit.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hd⟩,fun r => ?_⟩
  filter_upwards [h.fee r] with x hx
  intro v hv
  exact (hx v hv).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha zero_le_two))

def trains (𝒱 : Ultrafilter Sample) (s k : ℕ) (Z : FieldAt) : Filter FieldAt where
  sets := {P | ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, 0 < D → ∃ σ : ℝ, 0 < σ ∧
    ∀ i U V, FromTrain 𝒱 s k V → PieceFit 𝒱 Z U V i D δ σ → V ∈ P}
  univ_sets := ⟨1,one_pos,fun _ _ => ⟨1,one_pos,fun _ _ _ _ _ => Set.mem_univ _⟩⟩
  sets_of_superset := by
    rintro P Q ⟨δ,hδ,h⟩ hQ
    refine ⟨δ,hδ,fun D hD => ?_⟩
    obtain ⟨σ,hσ,h₀⟩ := h D hD
    exact ⟨σ,hσ,fun i U V hv ht => hQ (h₀ i U V hv ht)⟩
  inter_sets := by
    rintro P Q ⟨δ,hδ,h⟩ ⟨δ',hδ',h'⟩
    refine ⟨_,lt_min hδ hδ',fun D hD => ?_⟩
    obtain ⟨σ,hσ,h₀⟩ := h D hD
    obtain ⟨σ',hσ',h₁⟩ := h' D hD
    exact ⟨_,lt_min hσ hσ',fun i U V hv ht =>
      ⟨h₀ i U V hv (ht.relax (min_le_left ..) (min_le_left ..)),
        h₁ i U V hv (ht.relax (min_le_right ..) (min_le_right ..))⟩⟩


end
end Linnik2.Cubes.Full.Half

end

/- MapleReach -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

theorem Represents.trains_neBot (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    NeBot (trains 𝒱 s (k+1) Z) := by
  refine ⟨fun h => ?_⟩
  have hh : ∀ᶠ _ in trains 𝒱 s (k+1) Z, False := by rw [h];simp
  obtain ⟨δ,hδ,ht⟩ := hh
  obtain ⟨Q,U,D,hD,hu,hU⟩ := hZ.settle hv hk hδ
  obtain ⟨σ,hσ,h₀⟩ := ht D hD
  obtain ⟨i,V,hV⟩ := hU σ hσ
  refine h₀ i U V ⟨Q,i,D,hD,?_⟩ hV
  filter_upwards [hu,hV.fit] with x hx hx'
  obtain ⟨z,hz,hz'⟩ := hx'.1
  exact ⟨U x,z,hx.1,hx.2,hz,hz'⟩

lemma trained (𝒱 : Ultrafilter Sample) (s k : ℕ) (Z : FieldAt) :
    ∀ᶠ V in trains 𝒱 s k Z, FromTrain 𝒱 s k V :=
  ⟨1,one_pos,fun _ _ => ⟨1,one_pos,fun _ _ _ h _ => h⟩⟩

lemma train_close (𝒱 : Ultrafilter Sample) (s k : ℕ) (Z : FieldAt) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s k Z, ∀ᶠ x in 𝒱, wsize (liveWeight x) ((Z-1) x - V x) ≤ ε :=
  ⟨ε,he,fun _ _ => ⟨1,one_pos,fun _ _ _ _ h => h.fit.mono fun _ hx => hx.2.2⟩⟩


end
end Linnik2.Cubes.Full.Half

end

/- MapleTurn -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}
lemma PieceFit.ref_preserve (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hV : PieceFit 𝒱 Z U V i D δ σ) (hD : 0 < D) (hc : RefRates o₀ d H u j C)
    (hp : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D (D+6) R σ B K)
    (m q : ℕ) :
    ∀ᶠ x in 𝒱, ∀ c : x.Space,
      wsize (returnTo (wPair m q u j x) c) (sliceAt d H Z Y₀ x - traceAt d H V x) ≤ ε := by
  have hb := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨K,hK,hp'⟩ := hp _ hb
  obtain ⟨r,hr⟩ := (o₀.ground_approx hd hh hK).exists
  let p := m+q+r
  filter_upwards [hV.fit,hV.fee p,hZ.base_budget hv hk p,hr.filter_mono hv,
    hZ.slice_trace hv hk hd hh hY V hK,(hc m q r).filter_mono hv,
    (o₀.tends.eventually_ge_atTop p).filter_mono hv] with x hfit ha hz hground hm hx hn
  intro c
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have h₀ := aligned_reflect (m:=m) (q:=q) (r:=r) (by unfold p;omega)
    (by unfold p;omega) (by unfold p;omega) hw c d H u j
  exact (hx c).preserve h₀ hp' (by positivity) hb
    (fun z => (le_abs_self _).trans (cube.mp (raw_cap m _) (c-z))) hz ha hfit.2.1 hfit.2.2
    (hY.slice_bound Z _ hfit.2.1) hm hground


end
end Linnik2.Cubes.Full.Half

end

/- MapleDirect -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}
theorem Represents.direct_traces (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ m i : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m i u j x) (sliceAt d H Z Y₀ x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o₀.find_rates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  exact ⟨σ,hσ,fun _ _ _ _ hV => hV.preserve hZ hk hY hd hh hv hD hc hp'⟩

theorem Represents.return_traces (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ m i : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m i u j x) c) (sliceAt d H Z Y₀ x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o₀.find_refRates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  exact ⟨σ,hσ,fun _ _ _ _ hV => hV.ref_preserve hZ hk hY hd hh hv hD hc hp'⟩


end
end Linnik2.Cubes.Full.Half

end

/- MapleFixed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

open Linnik2.Pier
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}

theorem Represents.direct_fixed (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m i u j x) (sliceAt d H Z Y₀ x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  filter_upwards [trained 𝒱 s (k+1) Z,hZ.direct_traces hv hk hY hd hh ht hj hd'] with V hV hv'
  filter_upwards [hV.square_change hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [hv' m i,hq m hm i] with x hx hx'
  have hz : ∀ z, 0 ≤ wPair m i u j x z := fun z =>
    mul_nonneg (raw_nn m x.modulus z) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two)
    (mul_le_mul_of_nonneg_left hx' zero_le_two)).trans_eq (by ring))

theorem Represents.return_fixed (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m i u j x) c) (sliceAt d H Z Y₀ x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  filter_upwards [trained 𝒱 s (k+1) Z,hZ.return_traces hv hk hY hd hh ht hj hd'] with V hV hv'
  filter_upwards [hV.square_return hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [hv' m i,hq m hm i] with x hx hx'
  intro c
  have hz : ∀ z, 0 ≤ returnTo (wPair m i u j x) c z := fun z =>
    mul_nonneg (raw_nn m x.modulus (c-z)) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left (hx c) zero_le_two)
    (mul_le_mul_of_nonneg_left (hx' c) zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- PlumMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

lemma flat_size [NeZero X] [NeZero (span 1 X)] (hw : wheel m.factorial ∣ X)
    (hf : ∀ c : ZMod X, wsize (returnTo (wheelRaw m X*(terrain 0 X 1 1)^2) c) f ≤ ε) :
    Model.size f ≤ ε := by
  have hs : ∀ c : ZMod X, wsize (returnTo (wheelRaw m X) c) f ≤ ε :=
    fun c => le_trans (expect_le_expect fun y _ =>
      mul_le_mul_of_nonneg_right (unit_dom hw (c-y)) (sq_nonneg (f y))) (hf c)
  have h : (𝔼 c, wsize (returnTo (wheelRaw m X) c) f) ≤ 𝔼 _c : ZMod X, ε :=
    expect_le_expect fun c _ => hs c
  rw [expect_const univ_nonempty,wsize_eq_mean] at h
  exact h
where
  wsize_eq_mean :
      (𝔼 c, wsize (returnTo (wheelRaw m X) c) f) = Model.size f := by
    unfold wsize Model.size
    rw [expect_comm]
    refine expect_congr rfl fun y _ => ?_
    rw [←expect_mul,show (𝔼 c, returnTo (wheelRaw m X) c y) = 1 from
      (Fintype.expect_equiv (Equiv.subRight y) _ (wheelRaw m X)
        (fun _ => rfl)).trans (raw_mean hw),one_mul]

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}

theorem Represents.flat_fixed (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
        Model.size (sliceAt d H Z Y₀ x - fixedTrace q d H V x) ≤ ε := by
  filter_upwards [hZ.return_fixed hv hk hY hd hh zero_lt_one zero_lt_one he] with V hV
  filter_upwards [hV] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  exact flat_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) hx


end
end Linnik2.Cubes.Full.Half

end

/- PlumTracks -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}

/-- The fixed-wheel functions approximate a nonnegative minorant in flat mean square.
    The outer parameter can encode simultaneous approximations to many prime subsets. -/
def Tracks (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (a : ι → ℕ → FieldAt) (U : FieldAt) :=
  ∃ F : FieldAt, (∀ x y, 0 ≤ F x y ∧ F x y ≤ U x y) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ x in 𝒱, Model.size (F x) ≤ D) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      Model.size (F x-a u q x) ≤ ε

lemma Tracks.reflect (ha : Tracks 𝒱 ℱ a U) (c : Origin) :
    Tracks 𝒱 ℱ (fun u q => opposite c (a u q)) (opposite c U) := by
  obtain ⟨F,hF,⟨D,hD,hd⟩,hf⟩ := ha
  refine ⟨opposite c F,fun x y => hF x _,⟨D,hD,hd.mono fun x hx =>
    (turn_size (c x) (F x)).le.trans hx⟩,fun ε he => ?_⟩
  filter_upwards [hf ε he] with u hu
  filter_upwards [hu] with q hq
  filter_upwards [hq] with x hx
  exact (turn_size (c x) (F x-a u q x)).le.trans hx

lemma Tracks.advance (ha : Tracks 𝒱 ℱ a U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (h : ℕ) :
    Tracks 𝒱 ℱ (fun u q => forward d h (a u q)) (forward d h U) := by
  obtain ⟨F,hF,⟨D,hD,hd'⟩,hf⟩ := ha
  refine ⟨forward d h F,?_,⟨D,hD,?_⟩,fun ε he => ?_⟩
  · intro x y
    refine ⟨shift_positive _ (fun z => (hF x z).1) y,?_⟩
    exact expect_le_expect fun i _ => (hF x _).2
  · filter_upwards [hd',(o.span hd).filter_mono hv] with x hx hs
    let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
    exact (shift_short _ (F x)).trans hx
  filter_upwards [hf ε he] with u hu
  filter_upwards [hu] with q hq
  filter_upwards [hq,(o.span hd).filter_mono hv] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  unfold forward
  rw [←map_sub]
  exact (shift_short _ _).trans hx


end
end Linnik2.Cubes.Full.Half

end

/- PlumOverlap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}

lemma flat_rotate [NeZero X] {u v : ZMod X → ℝ}
    (hf : Model.size f ≤ A) (hg : Model.size g ≤ B) (he : 0 < ε)
    (hx : Model.size (f-u) ≤ min 1 (ε^2 / B)) (hy : Model.size (g-v) ≤ ε^2/(2*A+2))
    (hb : 0 < B) (hp : |pair f g| ≤ ε) : |pair u v| ≤ 3*ε := by
  have hA := (size_nn _).trans hf
  have hu : Model.size u ≤ 2*A+2 := by
    have h := (size_minus f (f-u)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hf zero_le_two)
      (mul_le_mul_of_nonneg_left (le_min_iff.mp hx).1 zero_le_two))
    rwa [sub_sub_cancel,mul_one] at h
  have h₁ := pair_abs_bound (le_min_iff.mp hx).2 hg
  have h₂ := pair_abs_bound hy hu
  rw [div_mul_cancel₀ _ hb.ne',sqrt_sq he.le,pair_sub,abs_le] at h₁
  rw [div_mul_cancel₀ _ (by positivity),sqrt_sq he.le,pair_sub,pair_symm g u,pair_symm v u,
    abs_le] at h₂
  rw [abs_le] at hp ⊢
  constructor <;> linarith only [h₁,h₂,hp]

theorem Tracks.disjoint (ha : Tracks 𝒱 ℱ a U) (hb : Tracks 𝒱 ℱ b₀ V)
    (hp : FadesAt 𝒱 (overlap U V)) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (a i q x) (b₀ i q x)| ≤ ε := by
  obtain ⟨F,hF,⟨A,hA,hf⟩,hf'⟩ := ha
  obtain ⟨G,hG,⟨B,hB,hg⟩,hg'⟩ := hb
  have h₀ : 0 < ε/3 := by positivity
  filter_upwards [hf' (min 1 ((ε/3)^2/B)) (by positivity),
    hg' ((ε/3)^2/(2*A+2)) (by positivity)] with i hi hj
  filter_upwards [hi,hj] with q hq hq'
  filter_upwards [hf,hg,hp _ h₀,hq,hq'] with x hx hy hz ha hb
  have h : |pair (F x) (G x)| ≤ ε/3 := by
    rw [abs_of_nonneg (show 0 ≤ pair (F x) (G x) from expect_nonneg fun y _ =>
      mul_nonneg (hF x y).1 (hG x y).1)]
    refine le_trans ?_ (abs_le.mp hz).2
    exact expect_le_expect fun y _ => mul_le_mul (hF x y).2 (hG x y).2 (hG x y).1
      ((hF x y).1.trans (hF x y).2)
  exact (flat_rotate hx hy h₀ ha hb hB h).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- PlumFit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}

abbrev traced (r : ι → FieldAt) (d h : ℕ) (i : ι) (q : ℕ) :=
  fixedTrace q d h (r i)

lemma Represents.tracks (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (ht : Tendsto L₁ ℱ (trains 𝒱 s (k+1) Z))
    (hu : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h) :
    Tracks 𝒱 ℱ (traced L₁ d h) U := by
  obtain ⟨D,hD,h₀⟩ := hu.moment (by decide : 2 ≤ 8)
  have hm (x : Sample) (y : x.Space) : 0 ≤ sliceAt d h Z U x y ∧
      sliceAt d h Z U x y ≤ U x y :=
    ⟨(hu.slice_range Z x y).1,(hu.slice_range Z x y).2.trans (min_le_left ..)⟩
  refine ⟨sliceAt d h Z U,hm,⟨D,hD,?_⟩,fun _ he =>
    ht.eventually (hZ.flat_fixed hv hk hu hd hh he)⟩
  filter_upwards [h₀.filter_mono hv] with x hx
  exact le_trans (expect_le_expect fun y _ =>
    pow_le_pow_left₀ (hm x y).1 (hm x y).2 2) hx

lemma trains_le (𝒱 : Ultrafilter Sample) (k : ℕ) (Z : FieldAt) (h : i ≤ j) :
    trains 𝒱 j k Z ≤ trains 𝒱 i k Z := by
  rintro P ⟨δ,hδ,h₀⟩
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨σ,hσ,h₁⟩ := h₀ D hD
  refine ⟨σ,hσ,?_⟩
  rintro n U V ⟨B,i,D,hD,hb⟩
  let B' : Resolution _ := ⟨B.stage,B.count,B.radius,h.trans B.high,B.pos⟩
  exact h₁ n U V ⟨B',i,D,hD,hb⟩


end
end Linnik2.Cubes.Full.Half

end

/- PlumFamily -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}

abbrev entire : Selection := fun _ => Set.univ

lemma portion_all : portion entire = primeField := by
  funext x y
  simp [portion,Ink.mask,entire]

structure ModelsPart (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (k : ℕ)
    (S : Selection) (Z : FieldAt) (L₁ : ι → FieldAt) : Prop where
  rep : Represents 𝒱 k (portion S) Z
  tends : ∀ s : ℕ, Tendsto L₁ ℱ (trains 𝒱 s k Z)

abbrev Bundle := Selection → FieldAt

def bundleAt (S : Selection) (b : Bundle) := b S

theorem RefinesAll.represent (hv : RefinesAll o₀ 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    ∃ (R : Bundle) (ℱ : Filter Bundle), NeBot ℱ ∧ R entire = totalDensity ∧
      ∀ S, ModelsPart 𝒱 ℱ (k+1) S (R S) (bundleAt S) := by
  have hV : ∀ S, ∃ V, Represents 𝒱 (k+1) (portion S) V ∧
      (S = entire → V = totalDensity) := by
    intro S
    by_cases h : S = entire
    · exact ⟨totalDensity,by rw [h,portion_all];exact (o₀.atLevel 0).prime_rep (hv _) hk,fun _ => rfl⟩
    obtain ⟨V,hV⟩ := (o₀.atLevel 0).portion_rep (hv _) hk S
    exact ⟨V,hV,fun he => (h he).elim⟩
  choose R hR using hV
  let f (S : Selection) (n : ℕ) := trains 𝒱 n (k+1) (R S)
  let p (S : Selection) := ⨅ n, f S n
  refine ⟨R,Filter.pi p,Filter.pi_neBot.mpr ?_,(hR entire).2 rfl,
    fun S => ⟨(hR S).1, fun n => (tendsto_eval_pi p S).mono_right (iInf_le (f S) n)⟩⟩
  intro S
  have hd : Directed (· ≥ ·) (f S) := fun i j => ⟨max i j,
    trains_le _ _ _ (le_max_left ..),trains_le _ _ _ (le_max_right ..)⟩
  exact iInf_neBot_of_directed' hd fun n => (hR S).1.trains_neBot (hv n) hk


end
end Linnik2.Cubes.Full.Half

end

/- PlumZeros -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}

lemma ModelsPart.traces (hp : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hh : 0 < h) :
    Tracks 𝒱 ℱ (traced L₁ d h) (𝒵 d d h) :=
  hp.rep.tracks (hv d) hk (hp.tends d) ((hz d).forms d hd le_rfl h hh) hd hh

theorem ModelsPart.pairs (h₁ : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (h₂ : ModelsPart 𝒱 ℱ (k+1) T V L₂)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hu : 0 < u) (v b : ℕ) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |overlap (traced L₁ d (2^u+2^v) i q) (opposite aim (traced L₂ d (2^b) i q)) x| ≤ ε := by
  have hP := h₁.traces hv hz hk hd (show 0 < 2^u+2^v by positivity)
  have hQ := h₂.traces hv hz hk hd (show 0 < 2^b by positivity)
  exact hP.disjoint (hQ.reflect aim) (((hz d).pairs d hd le_rfl u hu v b).at_filter (hv d)) he

theorem ModelsPart.triples (h₁ : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (h₂ : ModelsPart 𝒱 ℱ (k+1) T V L₂)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hu : 0 < u) (v b : ℕ) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |triple d (2^v) aim (traced L₁ d (2^u) i q) (traced L₂ d (2^b) i q) x| ≤ ε := by
  have hP := h₁.traces hv hz hk hd (show 0 < 2^u by positivity)
  have hQ := h₂.traces hv hz hk hd (show 0 < 2^b by positivity)
  exact hP.disjoint ((hQ.reflect aim).advance (hv d) hd (2^v))
    (((hz d).triples d hd le_rfl u hu v b).at_filter (hv d)) he


end
end Linnik2.Cubes.Full.Half

end

/- PearAlong -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

structure Along (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (k : ℕ) (L₁ : ι → FieldAt)
    (U : FieldAt) : Prop where
  stable : ∀ᶠ i in ℱ, StableBound 𝒱 k (L₁ i)
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in ℱ, ∀ᶠ x in 𝒱, wsize (liveWeight x) (U x - L₁ i x) ≤ ε

lemma StableBound.const (hf : StableBound 𝒱 k F) (ℱ : Filter ι) : Along 𝒱 ℱ k (fun _ => F) F :=
  ⟨Eventually.of_forall fun _ => hf,fun _ he => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => by simpa [wsize] using he.le⟩

lemma Along.lives [NeBot ℱ] (h : Along 𝒱 ℱ k L₁ U) : Lives 𝒱 k U := by
  intro ε he
  obtain ⟨i,hi,hi'⟩ := (h.stable.and (h.near ε he)).exists
  exact ⟨_,hi,hi'⟩

lemma Along.add (h : Along 𝒱 ℱ k L₁ U) (h' : Along 𝒱 ℱ k L₂ V) :
    Along 𝒱 ℱ k (fun i => L₁ i + L₂ i) (U+V) := by
  refine ⟨(h.stable.and h'.stable).mono fun _ hi => hi.1.add hi.2,fun δ hδ => ?_⟩
  have hh : 0 < δ/4 := by positivity
  filter_upwards [h.near _ hh,h'.near _ hh] with i hi hi'
  filter_upwards [hi,hi'] with x hx hy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (cost_add (live_nn x) _ _).trans (by linarith only [hx,hy])

lemma Along.mult (h : Along 𝒱 ℱ k L₁ U) (c : Sample → ℝ) (hD : 0 < D)
    (hc : ∀ᶠ x in 𝒱, |c x| ≤ D) :
    Along 𝒱 ℱ k (fun i => multAt c (L₁ i)) (multAt c U) := by
  refine ⟨h.stable.mono fun _ hi => hi.mult c hD hc,fun δ hδ => ?_⟩
  filter_upwards [h.near _ (div_pos hδ (pow_pos hD 2))] with i hi
  filter_upwards [hc,hi] with x hx hy
  have hh : (c x)^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [multAt,multAt,←smul_sub,wsize_smul]
  exact (mul_le_mul hh hy (wsize_nn (live_nn x) _) (sq_nonneg _)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

lemma Along.scale (h : Along 𝒱 ℱ k L₁ U) (c : ℝ) :
    Along 𝒱 ℱ k (fun i => c • L₁ i) (c • U) :=
  h.mult (fun _ => c) (show 0 < |c|+1 by positivity)
    (Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one)

lemma Along.sub (h : Along 𝒱 ℱ k L₁ U) (h' : Along 𝒱 ℱ k L₂ V) :
    Along 𝒱 ℱ k (fun i => L₁ i - L₂ i) (U-V) := by
  simpa only [neg_one_smul,←sub_eq_add_neg] using h.add (h'.scale (-1))


end
end Linnik2.Cubes.Full.Half

end

/- PearSource -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

lemma Along.dye_mul [NeZero w] (ha : Along 𝒱 ℱ k L₁ U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) :
    Along 𝒱 ℱ k (fun i => dye l * L₁ i) (dye l * U) := by
  refine ⟨ha.stable.mono fun _ hi => hi.dye_mul hv l hw,fun δ hδ => ?_⟩
  have ht : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  filter_upwards [ha.near _ (div_pos hδ (pow_pos ht 2))] with i hi
  filter_upwards [hi] with x hx
  rw [Pi.mul_apply,Pi.mul_apply,←mul_sub]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq
    (mul_div_cancel₀ _ (by positivity)))
  rw [wsize,wsize,mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [Pi.mul_apply,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (show (dye l x y)^2 ≤ (w.totient:ℝ)^2 by
    simpa only [sq_abs,dye] using pow_le_pow_left₀ (abs_nonneg _) (cube.mp (color_cube l) y) 2)
    (mul_nonneg (live_nn ..) (sq_nonneg _))

abbrev fields (L₁ : ι → FieldAt) (i : ι) := L₁ i + 1

lemma ModelsPart.along (hp : ModelsPart 𝒱 ℱ k S U L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    Along 𝒱 ℱ k (fields L₁) U := by
  refine ⟨?_,fun _ he => ?_⟩
  · filter_upwards [(hp.tends s).eventually (trained ..)] with i hi
    exact (hi.stable hv).add (stable_one hv)
  filter_upwards [(hp.tends s).eventually (train_close _ _ _ _ he)] with i hi
  filter_upwards [hi] with x hx
  rwa [Pi.sub_apply,Pi.one_apply,sub_right_comm,sub_sub] at hx

lemma ModelsPart.share (hp : ModelsPart 𝒱 ℱ k S U L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (l : (ZMod w)ˣ) (T : Selection) :
    Along 𝒱 ℱ k (fun i => multAt (localShare l T) (fields L₁ i)) (multAt (localShare l T) U) :=
  (hp.along hv).mult _ zero_lt_one (Eventually.of_forall fun x => by
    rw [abs_of_nonneg (share01 l T x).1]
    exact (share01 l T x).2)


end
end Linnik2.Cubes.Full.Half

end

/- PearSize -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem Along.same_size (ha : Along 𝒱 ℱ k L₁ U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |wsize (fixedWeight q x) (L₁ i x) - wsize (liveWeight x) (U x)| ≤ ε := by
  obtain ⟨D,hD,hb⟩ := ha.lives.energy hv
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun r => 2*Real.sqrt (D*r)+r)
    (by fun_prop) (by simp) (half_pos he)
  filter_upwards [ha.stable,ha.near _ hδ] with i hi hi'
  filter_upwards [hi.same_size hv hk (half_pos he)] with q hq
  filter_upwards [hq,hi',hb] with x hx hy hz
  rw [abs_sub_comm]
  refine (abs_sub_le _ (wsize (liveWeight x) (L₁ i x)) _).trans
    ((add_le_add ?_ hx).trans_eq (add_halves _))
  rw [wsize_taylor]
  have hh := weighted_cs (live_nn x) hz hy
  have hn := wsize_nn (live_nn x) (U x-L₁ i x)
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,hy,hn,hd]

lemma Along.cap (ha : Along 𝒱 ℱ k L₁ U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize (fixedWeight q x) (L₁ i x) ≤ D := by
  obtain ⟨D,hD,hb⟩ := ha.lives.energy hv
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [ha.same_size hv hk zero_lt_one] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq,hb] with x hx hy
  linarith only [hy,(abs_le.mp hx).2]


end
end Linnik2.Cubes.Full.Half

end

/- PearPair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

lemma paired_square [NeZero X] (z f g : ZMod X → ℝ) :
    wsize z (f+g) - wsize z (f-g) = 4*pair (z*f) g := by
  simp only [wsize,Model.pair,mul_expect,←expect_sub_distrib]
  exact expect_congr rfl fun y _ => by simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply];ring

theorem Along.same_pair (ha : Along 𝒱 ℱ k L₁ U) (hb : Along 𝒱 ℱ k L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (fixedWeight q x * L₁ i x) (L₂ i x) - pair (liveWeight x * U x) (V x)| ≤ ε := by
  filter_upwards [(ha.add hb).same_size hv hk he,(ha.sub hb).same_size hv hk he] with i hi hj
  filter_upwards [hi,hj] with q hq hq'
  filter_upwards [hq,hq'] with x hx hy
  simp only [Pi.add_apply,Pi.sub_apply,abs_le] at hx hy
  have h₁ := paired_square (fixedWeight q x) (L₁ i x) (L₂ i x)
  have h₂ := paired_square (liveWeight x) (U x) (V x)
  rw [abs_le]
  constructor <;> linarith only [hx,hy,h₁,h₂,he]

def tinted (l : (ZMod w)ˣ) (q : ℕ) (x : Sample) : x.Func := color l * fixedWeight q x

theorem Along.conditional [NeZero w] (ha : Along 𝒱 ℱ k L₁ U)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      |wsize (tinted l m x) (L₁ i x) - wsize (painted l x) (U x)| ≤ ε := by
  filter_upwards [(ha.dye_mul hv l hw).same_pair ha hv hk he] with i hi
  filter_upwards [hi] with m hm
  filter_upwards [hm] with x hx
  have h₀ (z f : x.Func) : wsize (color l * z) f = pair (z * (color l * f)) f := by
    simp only [wsize,Model.pair,Pi.mul_apply]
    exact expect_congr rfl fun y _ => by ring
  rw [painted,tinted,h₀,h₀]
  exact hx


end
end Linnik2.Cubes.Full.Half

end

/- PearMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem ModelsPart.fixed_mean [NeZero w] (h : ModelsPart 𝒱 ℱ k S U L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (tinted l m x) (fields L₁ i x) - localShare l S x| ≤ ε := by
  have h₁ : StableBound 𝒱 k (dye l) := by
    simpa only [mul_one] using (stable_one (k:=k) hv).dye_mul hv l hw
  filter_upwards [(h₁.const ℱ).same_pair (h.along hv) hv hk (half_pos he)] with i hi
  filter_upwards [hi] with m hm
  filter_upwards [hm,h.rep.local_mean hv l hw _ (half_pos he)] with x hx hy
  rw [tinted,mul_comm _ (fixedWeight m x)]
  rw [painted,mul_comm _ (liveWeight x)] at hy
  exact (abs_sub_le _ (pair (liveWeight x * dye l x) (U x)) _).trans ((add_le_add hx hy).trans_eq (add_halves _))

omit [NeBot ℱ] in
lemma ModelsPart.offset (h : ModelsPart 𝒱 ℱ k entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : Along 𝒱 ℱ k L₁ totalResidue := by
  simpa only [fields,totalDensity,add_sub_cancel_right] using
    (h.along hv).sub ((stable_one hv).const ℱ)

def fixedMix (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) (L₁ L₂ : ι → FieldAt) (i : ι) :=
  α • L₁ i + β • (fields L₂ i - multAt (localShare l S) (fields L₁ i))

omit [NeBot ℱ] in
lemma ModelsPart.mix (h : ModelsPart 𝒱 ℱ k entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ k S U L₂) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (l : (ZMod w)ˣ) (α β : ℝ) :
    Along 𝒱 ℱ k (fixedMix l S α β L₁ L₂) (mixAt l S α β U) :=
  ((h.offset hv).scale α).add (((hS.along hv).sub (h.share hv l S)).scale β)


end
end Linnik2.Cubes.Full.Half

end

/- PearBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def fixedTri (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ)
    (L₁ L₂ L₃ : ι → FieldAt) (i : ι) :=
  fixedMix l S α β L₁ L₂ i + fixedMix l T 0 γ L₁ L₃ i

theorem Apart.fixed_covariance [NeZero w] (hST : Apart S T)
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β γ : ℝ) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize (tinted l m x) (fixedTri l S T α β γ L₁ L₂ L₃ i x) ≤
        Crown.chargePrice α (tagVar l S T β γ x) + ε := by
  have ha : Along 𝒱 ℱ (k+1) (fixedTri l S T α β γ L₁ L₂ L₃) (triField l S T α β γ U V) :=
    (h.mix hS hv l α β).add (h.mix hT hv l 0 γ)
  filter_upwards [ha.conditional hv (Nat.succ_pos _) l hw (half_pos he)] with i hi
  filter_upwards [hi] with m hm
  filter_upwards [hm,hST.covariance hS.rep hT.rep hv hk l hw α β γ (half_pos he)] with x hx hy
  linarith only [hy,(abs_le.mp hx).2]


end
end Linnik2.Cubes.Full.Half

end

/- FigTrace -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}


lemma PieceFit.shaded (h : PieceFit 𝒱 totalDensity U V i D δ ε) :
    ShadeFit 𝒱 U V i D δ ε := by
  refine ⟨?_,?_⟩
  · simpa only [totalDensity,add_sub_cancel_right,totalResidue] using h.fit
  simpa only [totalDensity,add_sub_cancel_right,totalResidue] using h.fee

theorem Profile.full_direct_traces
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) totalDensity,
      ∀ m i : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m i u j x) (leveled d H Y₀ x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o₀.find_rates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  exact ⟨σ,hσ,fun _ _ _ _ hV => hV.shaded.preserve hY hd hh hv hD hc hp'⟩

theorem Profile.full_return_traces
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) totalDensity,
      ∀ m i : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m i u j x) c) (leveled d H Y₀ x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o₀.find_refRates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  exact ⟨σ,hσ,fun _ _ _ _ hV => hV.shaded.ref_preserve hY hd hh hv hD hc hp'⟩


end
end Linnik2.Cubes.Full.Half

end

/- FigFixed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ} {M K : ℝ}

variable {Y₀ : FieldAt} {u : ℕ}

theorem Profile.full_direct_fixed
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) totalDensity,
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m i u j x) (leveled d H Y₀ x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  filter_upwards [trained 𝒱 s (k+1) totalDensity,Profile.full_direct_traces hv hY hd hh ht hj hd'] with V hV hv'
  filter_upwards [hV.square_change hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [hv' m i,hq m hm i] with x hx hx'
  have hz : ∀ z, 0 ≤ wPair m i u j x z := fun z =>
    mul_nonneg (raw_nn m x.modulus z) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two)
    (mul_le_mul_of_nonneg_left hx' zero_le_two)).trans_eq (by ring))

theorem Profile.full_return_fixed
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hY : Profile o₀ d H Y₀) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) totalDensity,
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m i u j x) c) (leveled d H Y₀ x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  filter_upwards [trained 𝒱 s (k+1) totalDensity,Profile.full_return_traces hv hY hd hh ht hj hd'] with V hV hv'
  filter_upwards [hV.square_return hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [hv' m i,hq m hm i] with x hx hx'
  intro c
  have hz : ∀ z, 0 ≤ returnTo (wPair m i u j x) c z := fun z =>
    mul_nonneg (raw_nn m x.modulus (c-z)) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left (hx c) zero_le_two)
    (mul_le_mul_of_nonneg_left (hx' c) zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- FigNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

def FixedNear (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (a : ι → ℕ → FieldAt) (U : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
    wsize (fixedWeight q x) (U x-a i q x) ≤ ε

lemma ModelsPart.direct (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h) :
    FixedNear 𝒱 ℱ (traced L₁ d h) (leveled d h U) := by
  intro ε he
  filter_upwards [(hp.tends s).eventually
    (Profile.full_direct_fixed hv hU hd hh zero_lt_one zero_lt_one he)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  exact (unit_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans hx

lemma ModelsPart.reflected (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (α : Origin) :
    FixedNear 𝒱 ℱ (fun i q => opposite α (traced L₁ d h i q)) (opposite α (leveled d h U)) := by
  intro ε he
  filter_upwards [(hp.tends s).eventually
    (Profile.full_return_fixed hv hU hd hh zero_lt_one zero_lt_one he)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  have h₁ := hx (α x)
  rw [←wsize_turn] at h₁
  exact (unit_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans h₁


end
end Linnik2.Cubes.Full.Half

end

/- FigSilent -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def Silent (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (L₁ : ι → FieldAt)
    (a : ι → ℕ → FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
    |pair (fixedWeight q x * L₁ i x) (a i q x)| ≤ ε

theorem FixedNear.silent (ha : FixedNear 𝒱 ℱ a U) (hl : Along 𝒱 ℱ k L₁ V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (hs : Invisible 𝒱 k V U) : Silent 𝒱 ℱ L₁ a := by
  intro ε he
  obtain ⟨D,hD,hb⟩ := hl.cap hv hk
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun r => 2*r + Real.sqrt (D*(4*r)))
    (by fun_prop) (by simp) he
  obtain ⟨G,hG,hg,h₀⟩ := hs _ hδ
  filter_upwards [hl.same_pair (hG.const ℱ) hv hk hδ,ha _ hδ,hb] with i hi hj hb'
  filter_upwards [hi,hj,hb',hg] with q hq hq' hh hg'
  filter_upwards [hq,hq',hh,hg',h₀] with x hx hy hz hu hv'
  have hw (y : x.Space) : 0 ≤ fixedWeight q x y := raw_nn ..
  have hm : wsize (fixedWeight q x) (G x-a i q x) ≤ 4*δ := by
    have hu' : wsize (fixedWeight q x) (G x-U x) ≤ δ := (wsize_reverse ..).trans_le hu
    exact (dock_add (v:=U x) hw).trans (by linarith only [hu',hy])
  have h₁ := weighted_cs hw hz hm
  rw [pair_symm,Model.pair_sub,pair_symm (G x),pair_symm (a i q x)] at h₁
  rw [abs_le] at hx hv' h₁ ⊢
  constructor <;> linarith only [hx,hv',h₁,hd]


end
end Linnik2.Cubes.Full.Half

end

/- FigOne -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

abbrev reflectedTrace (L₁ : ι → FieldAt) (d h : ℕ) (i : ι) (q : ℕ) :=
  opposite aim (traced L₁ d h i q)

lemma ModelsPart.direct_silent (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (leveled d h U)) :
    Silent 𝒱 ℱ L₂ (traced L₁ d h) :=
  (hp.direct hv hU hd hh).silent hl hv (Nat.succ_pos _)
    (hV.invisible hv (fun _ he => hU.near_unturned hd hh hv he) hs)

lemma ModelsPart.mirror_silent (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (opposite aim (leveled d h U))) :
    Silent 𝒱 ℱ L₂ (reflectedTrace L₁ d h) := by
  refine (hp.reflected hv hU hd hh aim).silent hl hv (Nat.succ_pos _) ?_
  refine hV.invisible hv ?_ hs
  intro ε he
  obtain ⟨G,hG,hg⟩ := hU.near_turn hd hh zero_lt_one zero_lt_one aim hv he
  exact ⟨_,hG,hg.plain hv⟩

structure SingleZeros (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (L₁ L₂ L₃ : ι → FieldAt) :
    Prop where
  front : ∀ d, 0 < d → ∀ u v,
    Silent 𝒱 ℱ (fields L₂) (traced L₁ d (2^(u+1)+2^v))
  back : ∀ d, 0 < d → ∀ u v,
    Silent 𝒱 ℱ (fields L₃) (reflectedTrace L₁ d (2^(u+1)+2^v))
  front_one : ∀ d, 0 < d → ∀ b,
    Silent 𝒱 ℱ (fun i => fields L₁ i - fields L₃ i) (traced L₁ d (2^b))
  back_one : ∀ d, 0 < d → ∀ b,
    Silent 𝒱 ℱ (fun i => fields L₁ i - fields L₂ i) (reflectedTrace L₁ d (2^(b+2)))


end
end Linnik2.Cubes.Full.Half

end

/- FigCombined -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem ThreeParts.single_zeros (hP : ThreeParts 𝒱 (k+1) 𝒵 C S T)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃) :
    SingleZeros 𝒱 ℱ L₁ L₂ L₃ := by
  have h := hp.along (hv s)
  have hs := hS.along (hv s)
  have ht := hT.along (hv s)
  have hs' := hS.rep.other (hv s) hk
  have ht' := hT.rep.other (hv s) hk
  constructor
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hp.direct_silent hS.rep hs (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front d hd u v)
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hp.mirror_silent hT.rep ht (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.back d hd u v)
  · intro d hd b
    have hh : 0 < 2^b := by positivity
    exact hp.direct_silent ht' (h.sub ht) (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front_one d hd b)
  intro d hd b
  have hh : 0 < 2^(b+2) := by positivity
  exact hp.mirror_silent hs' (h.sub hs) (hv d) ((hz d).forms d hd le_rfl _ hh)
    hd hh (hP.back_one d hd b)


end
end Linnik2.Cubes.Full.Half

end

/- LimeMasked -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

lemma masked_pair (x : Sample) (p z v f g : x.Func) :
    pair (p-z*v) (f*g) = pair (p*f) g - pair (z*(f*v)) g := by
  rw [Model.pair,Model.pair,Model.pair,←expect_sub_distrib]
  exact expect_congr rfl fun y _ => by simp only [Pi.mul_apply,Pi.sub_apply];ring

lemma portion_color (S : Selection) (x : Sample)
    (hp : (𝔼 y, primeField x y) ≤ 2) {g : x.Func}
    (hg : restrSq (P x.modulus) (S x) g ≤ B) (l : (ZMod w)ˣ) :
    |pair (portion S x * color l) g| ≤ Real.sqrt ((2*(w.totient:ℝ)^2)*B) := by
  have hn (y : x.Space) := (portion_range S x y).1
  have hh : wsize (portion S x) (color l) ≤ 2*(w.totient:ℝ)^2 := by
    exact (wsize_bounded hn (color_cube l)).trans (mul_le_mul_of_nonneg_right
      ((expect_le_expect fun y _ => (portion_range S x y).2).trans hp) (sq_nonneg _))
  have he : wsize (portion S x) g = restrSq (P x.modulus) (S x) g :=
    expect_congr rfl fun y _ => by rw [portion,primeField,mul_comm (Ink.mask ..)]
  rw [←he] at hg
  exact weighted_cs hn hh hg

lemma masked_hop (hδ : 0 < δ) (hc : δ + Real.sqrt (D*(4*C*δ+δ)) ≤ ε/2)
    (hh : |α| ≤ Real.sqrt (D*(4*C*δ+δ))) (hz : |α - β| ≤ ε/2) : |β| ≤ ε := by
  rw [abs_le] at hh hz ⊢
  constructor <;> linarith only [hh,hz,hδ,hc]

theorem Represents.masked_invisible [NeZero w] (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ G, StableBound 𝒱 k G ∧ WheelClose 𝒱 G U ε)
    (hs : Separates 𝒱 k C S U) : Invisible 𝒱 k (dye l*V) U := by
  intro ε he
  let D := 2*(w.totient:ℝ)^2
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous
    (f:=fun t => t + Real.sqrt (D*(4*C*t+t))) (by fun_prop) (by simp) (half_pos he)
  obtain ⟨G,hG,hg⟩ := hu δ hδ
  refine ⟨G,hG,hg.mono (by linarith only [hc,Real.sqrt_nonneg (D*(4*C*δ+δ)),he]),?_⟩
  filter_upwards [hs hG hg δ hδ,o.prime_two hv,
    hV.reads (dye l * G) (hG.dye_mul hv l hw) _ (half_pos he)] with x hx hy hz
  simp only [dye,Pi.mul_apply] at hz ⊢
  rw [masked_pair x (portion S x) (liveWeight x) (V x) (color l) (G x)] at hz
  exact masked_hop hδ hc (portion_color S x hy hx l) hz


end
end Linnik2.Cubes.Full.Half

end

/- LimeResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def MaskedSilent (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (L₁ : ι → FieldAt)
    (a : ι → ℕ → FieldAt) :=
  ∀ (q w : ℕ) [NeZero w] (l : (ZMod w)ˣ), w ∣ wheel q.factorial →
    Silent 𝒱 ℱ (fun i => dye l * L₁ i) a

lemma ModelsPart.direct_masked (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (leveled d h U)) :
    MaskedSilent 𝒱 ℱ L₂ (traced L₁ d h) := by
  intro q w _ l hw
  exact (hp.direct hv hU hd hh).silent (hl.dye_mul hv l hw) hv (Nat.succ_pos _)
      (hV.masked_invisible hv l hw (fun _ he => hU.near_unturned hd hh hv he) hs)

lemma ModelsPart.mirror_masked (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (opposite aim (leveled d h U))) :
    MaskedSilent 𝒱 ℱ L₂ (reflectedTrace L₁ d h) := by
  intro q w _ l hw
  refine (hp.reflected hv hU hd hh aim).silent (hl.dye_mul hv l hw) hv (Nat.succ_pos _) ?_
  refine hV.masked_invisible hv l hw ?_ hs
  intro ε he
  obtain ⟨G,hG,hg⟩ := hU.near_turn hd hh zero_lt_one zero_lt_one aim hv he
  exact ⟨_,hG,hg.plain hv⟩

structure MaskedZeros (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (L₁ L₂ L₃ : ι → FieldAt) :
    Prop where
  front : ∀ d, 0 < d → ∀ u v,
    MaskedSilent 𝒱 ℱ (fields L₂) (traced L₁ d (2^(u+1)+2^v))
  back : ∀ d, 0 < d → ∀ u v,
    MaskedSilent 𝒱 ℱ (fields L₃) (reflectedTrace L₁ d (2^(u+1)+2^v))
  front_one : ∀ d, 0 < d → ∀ b,
    MaskedSilent 𝒱 ℱ (fun i => fields L₁ i - fields L₃ i) (traced L₁ d (2^b))
  back_one : ∀ d, 0 < d → ∀ b,
    MaskedSilent 𝒱 ℱ (fun i => fields L₁ i - fields L₂ i) (reflectedTrace L₁ d (2^(b+2)))


theorem ThreeParts.masked_zeros (hP : ThreeParts 𝒱 (k+1) 𝒵 C S T)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃) :
    MaskedZeros 𝒱 ℱ L₁ L₂ L₃ := by
  have h := hp.along (hv s)
  have hs := hS.along (hv s)
  have ht := hT.along (hv s)
  have hs' := hS.rep.other (hv s) hk
  have ht' := hT.rep.other (hv s) hk
  constructor
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hp.direct_masked hS.rep hs (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front d hd u v)
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hp.mirror_masked hT.rep ht (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.back d hd u v)
  · intro d hd b
    have hh : 0 < 2^b := by positivity
    exact hp.direct_masked ht' (h.sub ht) (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front_one d hd b)
  intro d hd b
  have hh : 0 < 2^(b+2) := by positivity
  exact hp.mirror_masked hs' (h.sub hs) (hv d) ((hz d).forms d hd le_rfl _ hh)
    hd hh (hP.back_one d hd b)


end
end Linnik2.Cubes.Full.Half

end

/- LimeCut -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}

def BooleanField (V : FieldAt) := ∀ x y, V x y = 0 ∨ V x y = 1

lemma BooleanField.shrinks (hV : BooleanField V) (x : Sample) (f : x.Func) :
    Model.size (V x*f) ≤ Model.size f := by
  refine expect_le_expect fun y _ => ?_
  rcases hV x y with h|h
  · simp only [Pi.mul_apply,h,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  simp only [Pi.mul_apply,h,one_mul,le_refl]

lemma Tracks.restrict (ha : Tracks 𝒱 ℱ a U) (hV : BooleanField V) :
    Tracks 𝒱 ℱ (fun i q => V*a i q) U := by
  obtain ⟨F,hF,⟨D,hD,hd⟩,hf⟩ := ha
  refine ⟨V*F,?_,⟨D,hD,hd.mono fun x hx => (hV.shrinks x (F x)).trans hx⟩,fun ε he => ?_⟩
  · intro x y
    simp only [Pi.mul_apply]
    rcases hV x y with h|h
    · rw [h,zero_mul]
      exact ⟨le_rfl,(hF x y).1.trans (hF x y).2⟩
    rw [h,one_mul]
    exact hF x y
  filter_upwards [hf ε he] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq] with x hx
  rw [Pi.mul_apply,Pi.mul_apply,←mul_sub]
  exact (hV.shrinks x _).trans hx


end
end Linnik2.Cubes.Full.Half

end

/- LimeLocal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}

theorem ModelsPart.local_pairs (h₁ : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (h₂ : ModelsPart 𝒱 ℱ (k+1) T V L₂)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hu : 0 < u) (v b : ℕ) (hF : BooleanField F) (hG : BooleanField G) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |overlap (F * traced L₁ d (2^u+2^v) i q) (opposite aim (G * traced L₂ d (2^b) i q)) x| ≤ ε := by
  have hP := h₁.traces hv hz hk hd (show 0 < 2^u+2^v by positivity)
  have hQ := h₂.traces hv hz hk hd (show 0 < 2^b by positivity)
  exact (hP.restrict hF).disjoint ((hQ.restrict hG).reflect aim) (((hz d).pairs d hd le_rfl u hu v b).at_filter (hv d)) he

theorem ModelsPart.local_triples (h₁ : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (h₂ : ModelsPart 𝒱 ℱ (k+1) T V L₂)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hu : 0 < u) (v b : ℕ) (hF : BooleanField F) (hG : BooleanField G) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |triple d (2^v) aim (F * traced L₁ d (2^u) i q) (G * traced L₂ d (2^b) i q) x| ≤ ε := by
  have hP := h₁.traces hv hz hk hd (show 0 < 2^u by positivity)
  have hQ := h₂.traces hv hz hk hd (show 0 < 2^b by positivity)
  exact (hP.restrict hF).disjoint (((hQ.restrict hG).reflect aim).advance (hv d) hd (2^v))
    (((hz d).triples d hd le_rfl u hu v b).at_filter (hv d)) he


end
end Linnik2.Cubes.Full.Half

end

/- DateFlat -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

theorem Profile.level_square (hU : Profile o d h U) (hd : 0 < d) (hh : 0 < h)
    (he : 0 < ε) :
    ∀ᶠ x in o.models, Model.size (U x - leveled d h U x) ≤ ε := by
  obtain ⟨D,hD,hb⟩ := hU.moment (by decide : 3 ≤ 8)
  filter_upwards [hb,hU.cap hd hh _ (div_pos (pow_pos he 2) hD)] with x hx hy
  have hn (y : x.Space) : leveled d h U x y ≤ U x y := min_le_left ..
  have hm : Model.mass (U x - leveled d h U x) ≤ ε^2/D := by
    refine le_trans ?_ (abs_le.mp hy).2
    refine expect_le_expect fun y _ => ?_
    rw [Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr (hn y)),leveled]
    rcases le_total (U x y) (4.001*ground d h x y) with h'|h'
    · rw [min_eq_left h',sub_self]
      exact le_max_right ..
    rw [min_eq_right h']
    exact le_max_left ..
  have ht : (𝔼 y, |(U x - leveled d h U x) y|^3) ≤ D := by
    refine le_trans (expect_le_expect fun y _ => pow_le_pow_left₀ (abs_nonneg _) ?_ _) hx
    rw [Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr (hn y))]
    exact sub_le_self _ (hU.leveled_nonneg x y)
  apply le_of_sq_le_sq _ he.le
  refine (mass_to_size _).trans ((mul_le_mul hm ht (expect_nonneg fun _ _ => by positivity)
    (by positivity)).trans_eq (div_mul_cancel₀ _ hD.ne'))

theorem ModelsPart.flat (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      Model.size (U x - traced L₁ d h i q x) ≤ ε := by
  have ht : 0 < ε/4 := by positivity
  filter_upwards [(hp.tends s).eventually
    (Profile.full_return_fixed hv hU hd hh zero_lt_one zero_lt_one ht)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv,(hU.level_square hd hh ht).filter_mono hv]
    with x hx hs h₀ hy
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  have hz := flat_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) hx
  have heq : U x - traced L₁ d h i q x = (U x - leveled d h U x) +
      (leveled d h U x - fixedTrace q d h (L₁ i) x) := (sub_add_sub_cancel ..).symm
  rw [heq]
  exact (size_split ..).trans ((add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two)
    (mul_le_mul_of_nonneg_left hz zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- DateTransfer -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

open Linnik2.Landing
variable {J : Type} {ℱ : Filter J} {L₁ : J → FieldAt}
variable {o₀ : Run s (p+1) neutral η} {𝒵 : ℕ → Screen} {𝒱 : Ultrafilter Sample}

lemma energy_transfer (T : Finset (ZMod X)) (F G : ZMod X → ℝ) :
    energy T G ≤ 2*(energy T F + size (F-G)) := by
  rw [parseval_size]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun _ _ _ => sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
  rw [energy,energy,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hu := split_norm (coeff F y) (-(coeff (F-G) y))
  rw [norm_neg,←sub_eq_add_neg,coeff_sub,sub_sub_cancel] at hu
  rw [coeff_sub]
  exact hu

abbrev fixedPrime (L₁ : J → FieldAt) (i : J) (q : ℕ) (x : Sample) :=
  fixedWeight q x * fields L₁ i x

lemma fixed_shift (L₁ : J → FieldAt) (i : J) (q d h : ℕ) (x : Sample) :
    traced L₁ d h i q x = shift (-(ray x.modulus d h)) (fixedPrime L₁ i q x) := by
  rw [traced,fixedTrace,traceRay,density,color_trivial,one_mul,fixedPrime,fields,
    Pi.add_apply,Pi.one_apply,add_comm (L₁ i x)]
  rfl

lemma score_trace (L₁ : J → FieldAt) (i : J) (q d h : ℕ) (x : Sample)
    (T : Finset x.Space) :
    Orbit.score d h T (fixedPrime L₁ i q x) ≤ energy T (traced L₁ d h i q x) := by
  rw [fixed_shift]
  refine sum_le_sum fun y _ => ?_
  rw [coeff_shift,symb_neg,norm_mul,Complex.norm_conj,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) (symb_bound _ _)
    (by decide : 2 ≤ 40)) (sq_nonneg _)


end
end Linnik2.Orbit.Binary

end

/- DateScore -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

open Linnik2.Landing
variable {J : Type} {ℱ : Filter J} {L₁ : J → FieldAt}
variable {o₀ : Run s (p+1) neutral η} {𝒵 : ℕ → Screen} {𝒱 : Ultrafilter Sample}

theorem fixed_score [Nonempty ι] (hp : ModelsPart 𝒱 ℱ (p+1) entire totalDensity L₁)
    (h𝒱 : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hd : 0 < d) (hv : ∀ i, 0 < v i) (hl : Legal α v β c) (hc : 0 ≤ tariff d c)
    (hu : tariff d c < u) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      Orbit.score d h (cut x.modulus (wheel n.factorial) (assay α v β) u)
        (fixedPrime L₁ i q x) ≤ ε := by
  have hy := (hz d).forms d hd le_rfl _ hh
  have ht : 0 < ε/4 := by positivity
  filter_upwards [profile_linear hy hd hh hd (one_dvd _) hv hl hc hu ht] with n hn
  filter_upwards [hp.flat (h𝒱 d) hy hd hh ht] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq,hn.filter_mono (h𝒱 d)] with x hx hn'
  refine (score_trace ..).trans ((energy_transfer _ (𝒵 d d h x) _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add hn' hx) zero_le_two).trans_eq (by ring)

theorem fixed_linear [Nonempty ι] (hp : ModelsPart 𝒱 ℱ (p+1) entire totalDensity L₁)
    (h𝒱 : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hd : 0 < d) (hv : ∀ i, 0 < v i) (hl : Legal α v β c) (hc : 0 ≤ tariff d c)
    (hu : tariff d c < u) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      energy (cut x.modulus (wheel n.factorial) (assay α v β) u) (fixedPrime L₁ i q x) ≤ ε := by
  have hι := Fintype.card_pos (α:=ι)
  have hb := budget_pos β
  have ht := hc.trans_lt hu
  let R := (budget β/u)^40
  have hr : 0 < R := by unfold R;positivity
  have hδ : 0 < ε/(R*Fintype.card ι) := by positivity
  have hm (j : ι) : 0 < button (α j) (v j) :=
    Nat.mul_pos (hv j) (by positivity)
  have h (j : ι) := fixed_score hp h𝒱 hz hd hv hl hc hu (hm j) hδ
  filter_upwards [eventually_all.mpr h] with n hn
  filter_upwards [eventually_all.mpr hn] with i hi
  filter_upwards [eventually_all.mpr hi] with q hq
  filter_upwards [eventually_all.mpr hq] with x hx
  refine (score_charge (v:=fun j => button (α j) (v j)) (k:=d)
    (fun y hy => pays ht y (mem_filter.mp hy).2.2) hr.le _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hx j) hr.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,mul_div_cancel₀ _ (by positivity)]


end
end Linnik2.Orbit.Binary

end

/- KiwiLower -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}

lemma flat_rotate_gap [NeZero X] {u v : ZMod X → ℝ}
    (hf : Model.size f ≤ A) (hg : Model.size g ≤ B) (he : 0 < ε)
    (hx : Model.size (f-u) ≤ min 1 (ε^2 / B)) (hy : Model.size (g-v) ≤ ε^2/(2*A+2))
    (hb : 0 < B) : |pair u v - pair f g| ≤ 2*ε := by
  have hA := (size_nn _).trans hf
  have hu : Model.size u ≤ 2*A+2 := by
    have h := (size_minus f (f-u)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hf zero_le_two)
      (mul_le_mul_of_nonneg_left (le_min_iff.mp hx).1 zero_le_two))
    rwa [sub_sub_cancel,mul_one] at h
  have h₁ := pair_abs_bound (le_min_iff.mp hx).2 hg
  have h₂ := pair_abs_bound hy hu
  rw [div_mul_cancel₀ _ hb.ne',sqrt_sq he.le,pair_sub,abs_le] at h₁
  rw [div_mul_cancel₀ _ (by positivity),sqrt_sq he.le,pair_sub,pair_symm g u,pair_symm v u,
    abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem Tracks.nonnegative (ha : Tracks 𝒱 ℱ a U) (hb : Tracks 𝒱 ℱ b₀ V)
    (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      -ε ≤ pair (a i q x) (b₀ i q x) := by
  obtain ⟨F,hF,⟨A,hA,hf⟩,hf'⟩ := ha
  obtain ⟨G,hG,⟨B,hB,hg⟩,hg'⟩ := hb
  have h₀ : 0 < ε/2 := by positivity
  filter_upwards [hf' (min 1 ((ε/2)^2/B)) (by positivity),
    hg' ((ε/2)^2/(2*A+2)) (by positivity)] with i hi hj
  filter_upwards [hi,hj] with q hq hq'
  filter_upwards [hf,hg,hq,hq'] with x hx hy ha hb
  have h : 0 ≤ pair (F x) (G x) :=
    expect_nonneg fun y _ => mul_nonneg (hF x y).1 (hG x y).1
  have hz := flat_rotate_gap hx hy h₀ ha hb hB
  linarith only [(abs_le.mp hz).1,h]


end
end Linnik2.Cubes.Full.Half

end

/- KiwiWheel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}

lemma Run.eighth_terrain (o : Run s (t+1) neutral η) (hd : 0 < d) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ᶠ x in o.models,
      (𝔼 y, ground d h x y ^ 8) ≤ C ∧ (𝔼 y, terrain q x.modulus d h y ^ 8) ≤ C := by
  obtain ⟨C,hC,hm⟩ := Strong.Origin.flat_moment hd hh (by decide : 8 ≤ 8)
  refine ⟨C,hC,fun q => ?_⟩
  refine o.on_ring (P₀:=fun n X [_] => (𝔼 y, terrain n X d h y ^ 8) ≤ C ∧
    (𝔼 y, terrain q X d h y ^ 8) ≤ C) ?_
  filter_upwards [eventually_ge_atTop q] with n hn
  filter_upwards [hm n,hm q] with X hx hx'
  intro _ hw
  exact ⟨hx hw,hx' ((wheel_chain hn).trans hw)⟩

abbrev ceilingAt (d h : ℕ) : FieldAt := (4.001:ℝ) • ground d h
abbrev ceilingFixed (d h q : ℕ) : FieldAt :=
  fun x => (4.001:ℝ) • terrain q x.modulus d h

lemma size_scaled [NeZero X] (α : ℝ) (f : ZMod X → ℝ) :
    Model.size (α • f) = α^2*Model.size f := by
  rw [←wsize_one,←wsize_one f,wsize_smul]

theorem Run.ceiling_limit (o : Run s (t+1) neutral η)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in o.models,
      Model.size (ceilingAt d h x - ceilingFixed d h q x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.eighth_terrain hd hh
  let δ := ε/(4.001:ℝ)^2
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [o.ground_approx hd hh (show 0 < δ^2/(2*(1+C)) by positivity)] with q hq
  filter_upwards [hc q,hq] with x hx hm
  have h₁ : Model.size (ground d h x-terrain q x.modulus d h) ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    have h₂ := cubic_diff (fun _ => terrain_nn ..) hx.1 (fun _ => terrain_nn ..) hx.2
    exact (mass_to_size _).trans ((mul_le_mul hm h₂
      (expect_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity)))
  rw [ceilingAt,ceilingFixed,Pi.smul_apply,←smul_sub,size_scaled]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq (mul_div_cancel₀ _ (by norm_num))


end
end Linnik2.Cubes.Full.Half

end

/- KiwiDiff -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}

theorem Tracks.complement (ha : Tracks 𝒱 ℱ a (ceilingAt d h))
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h) :
    Tracks 𝒱 ℱ (fun i q => ceilingFixed d h q - a i q) (ceilingAt d h) := by
  obtain ⟨F,hF,_,hf⟩ := ha
  obtain ⟨C,hC,hc⟩ := o.eighth_terrain hd hh
  have hl (x : Sample) (y : x.Space) : 0 ≤ (ceilingAt d h-F) x y ∧
      (ceilingAt d h-F) x y ≤ ceilingAt d h x y :=
    ⟨sub_nonneg.mpr (hF x y).2,sub_le_self _ (hF x y).1⟩
  refine ⟨_,hl,⟨(4.001:ℝ)^2*(1+C),by positivity,?_⟩,fun ε he => ?_⟩
  · filter_upwards [(hc 0).filter_mono hv] with x hx
    have hu : Model.size (ground d h x) ≤ 1+C :=
      small_moment (fun _ => terrain_nn ..) hx.1 (by decide : 2 ≤ 8)
    refine le_trans (b:=Model.size (ceilingAt d h x)) (expect_le_expect fun y _ =>
      pow_le_pow_left₀ (hl x y).1 (hl x y).2 2) ?_
    rw [ceilingAt,Pi.smul_apply,size_scaled]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have ht : 0 < ε/4 := by positivity
  filter_upwards [hf _ ht] with i hi
  filter_upwards [hi,o.ceiling_limit hd hh ht] with q hq hq'
  filter_upwards [hq,hq'.filter_mono hv] with x hx hy
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact (size_minus ..).trans ((add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two)
    (mul_le_mul_of_nonneg_left hx zero_le_two)).trans_eq (by ring))

lemma Represents.capped (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (ht : Tendsto L₁ ℱ (trains 𝒱 s (k+1) Z))
    (hu : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h) :
    Tracks 𝒱 ℱ (traced L₁ d h) (ceilingAt d h) := by
  obtain ⟨D,hD,h₀⟩ := hu.moment (by decide : 2 ≤ 8)
  have hm (x : Sample) (y : x.Space) : 0 ≤ sliceAt d h Z U x y ∧
      sliceAt d h Z U x y ≤ ceilingAt d h x y :=
    ⟨(hu.slice_range Z x y).1,(hu.slice_range Z x y).2.trans (min_le_right ..)⟩
  refine ⟨sliceAt d h Z U,hm,⟨D,hD,?_⟩,fun _ he =>
    ht.eventually (hZ.flat_fixed hv hk hu hd hh he)⟩
  filter_upwards [h₀.filter_mono hv] with x hx
  exact le_trans (expect_le_expect fun y _ =>
    pow_le_pow_left₀ (hm x y).1 ((hu.slice_range Z x y).2.trans (min_le_left ..)) 2) hx


end
end Linnik2.Cubes.Full.Half

end

/- KiwiBoth -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

def rim (L₁ : ι → FieldAt) (d h : ℕ) (r : Bool) (i : ι) (q : ℕ) :=
  if r then ceilingFixed d h q - traced L₁ d h i q else traced L₁ d h i q

lemma ModelsPart.both (hp : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (hd : 0 < d) (hh : 0 < h) (r : Bool) :
    Tracks 𝒱 ℱ (rim L₁ d h r) (ceilingAt d h) := by
  have hc := hp.rep.capped (hv d) hk (hp.tends d) ((hz d).forms d hd le_rfl _ hh) hd hh
  cases r
  · exact hc
  exact hc.complement (hv d) hd hh

theorem ModelsPart.two_bounds
    (h₁ : ModelsPart 𝒱 ℱ (k+1) S U L₁) (h₂ : ModelsPart 𝒱 ℱ (k+1) T V L₂)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hF : BooleanField F) (hG : BooleanField G) (α : Origin) (r r' : Bool) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      -ε ≤ overlap (F * rim L₁ d h r i q) (G * rim L₂ b j r' i q) x ∧
      -ε ≤ overlap (F * rim L₁ d h r i q) (opposite α (G * rim L₂ b j r' i q)) x := by
  have hl := (h₁.both hv hz hk hd hh r).restrict hF
  have hr := (h₂.both hv hz hk hb hj r').restrict hG
  filter_upwards [hl.nonnegative hr he,hl.nonnegative (hr.reflect α) he] with i hi hi'
  filter_upwards [hi,hi'] with q hq hq'
  exact hq.and hq'


end
end Linnik2.Cubes.Full.Half

end

/- MangoCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {Pr : ι → Selection → Prop} {u : ℕ → ι}

def loadOn (S : Selection) (x : Sample) := Ink.mass (P x.modulus) (S x)

lemma load_nonneg (S : Selection) (x : Sample) : 0 ≤ loadOn S x := by
  refine expect_nonneg fun y _ => mul_nonneg (P_range _).1 ?_
  unfold Ink.mask
  split <;> simp

lemma load_le (S : Selection) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∀ᶠ x in 𝒱, loadOn S x ≤ 2 := by
  filter_upwards [o.prime_two hv] with x hx
  exact (Ink.mass_le (S x) (fun _ => (P_range _).1)).trans hx

def readings (Pr : ι → Selection → Prop) (𝒱 : Ultrafilter Sample) : Set ℝ :=
  {R | ∃ u : ℕ → ι, ∀ A, (∀ n, Pr (u n) A) → ∀ᶠ x in 𝒱, loadOn A x ≤ R}

lemma readings_ne [Nonempty ι] (Pr : ι → Selection → Prop)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : (readings Pr 𝒱).Nonempty := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨2,fun _ => i,fun A _ => load_le A hv⟩

lemma readings_below (𝒱 : Ultrafilter Sample) (h : ∀ i, Pr i (fun _ => ∅)) :
    BddBelow (readings Pr 𝒱) := by
  refine ⟨0,?_⟩
  rintro R ⟨u,hu⟩
  obtain ⟨x,hx⟩ := (hu (fun _ => ∅) fun _ => h _).exists
  exact (load_nonneg _ x).trans hx

lemma restr_extend (S T : Selection) (x : Sample) {f : x.Func} (hf : f ∈ Cube x.Space D) :
    restrSq (P x.modulus) (S x) f ≤ restrSq (P x.modulus) (T x) f +
      (loadOn (fun x => S x ∪ T x) x - loadOn T x)*D^2 := by
  simp only [restrSq,loadOn,Ink.mass,←expect_sub_distrib,expect_mul,
    ←expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (show f y^2 ≤ D^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cube.mp hf y) 2) (P_range (X:=x.modulus) y).1
  have hn := mul_nonneg (P_range (X:=x.modulus) y).1 (sq_nonneg (f y))
  by_cases h : y ∈ S x <;> by_cases g : y ∈ T x <;>
    simp [Ink.mask,h,g,hh,hn]


end
end Linnik2.Cubes.Full.Half

end
