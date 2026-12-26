import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U28
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger029 for the common LinnikFiveUnconditional environment.

/- OakGap -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma weighted_cs [NeZero X] (hz : ∀ x, 0 ≤ z x)
    (hf : wsize z f ≤ A) (hg : wsize z g ≤ B) :
    |pair (z*f) g| ≤ Real.sqrt (A*B) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (wcs hz _ _).trans (mul_le_mul hf hg (wsize_nn hz _) ((wsize_nn hz _).trans hf))

lemma ahead_gap (S : Selection) (x : Sample) [NeZero (span d x.modulus)] {f v : x.Func}
    (hp : (𝔼 y, rawPrime d h neutral x y ^ 2) ≤ A)
    (hv : wsize (liveWeight x) v ≤ B) (hf : wsize (1+ground d h x) f ≤ δ) :
    |pair (portion S x-liveWeight x*v) (shift (ray x.modulus d h) f)| ≤
      Real.sqrt (A*δ) + Real.sqrt (B*δ) := by
  rw [metric_small] at hf
  have hg := (le_add_of_nonneg_right (wsize_nn (w:=ground d h x) (fun _ => terrain_nn ..) f)).trans hf
  have hj := (le_add_of_nonneg_left (size_nn f)).trans hf
  rw [Model.pair_sub,pair_adj,pair_symm f]
  have hn := pair_abs_bound ((prime_ray_size S x d h).trans hp) hg
  have hv' := weighted_cs (live_nn x) hv ((shift_energy (ray x.modulus d h)
    (live_nn x) f).trans hj)
  exact (abs_sub ..).trans (add_le_add hn hv')


end
end Linnik2.Cubes.Full.Half

end

/- OakResult -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def FadesAt (𝒱 : Ultrafilter Sample) (f : Sample → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝒱, |f x| ≤ ε

lemma Fades.at_filter {f : Sample → ℝ} (hf : Fades o f)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : FadesAt 𝒱 f :=
  fun ε he => (hf ε he).filter_mono hv

/-- Reading a shifted deep test needs only square-integrability of
the raw shifted primes and a fourth moment for the test. -/
theorem Represents.ahead (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hU : DeepShape o b j U) (hU' : HasMoment o U 4) :
    FadesAt 𝒱 (overlap (portion S - liveWeight*V) (forward d h U)) := by
  intro ε he
  obtain ⟨A,_,ha⟩ := o.raw_moment hd hh (by decide : 2 ≤ 8)
  obtain ⟨B,_,hc⟩ := hV.close.energy hv
  obtain ⟨δ,hδ,_,hp⟩ := tiny_continuous
    (f:=fun t => Real.sqrt (A*t)+Real.sqrt (B*t)) (by fun_prop) (by simp) (half_pos he)
  obtain ⟨F,hF,hf⟩ := hU.near_metric hU' hv hb hj hd hh k hδ
  filter_upwards [ha.filter_mono hv,hc,hf,hV.reads _ (hF.step hv hd h) _ (half_pos he),
    (o.span hd).filter_mono hv] with x hx hy hz hh' hn
  let : NeZero (span d x.modulus) := ⟨hn.ne'⟩
  have h₀ := (ahead_gap S x hx hy hz).trans hp
  rw [map_sub,pair_symm,Model.pair_sub,pair_symm,pair_symm (shift _ _)] at h₀
  rw [overlap,Pi.sub_apply,Pi.mul_apply,forward]
  rw [forward] at hh'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₀).1,(abs_le.mp hh').1],
    by linarith only [(abs_le.mp h₀).2,(abs_le.mp hh').2]⟩


end
end Linnik2.Cubes.Full.Half

end

/- AshAbsorb -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma HasMoment.advance (hU : HasMoment o U 4) (hd : 0 < d) (h : ℕ) :
    HasMoment o (forward d h U) 4 := by
  obtain ⟨D,hD,ha⟩ := hU
  refine ⟨D,hD,?_⟩
  filter_upwards [ha,o.span hd] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  exact (fourth_drop _ _).trans hx

lemma FadesAt.cancel (h₁ : FadesAt 𝒱 (overlap U G))
    (h₂ : FadesAt 𝒱 (overlap (U-V) G)) : FadesAt 𝒱 (overlap V G) := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he),h₂ _ (half_pos he)] with x hx hy
  rw [overlap,Pi.sub_apply,Model.pair_sub] at hy
  rw [overlap] at hx ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1,(abs_le.mp hy).2],
    by linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1]⟩

lemma Fades.portion (hf : Fades o (overlap (rawPrime d h neutral) U))
    (hU : ∀ x y, 0 ≤ U x y) (S : Selection) :
    Fades o (overlap (Half.portion S) (forward d h U)) := by
  intro ε he
  filter_upwards [hf ε he] with x hx
  have hu (y : x.Space) : 0 ≤ forward d h U x y := shift_positive _ (hU x) y
  rw [overlap,Model.pair,abs_of_nonneg (expect_nonneg fun y _ =>
    mul_nonneg (portion_range S x y).1 (hu y))]
  refine le_trans (b:=pair (primeField x) (forward d h U x))
    (expect_le_expect fun y _ => mul_le_mul_of_nonneg_right (portion_range S x y).2 (hu y)) ?_
  rw [forward,pair_adj,pair_symm]
  rw [overlap,rawPrime,primeRay,color_trivial,mul_one] at hx
  exact (le_abs_self _).trans hx

theorem Represents.absorb (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hU : DeepShape o b j U) (hU' : HasMoment o U 4) (h₀ : ∀ x y, 0 ≤ U x y)
    (hf : Fades o (overlap (rawPrime d h neutral) U)) :
    FadesAt 𝒱 (overlap (liveWeight*V) (forward d h U)) :=
  ((hf.portion h₀ S).at_filter hv).cancel (hV.ahead hv hd hh hb hj hU hU')


end
end Linnik2.Cubes.Full.Half

end

/- AshTriple -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {o₀ : Run s (t+1) neutral η} {Z : Screen} {u v : ℕ}

lemma Represents.no_triple_of (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hd : 0 < d) (hh : 0 < h) (hj : 0 < j) (hy : Profile o₀ d h U)
    (hf : Profile o₀ d b F) (hm : Fades o₀ (triple d j aim U F)) :
    FadesAt 𝒱 (overlap (liveWeight*V)
      (forward d h (forward d j (opposite aim F)))) := by
  have h₁ := (hf.moment (by decide : 4 ≤ 8)).opposite aim
  have h₂ := forward_shape hd h₁ j
  exact hV.absorb hv hd hh hd hj h₂ (h₁.advance hd j)
    (fun x => shift_positive _ (fun _ => hf.pos x _)) (hy.unshift hd hh hd hj h₂ hm)

theorem Represents.no_triple (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hz : Missing o₀ Z)
    (hd : 0 < d) (hs : d ≤ s) (hu : 0 < u) (v b : ℕ) :
    FadesAt 𝒱 (overlap (liveWeight*V)
      (forward d (2^u) (forward d (2^v) (opposite aim (Z d (2^b)))))) :=
  hV.no_triple_of hv hd (by positivity) (by positivity) (hz.forms d hd hs _ (by positivity))
    (hz.forms d hd hs _ (by positivity)) (hz.triples d hd hs u hu v b)


end
end Linnik2.Cubes.Full.Half

end

/- AshSeparate -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma portion_cost (S : Selection) (x : Sample)
    (hp : (𝔼 y, primeField x y) ≤ 2) {g : x.Func}
    (hg : restrSq (P x.modulus) (S x) g ≤ B) :
    |pair (portion S x) g| ≤ Real.sqrt (2*B) := by
  have hh : wsize (portion S x) 1 ≤ 2 := by
    simp only [wsize,Pi.one_apply,one_pow,mul_one]
    exact (expect_le_expect fun y _ => (portion_range S x y).2).trans hp
  have he : wsize (portion S x) g = restrSq (P x.modulus) (S x) g :=
    expect_congr rfl fun y _ => by rw [portion,primeField,mul_comm (Ink.mask ..)]
  rw [←he] at hg
  simpa only [mul_one] using weighted_cs (fun y => (portion_range S x y).1) hh hg

def Invisible (𝒱 : Ultrafilter Sample) (k : ℕ) (V U : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ G, StableBound 𝒱 k G ∧ WheelClose 𝒱 G U ε ∧
    ∀ᶠ x in 𝒱, |pair (liveWeight x*V x) (G x)| ≤ ε

theorem Represents.invisible (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ G, StableBound 𝒱 k G ∧ WheelClose 𝒱 G U ε)
    (hs : Separates 𝒱 k C S U) : Invisible 𝒱 k V U := by
  intro ε he
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous
    (f:=fun t => t + Real.sqrt (2*(4*C*t+t))) (by fun_prop) (by simp) (half_pos he)
  obtain ⟨G,hG,hg⟩ := hu δ hδ
  refine ⟨G,hG,hg.mono (by linarith only [hc,Real.sqrt_nonneg (2*(4*C*δ+δ)),he]),?_⟩
  filter_upwards [hs hG hg δ hδ,o.prime_two hv,hV.reads _ hG _ (half_pos he)] with x hx hy hz
  have hh := portion_cost S x hy hx
  rw [Model.pair_sub] at hz
  exact abs_le.mpr ⟨by linarith only [hc,hδ,(abs_le.mp hh).1,(abs_le.mp hz).2],
    by linarith only [hc,hδ,(abs_le.mp hh).2,(abs_le.mp hz).1]⟩


end
end Linnik2.Cubes.Full.Half

end

/- AshPair -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {o₀ : Run s (t+1) neutral η} {Z : Screen} {u v : ℕ}

theorem Represents.no_pair (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hz : Missing o₀ Z)
    (hd : 0 < d) (hs : d ≤ s) (hu : 0 < u) (v b : ℕ) :
    FadesAt 𝒱 (overlap (liveWeight*V)
      (forward d (2^u+2^v) (opposite aim (Z d (2^b))))) := by
  have hy := hz.forms d hd hs _ (show 0 < 2^u+2^v by positivity)
  have hw := hz.forms d hd hs _ (show 0 < 2^b by positivity)
  have hh := hw.smooth.opposite_deep hd aim
  have hf := hy.unshift hd (by positivity) hd (by positivity) hh (hz.pairs d hd hs u hu v b)
  exact hV.absorb hv hd (by positivity) hd (by positivity) hh
    ((hw.moment (by decide : 4 ≤ 8)).opposite aim) (fun x y => hw.pos x _) hf

theorem Represents.no_pair_rev (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hz : Missing o₀ Z)
    (hd : 0 < d) (hs : d ≤ s) (hu : 0 < u) (v b : ℕ) :
    FadesAt 𝒱 (overlap (liveWeight*V)
      (forward d (2^b) (opposite aim (Z d (2^u+2^v))))) := by
  have hy := hz.forms d hd hs _ (show 0 < 2^u+2^v by positivity)
  have hw := hz.forms d hd hs _ (show 0 < 2^b by positivity)
  have hh := hy.smooth.opposite_deep hd aim
  have hf := hw.unshift hd (by positivity) hd (by positivity) hh
    ((hz.pairs d hd hs u hu v b).change fun _ => turn_pair ..)
  exact hV.absorb hv hd (by positivity) hd (by positivity) hh
    ((hy.moment (by decide : 4 ≤ 8)).opposite aim) (fun x y => hy.pos x _) hf


end
end Linnik2.Cubes.Full.Half

end

/- AshParts -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {Z : Screen}

lemma Represents.other (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    Represents 𝒱 (k+1) (portion (fun x => (S x)ᶜ)) (totalDensity-V) := by
  have h : primeField-portion S = portion (fun x => (S x)ᶜ) := by
    funext x y
    by_cases hy : y ∈ S x <;> simp [portion,Ink.mask,hy]
  rw [←h]
  exact (o₀.prime_rep hv hk).sub hV

lemma PrimeSplit.single_zero (hp : PrimeSplit 𝒱 (k+1) d Z C S)
    (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hz : Missing o₀ Z)
    (hd : 0 < d) (hs : d ≤ s) (b : ℕ) :
    Invisible 𝒱 (k+1) V (fromSingle Z d b) := by
  have h := hz.forms d hd hs (2^b) (by positivity)
  exact hV.invisible hv (fun _ he => h.near_unturned hd (by positivity) hv he) (hp.single b)

lemma PrimeSplit.double_zero (hp : PrimeSplit 𝒱 (k+1) d Z C S)
    (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hz : Missing o₀ Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hs : d ≤ s) (u v : ℕ) :
    Invisible 𝒱 (k+1) (totalDensity-V) (fromPair Z d u v) := by
  have h := hz.forms d hd hs (2^(u+1)+2^v) (by positivity)
  refine (hV.other hv hk).invisible hv ?_ (hp.double u v)
  intro ε he
  obtain ⟨G,hG,hg⟩ := h.near_turn hd (by positivity) zero_lt_one zero_lt_one aim hv he
  exact ⟨G,hG,hg.plain hv⟩


end
end Linnik2.Cubes.Full.Half

end

/- FirFamily -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def Run.atLevel (o : Run s (t+1) neutral η) (j : ℕ) : Run j (t+1) neutral η :=
  ⟨o.U,o.high,one_dvd _,o.depth,o.slack,o.upper⟩

lemma Run.atLevel_le (o : Run s (t+1) neutral η) (hj : i ≤ j) :
    (o.atLevel j).models ≤ (o.atLevel i).models := by
  rintro E ⟨e,he,h⟩
  refine ⟨e,he,fun B => ?_⟩
  let B' : Resolution i := ⟨B.stage,B.count,B.radius,hj.trans B.high,B.pos⟩
  exact h B'

lemma Run.atLevel_filter (o : Run s (t+1) neutral η) :
    ∃ 𝒱 : Ultrafilter Sample, ∀ j, (𝒱 : Filter Sample) ≤ (o.atLevel j).models := by
  let f (j : ℕ) := (o.atLevel j).models
  have h : Directed (· ≥ ·) f := fun a b =>
    ⟨max a b,o.atLevel_le (le_max_left ..),o.atLevel_le (le_max_right ..)⟩
  have hn : NeBot (⨅ i, f i) := iInf_neBot_of_directed' h fun _ => inferInstance
  obtain ⟨𝒱,h𝒱⟩ := @Ultrafilter.exists_le Sample _ hn
  exact ⟨𝒱,fun i => h𝒱.trans (iInf_le f i)⟩

lemma Fades.raise {g : Sample → ℝ}
    (hf : Fades (o.atLevel i) g) (hj : i ≤ j) : Fades (o.atLevel j) g :=
  fun ε he => (hf ε he).filter_mono (o.atLevel_le hj)

lemma DeepShape.raise (hf : DeepShape (o.atLevel i) d h F) (hj : i ≤ j) :
    DeepShape (o.atLevel j) d h F := by
  refine ⟨fun K ε he => ?_⟩
  obtain ⟨T,h⟩ := hf.close K ε he
  exact ⟨T,h.filter_mono (o.atLevel_le hj)⟩


end
end Linnik2.Cubes.Full.Half

end

/- FirSparse -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma integral_stride (hd : 0 < d) (hs : 0 < span d X) (hf : ∀ x, 0 ≤ f x)
    (h : ℕ) (y : ZMod X) :
    shift (-(ray X d h)) f y ≤ (2*d:ℝ)*shift (-(ray X 1 h)) f y := by
  have hcmp := stride_compare zero_lt_one hd X
  rw [one_mul,mul_comm] at hcmp
  have ha : span 1 X ≤ 2*d*span d X := by
    have hp := Nat.le_mul_of_pos_right d hs
    rw [mul_assoc,two_mul]
    omega
  have hp : 0 < span 1 X := (Nat.mul_pos hd hs).trans_le hcmp.1
  let e (i : Fin (span d X)) : Fin (span 1 X) :=
    ⟨d*i.val,(Nat.mul_lt_mul_of_pos_left i.isLt hd).trans_le hcmp.1⟩
  have hi : Injective e := fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Fin.val h))
  let u (i : Fin (span 1 X)) := f (y+(-(ray X 1 h)) i)
  have ha' : (∑ i, u (e i)) ≤ ∑ i, u i := by
    rw [←sum_image (f:=u) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf _)
  have he (i : Fin (span d X)) : f (y+(-(ray X d h)) i) = u (e i) := by
    simp only [Pi.neg_apply,u,ray,e,one_mul]
  simp only [shift_at,he,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)).trans ?_
  have hb : (span 1 X:ℝ) ≤ 2*d*(span d X:ℝ) := by exact_mod_cast ha
  exact (mul_le_mul_of_nonneg_left hb (sum_nonneg fun i _ => hf (y+(-(ray X 1 h)) i))).trans_eq
    (by ring)

lemma Fades.sparse (hf : Fades o (overlap (rawPrime 1 h neutral) U)) (hd : 0 < d)
    (hu : ∀ x y, 0 ≤ U x y) : Fades o (overlap (rawPrime d h neutral) U) := by
  refine hf.bound (R:=(2*d:ℝ)) ?_
  filter_upwards [o.span hd] with x hx
  refine ⟨expect_nonneg fun y _ => mul_nonneg (primeRay_pos ..) (hu x y),?_⟩
  simp only [overlap,Model.pair,rawPrime,primeRay,color_trivial,mul_one,mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (integral_stride hd hx (prime_nn x) h y) (hu x y)


end
end Linnik2.Cubes.Full.Half

end

/- FirRaise -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma HasMoment.raise (hf : HasMoment (o.atLevel i) F r) (hj : i ≤ j) :
    HasMoment (o.atLevel j) F r := by
  obtain ⟨D,hD,h⟩ := hf
  exact ⟨D,hD,h.filter_mono (o.atLevel_le hj)⟩

lemma RaySmooth.raise (hf : RaySmooth (o.atLevel i) d h F) (hj : i ≤ j) :
    RaySmooth (o.atLevel j) d h F := by
  intro ε he
  obtain ⟨T,h⟩ := hf ε he
  exact ⟨T,h.filter_mono (o.atLevel_le hj)⟩

lemma Profile.raise (hf : Profile (o.atLevel i) d h F) (hj : i ≤ j) :
    Profile (o.atLevel j) d h F :=
  ⟨hf.pos,hf.eighth.raise hj,hf.smooth.raise hj,
    fun ε he => (hf.error ε he).filter_mono (o.atLevel_le hj),
    fun θ h₁ h₂ ε he => (hf.gate θ h₁ h₂ ε he).filter_mono (o.atLevel_le hj)⟩

lemma Missing.raise_forms {Z : Screen} (hz : Missing (o.atLevel i) Z)
    (hi : 0 < i) (hj : i ≤ j) (hh : 0 < h) : Profile (o.atLevel j) i h (Z i h) :=
  (hz.forms i hi le_rfl h hh).raise hj


end
end Linnik2.Cubes.Full.Half

end

/- FirCross -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {a c : ℕ} {θ : Origin}

lemma Fades.refine_left (hf : Fades o (overlap U (opposite θ F)))
    (hu : Profile o 1 h U) (hv : Profile o d h V) (hh : 0 < h) (hd : 0 < d)
    (hz : Profile o a c F) (ha : 0 < a) (hc : 0 < c) :
    Fades o (overlap V (opposite θ F)) := by
  have hh' := hz.smooth.opposite_deep ha θ
  have hx := hu.unshift zero_lt_one hh ha hc hh' hf
  exact hv.replace hd hh ha hc hh' (hx.sparse hd fun x _ => hz.pos x _)

lemma Fades.mirror (hf : Fades o (overlap U (opposite θ F))) :
    Fades o (overlap F (opposite θ U)) :=
  hf.change fun _ => turn_pair ..

lemma Fades.refine_both (hf : Fades o (overlap U (opposite θ F)))
    (hu : Profile o 1 h U) (hv : Profile o d h V) (hh : 0 < h) (hd : 0 < d)
    (hf' : Profile o 1 c F) (hg : Profile o a c G) (ha : 0 < a) (hc : 0 < c) :
    Fades o (overlap V (opposite θ G)) := by
  have hx := hf.refine_left hu hv hh hd hf' zero_lt_one hc
  exact (hx.mirror.refine_left hf' hg hc ha hv hd hh).mirror


end
end Linnik2.Cubes.Full.Half

end

/- FirAll -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {a : ℕ} {Z : ℕ → Screen}

def ManyMisses (o : Run s (t+1) neutral η) (Z : ℕ → Screen) :=
  ∀ i, Missing (o.atLevel i) (Z i)

def RefinesAll (o : Run s (t+1) neutral η) (𝒱 : Ultrafilter Sample) :=
  ∀ i, (𝒱 : Filter Sample) ≤ (o.atLevel i).models

lemma ManyMisses.cross (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (t+1) C)
    (hd : 0 < d) (ha : 0 < a) (b u v : ℕ) :
    Mutual 𝒱 (t+1) (fromSingle (Z d) d b) (fromPair (Z a) a u v) := by
  let j := max d a
  have hj : 1 ≤ j := hd.trans_le (le_max_left ..)
  have h₁ := Missing.raise_forms (hz d) hd (le_max_left d a) (show 0 < 2^b by positivity)
  have h₂ := Missing.raise_forms (hz a) ha (le_max_right d a)
    (show 0 < 2^(u+1)+2^v by positivity)
  apply h₁.mutual_prime h₂ hd (by positivity) ha (by positivity) (hv j) _ hC hp
  have hf := ((hz 1).pairs 1 one_pos le_rfl (u+1) (Nat.succ_pos _) v b).raise hj
  exact hf.mirror.refine_both (Missing.raise_forms (hz 1) one_pos hj (by positivity))
    h₁ (by positivity) hd (Missing.raise_forms (hz 1) one_pos hj (by positivity)) h₂ ha
    (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- FirPartition -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {Z : ℕ → Screen}

theorem ManyMisses.partition (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hk' : 2*exponent (Vertex (Bool × (Bool × Unit))) < t+1) :
    ∃ C S, ∀ d, 0 < d → PrimeSplit 𝒱 (t+1) d (Z d) C S := by
  obtain ⟨C,hC,hp⟩ := prime_control_exists (hv 1) hk hk'
  obtain ⟨S,hS⟩ := universal_partition
    (𝒰 := fun i : ℕ × ℕ × ℕ => fromSingle (Z (i.1+1)) (i.1+1) i.2.1)
    (𝒲 := fun i : ℕ × ℕ × ℕ => fromPair (Z (i.1+1)) (i.1+1) i.2.1 i.2.2)
    (fun i j => hz.cross hv hC hp (Nat.succ_pos i.1) (Nat.succ_pos j.1) i.2.1 j.2.1 j.2.2)
    hp hC (hv 1)
  refine ⟨C,S,?_⟩
  rintro (_|d) hd
  · exact (lt_irrefl _ hd).elim
  exact ⟨hC,hp,fun b => (hS (d,b,0)).1,fun u v => (hS (d,u,v)).2⟩


end
end Linnik2.Cubes.Full.Half

end

/- ElkMirror -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {Z : ℕ → Screen} {a : ℕ}

abbrev directPair (Z : Screen) (d u v : ℕ) :=
  leveled d (2^(u+1)+2^v) (Z d (2^(u+1)+2^v))

lemma ManyMisses.reverse_cross (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (t+1) C)
    (hd : 0 < d) (ha : 0 < a) (b u v : ℕ) :
    Mutual 𝒱 (t+1) (directPair (Z a) a u v) (opposite aim (fromSingle (Z d) d b)) := by
  let j := max d a
  have hj : 1 ≤ j := hd.trans_le (le_max_left ..)
  have h₁ := Missing.raise_forms (hz d) hd (le_max_left d a) (show 0 < 2^b by positivity)
  have h₂ := Missing.raise_forms (hz a) ha (le_max_right d a)
    (show 0 < 2^(u+1)+2^v by positivity)
  apply h₂.mutual_prime h₁ ha (by positivity) hd (by positivity) (hv j) _ hC hp
  have hf := ((hz 1).pairs 1 one_pos le_rfl (u+1) (Nat.succ_pos _) v b).raise hj
  exact hf.refine_both (Missing.raise_forms (hz 1) one_pos hj (by positivity))
    h₂ (by positivity) ha (Missing.raise_forms (hz 1) one_pos hj (by positivity)) h₁ hd
    (by positivity)

lemma Separates.restrict {T : Selection} (hs : Separates 𝒱 k C S U)
    (h : ∀ x, T x ⊆ S x) : Separates 𝒱 k C T U := by
  intro F B hF hg ε he
  filter_upwards [hs hF hg ε he] with x hx
  refine le_trans ?_ hx
  refine expect_le_expect fun y _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (P_range _).1) (sq_nonneg _)
  by_cases ht : y ∈ T x
  · simp [Ink.mask,ht,h x ht]
  simp only [Ink.mask,ht,ite_false]
  split <;> norm_num


end
end Linnik2.Cubes.Full.Half

end

/- ElkTri -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {Z : ℕ → Screen} {T : Selection}

lemma Separates.union (hs : Separates 𝒱 k C S U) (ht : Separates 𝒱 k C T U) :
    Separates 𝒱 k (2*C) (fun x => S x ∪ T x) U := by
  intro F B hF hg ε he
  filter_upwards [hs hF hg _ (half_pos he),ht hF hg _ (half_pos he)] with x hx hy
  refine le_trans ?_ ((add_le_add hx hy).trans_eq (by ring))
  rw [restrSq,restrSq,restrSq,←expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  rw [←add_mul,←mul_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (P_range _).1) (sq_nonneg _)
  by_cases ha : y ∈ S x <;> by_cases hb : y ∈ T x <;> norm_num [Ink.mask,ha,hb]

abbrev outside (S : Selection) : Selection := fun x => (S x)ᶜ

def Apart (S T : Selection) := ∀ x, Disjoint (S x) (T x)

structure ThreeParts (𝒱 : Ultrafilter Sample) (k : ℕ) (Z : ℕ → Screen)
    (C : ℝ) (S T : Selection) : Prop where
  apart : Apart S T
  cost : 0 < C
  front : ∀ d, 0 < d → ∀ u v, Separates 𝒱 k C S (directPair (Z d) d u v)
  back : ∀ d, 0 < d → ∀ u v, Separates 𝒱 k C T (fromPair (Z d) d u v)
  front_one : ∀ d, 0 < d → ∀ b, Separates 𝒱 k C (outside T) (fromSingle (Z d) d b)
  back_one : ∀ d, 0 < d → ∀ b,
    Separates 𝒱 k (2*C) (outside S) (opposite aim (fromSingle (Z d) d (b+2)))


end
end Linnik2.Cubes.Full.Half

end

/- ElkParts -/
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
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {Z : ℕ → Screen}

theorem ManyMisses.three_parts (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hk' : 2*exponent (Vertex (Bool × (Bool × Unit))) < t+1) :
    ∃ C S T, ThreeParts 𝒱 (t+1) Z C S T := by
  obtain ⟨C,M,hm⟩ := hz.partition hv hk hk'
  have hC := (hm 1 one_pos).positive
  have hp := (hm 1 one_pos).control
  obtain ⟨R,hR⟩ := universal_partition
    (𝒰 := fun i : ℕ × ℕ × ℕ => directPair (Z (i.1+1)) (i.1+1) i.2.1 i.2.2)
    (𝒲 := fun i : ℕ × ℕ × ℕ => opposite aim (fromSingle (Z (i.1+1)) (i.1+1) i.2.1))
    (fun i j => hz.reverse_cross hv hC hp (Nat.succ_pos j.1) (Nat.succ_pos i.1) j.2.1 i.2.1 i.2.2)
    hp hC (hv 1)
  refine ⟨C,fun x => M x ∩ R x,outside M,?_,hC,?_,fun d hd => (hm d hd).double,?_,?_⟩
  · exact fun x => Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ h₁.1
  · rintro (_|d) hd u v
    · exact (lt_irrefl _ hd).elim
    exact Separates.restrict (hR (d,u,v)).1 fun _ => Set.inter_subset_right
  · intro d hd b
    exact Separates.restrict ((hm d hd).single b) fun x => by simp [outside]
  rintro (_|d) hd b
  · exact (lt_irrefl _ hd).elim
  exact Separates.restrict (Separates.union ((hm _ hd).reflected b) (hR (d,b+2,0)).2) fun x =>
    by simp [outside]


end
end Linnik2.Cubes.Full.Half

end

/- DewRisk -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

structure BalancedAt [NeZero X] (l : (ZMod w)ˣ) (z : ZMod X → ℝ) (σ : ℝ) : Prop where
  pos : 0 ≤ σ
  zero : (𝔼 x : ZMod X, color l x * P X x * z x) = 0
  second : (𝔼 x : ZMod X, color l x * P X x * (z x)^2) =
    (𝔼 x : ZMod X, color l x * P X x)*σ

def chargePrice (α σ : ℝ) := 4.181*α^2 + 8.002*σ

def excessWeight [NeZero X] (p v z : ZMod X → ℝ) (α : ℝ) (x : ZMod X) :=
  (α+z x)*p x-α*v x

lemma charge_budget (hL : 0 ≤ R) (hb : 0.12498*R ≤ b)
    (hU : C ≤ 0.52247*R) (hp : D ≤ 1.000001)
    (hs : 0 ≤ σ) (α : ℝ) :
    α^2*C + R*(D*σ) ≤ chargePrice α σ*b := by
  have hc : C ≤ 4.181*b := by linarith only [hU,hL,hb]
  have hd : R*D ≤ 8.002*b := by linarith only [mul_le_mul_of_nonneg_left hp hL,hL,hb]
  unfold chargePrice
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg α),mul_le_mul_of_nonneg_right hd hs]

omit [NeZero w] in
lemma BalancedAt.cap [NeZero X] (hf : BalancedAt l f σ) (H : Large X) (α : ℝ) :
    (𝔼 x, color l x * excessWeight (P X) (V X) f α x ^2) ≤
      α^2 * risk X l + log X*((𝔼 x : ZMod X, color l x * P X x)*σ) := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    risk_point _ _ _ _ α 1 _ (f x) (color_nn l x) (P_square x) (V_on_prime H x))
  simp only [expect_add_distrib,←mul_expect,one_mul,one_pow,mul_one,hf.zero,mul_zero,add_zero,
    hf.second] at h
  exact h


end
end Linnik2.Cubes.Full.Crown

end

/- DewCost -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

theorem balanced_cost (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (z : ZMod X → ℝ) (α σ : ℝ), BalancedAt l z σ →
    (𝔼 x, color l x * excessWeight (P X) (V X) z α x ^2) ≤
      chargePrice α σ * base B X := by
  filter_upwards [large,risk_bound l,base_lower hb,colored_PNT l
    (by norm_num : (0:ℝ) < 0.000001)] with X H hr ht hp
  intro _ z α σ hz
  exact (hz.cap H α).trans (charge_budget (log_natCast_nonneg X) ht hr
    (by linarith only [(abs_le.mp hp).2]) hz.pos α)

lemma excess_identity [NeZero X] (hb : 0 < base B X)
    (z : ZMod X → ℝ) (α : ℝ) (x : ZMod X)
    (hP : L B X x * P X x = base B X * P X x) :
    excessWeight (P X) (charge B X) z α x =
      excessWeight (P X) (V X) z α x * L B X x / base B X := by
  unfold excessWeight charge
  field_simp
  linear_combination -(α + z x)*hP


end
end Linnik2.Cubes.Full.Crown

end

/- DewSquare -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

omit [NeZero w] in
lemma balanced_point [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (z : ZMod X → ℝ) (α : ℝ) (f : ZMod X → ℝ) (x : ZMod X)
    (hP : L B X x * P X x = base B X * P X x) :
    2 * (color l x * excessWeight (P X) (charge B X) z α x * f x) ≤
    color l x * excessWeight (P X) (V X) z α x ^2 / base B X + color l x * rootCost B X x * f x^2 := by
  rw [excess_identity hb z α x hP,rootCost]
  field_simp
  linarith only [mul_nonneg (color_nn l x) (sq_nonneg (excessWeight (P X) (V X) z α x - L B X x * f x))]

theorem balanced_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (z : ZMod X → ℝ) (α σ : ℝ) (f : ZMod X → ℝ), BalancedAt l z σ →
    2 * (𝔼 x, color l x * excessWeight (P X) (charge B X) z α x * f x) ≤
      chargePrice α σ + 𝔼 x, color l x * rootCost B X x * f x ^ 2 := by
  filter_upwards [large,balanced_cost l hb,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _ z α σ f hz
  have hp : 0 < base B X := by linarith [H.log]
  rw [mul_expect]
  refine (expect_le_expect fun x _ => balanced_point hp l z α f x (hP x)).trans ?_
  rw [expect_add_distrib,←expect_div]
  exact add_le_add ((div_le_iff₀ hp).mpr (h z α σ hz)) le_rfl


end
end Linnik2.Cubes.Full.Crown

end

/- DewMove -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

omit [NeZero w] in
lemma balanced_shift [NeZero X] (l : (ZMod w)ˣ) (z : ZMod X → ℝ)
    (f v : ZMod X → ℝ)
    (hc : |𝔼 x, color l x * (charge B X x - v x) * f x| ≤ C)
    (hr : |𝔼 x, (color l x * rootCost B X x - color l x * v x) * f x^2| ≤ D)
    (hj : 2 * (𝔼 x, color l x * excessWeight (P X) (charge B X) z α x * f x) ≤
      chargePrice α σ + 𝔼 x, color l x * rootCost B X x * f x ^ 2) :
    2 * (𝔼 x, color l x * excessWeight (P X) v z α x * f x) ≤
      chargePrice α σ + (𝔼 x, color l x * v x * f x ^ 2) + (2 * |α| * C+D) := by
  have hh : (𝔼 x, color l x * excessWeight (P X) v z α x * f x) =
      (𝔼 x, color l x * excessWeight (P X) (charge B X) z α x * f x) +
        α * 𝔼 x, color l x * (charge B X x - v x) * f x := by
    rw [mul_expect,←expect_add_distrib]
    exact expect_congr rfl fun x _ => by rw [excessWeight,excessWeight];ring
  have ht := mul_le_mul_of_nonneg_left hc (abs_nonneg α)
  rw [←abs_mul] at ht
  simp only [sub_mul,expect_sub_distrib] at hr
  rw [hh]
  linarith only [hj,(abs_le.mp ht).2,(abs_le.mp hr).2]


end
end Linnik2.Cubes.Full.Crown

end

/- DewTrain -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (stampList_bound dye_power dye_push)

theorem balanced_train (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), BalancedAt l z σ →
    2 * (𝔼 x, color l x * excessWeight (P (wheel n.factorial*N)) (omegaW n.factorial) z α x * rowSum d a u x) ≤
      chargePrice α σ + (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(2 * |α| * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [charge_test hd (by omega) ha hδ,Half.multi_square hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (balanced_projected l hb)] with N h₁ h₂ hj
  intro _ ht u hu z σ hz
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hq := dye_power (a:=a) (u:=u) l hw hx (Half.rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) (h₂ _ hv)
  refine (balanced_shift (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ)) (α:=α) (σ:=σ) l z (rowSum d a u) (omegaW n.factorial) hlin hq (hj z α σ _ hz)).trans ?_
  refine add_le_add le_rfl ?_
  change 2 * |α| * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (2 * |α| * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]


end
end Linnik2.Cubes.Full.Crown

end

/- DewWide -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (dilute dilute_list)

theorem balanced_wide (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), BalancedAt l z σ →
    2 * (𝔼 x, color l x * excessWeight (P (wheel n.factorial*N)) (omegaW n.factorial) z α x *
      rowSum d a u x) ≤ chargePrice α σ +
      (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [balanced_train (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) α he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu z σ hz
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv z σ hz
  rw [dilute_list] at h
  exact h


end
end Linnik2.Cubes.Full.Crown

end

/- DewWeight -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

omit [NeZero w] in
theorem balanced_error (l : (ZMod w)ˣ) (α : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (f u : ZMod X → ℝ), (∀ x, |f x| ≤ R) →
      ∀ z : ZMod X → ℝ, (∀ x, |z x| ≤ D) →
      (𝔼 x, color l x * excessWeight (Half.P X) u z α x * f x) ≤
        (𝔼 x, color l x * excessWeight (P X) u z α x * f x) + ε := by
  filter_upwards [prime_error (w.totient * (|α| + D) * R) (by positivity) he] with X h
  intro _ f u hf z hz
  let g (x : ZMod X) := color l x * (α+z x) * f x
  have hg (x) : |g x| ≤ w.totient * (|α| + D) * R := by
    unfold g
    rw [abs_mul,abs_mul,abs_of_nonneg (color_nn l x)]
    exact mul_le_mul (mul_le_mul (color_le l x) ((abs_add_le _ _).trans (add_le_add le_rfl (hz x)))
      (abs_nonneg _) (by positivity)) (hf x) (abs_nonneg _) (by positivity)
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun x _ => by unfold excessWeight g;ring


end
end Linnik2.Cubes.Full.Crown

end

/- DewResult -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

theorem balanced_primes (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ (z : Dom n N → ℝ) (σ : ℝ), BalancedAt l z σ → (∀ x, |z x| ≤ D) →
    2 * (𝔼 x, color l x * excessWeight (Half.P (wheel n.factorial*N)) (omegaW n.factorial) z α x *
      rowSum d a u x) ≤ chargePrice α σ +
      (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  have h : 0 < ε/3 := by positivity
  filter_upwards [balanced_wide l hd hw hk ha α R h] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (balanced_error (R:=Fintype.card J * R) l α hD (by positivity) h),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu z σ hz hd'
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp _ (omegaW n.factorial) (row_bound (d:=d) a hu) z hd'
  linarith only [hw',hN ht u hu z σ hz]


end
end Linnik2.Cubes.Full.Crown

end

/- PineNorm -/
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

def gainLoad (l : (ZMod w)ˣ) (G : FieldAt) (α : ℝ) : FieldAt :=
  fun x => color l * Crown.excessWeight (P x.modulus) (liveWeight x) (G x) α

lemma excess_abs {p b m : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : |m| ≤ R)
    (α : ℝ) : |(α + m)*p - α*b| ≤ (|α| + |R|)*(p+b) := by
  have he := (abs_add_le α m).trans (add_le_add (le_refl _) (ht.trans (le_abs_self _)))
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul α,abs_of_nonneg hp,abs_of_nonneg hb,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he hp)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hb)

lemma gain_abs (l : (ZMod w)ˣ) (G : FieldAt) (α : ℝ)
    (hg : ∀ y, |G x y| ≤ R) (y : x.Space) :
    |gainLoad l G α x y| ≤ (w.totient:ℝ)*(|α| + |R|)*combinedWeight x y := by
  rw [gainLoad,Pi.mul_apply,abs_mul,abs_of_nonneg (color_nn l y),mul_assoc]
  exact mul_le_mul (color_le l y)
    (excess_abs (P_range y).1 (raw_nn _ _ y) (hg y) α) (abs_nonneg _) (Nat.cast_nonneg _)

lemma gain_diff {f : x.Func} (l : (ZMod w)ˣ) (G : FieldAt) (α : ℝ) (hg : ∀ y, |G x y| ≤ R)
    (hf : f ∈ Cube x.Space D) (y : x.Space) :
    |gainLoad l G α x y - painted l x y * f y| ≤ costNorm w α R D * combinedWeight x y := by
  have he := cube.mp hf y
  obtain ⟨hh,h⟩ := paint_le l x y
  have hu : |painted l x y * f y| ≤ (w.totient:ℝ)*D*combinedWeight x y := by
    rw [abs_mul,abs_of_nonneg hh,mul_right_comm]
    exact mul_le_mul h he (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (combined_nn x y))
  refine (abs_sub ..).trans ((add_le_add (gain_abs l G α hg y) hu).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (Nat.cast_nonneg w.totient)).trans (le_add_of_nonneg_right zero_le_one))
    (combined_nn x y)


end
end Linnik2.Cubes.Full.Half

end

/- PinePanel -/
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

lemma Run.panel_gain [NeZero w] (o : Run s (t+1) neutral η)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hd : 0 < d) (α : ℝ) (hR : 0 ≤ R)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a D g → ∀ (G : FieldAt) (σ : ℝ), Crown.BalancedAt l (G x) σ → (∀ y, |G x y| ≤ R) →
      profit (gainLoad l G α x) (painted l x) g ≤
        Crown.chargePrice α σ + ε := by
  have hp := Crown.balanced_primes l hd hw hk ha α hR hD.le he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ D) →
      ∀ (v : z.Space → ℝ) (σ : ℝ), Crown.BalancedAt l v σ → (∀ y, |v y| ≤ R) → 2 * (𝔼 y : z.Space, Crown.color l y * Crown.excessWeight
        (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) v α y *
        rowSum d a u y) ≤ Crown.chargePrice α σ +
        (𝔼 y : z.Space, Crown.color l y * omegaW z.n.factorial (N:=z.N) y * rowSum d a u y ^ 2) + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg G σ hv hu'
  obtain ⟨u,hu,rfl⟩ := hg
  rw [profit,sub_le_iff_le_add,add_right_comm]
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  unfold gainLoad painted
  rw [hh]
  exact hx u hu (G x) σ hv hu'


end
end Linnik2.Cubes.Full.Half

end

/- PineGain -/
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

theorem StableBound.gain [NeZero w] (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hk' : 16384 < k+1) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ (G : FieldAt) (σ : ℝ), Crown.BalancedAt l (G x) σ → (∀ y, |G x y| ≤ R) → profit (gainLoad l G α x) (painted l x) (F x) ≤
      Crown.chargePrice α σ + ε := by
  obtain ⟨D,hD,hf'⟩ := hf.bounded hv
  have ht := cost_high w α R hD.le
  have hC := (Nat.cast_nonneg _).trans_lt ht
  obtain ⟨δ,η,hδ,hη,h⟩ := profit_tolerance hC (half_pos he)
  obtain ⟨m,⟨J,hJ,a,V,hV,ha,hm⟩,hq⟩ :=
    ((hf.panels hv hk hη).and (eventually_ge_atTop q)).exists
  have hp := o.panel_gain l (hw.trans (wheel_chain hq)) (Nat.factorial_pos m) α hR
    hk' ha hV (half_pos he)
  unfold BoundedAt at hf'
  filter_upwards [hf',hm,hp.filter_mono hv,o.combined_mass.filter_mono hv] with x hu hv' hp' hx G σ hvG hgG
  obtain ⟨g,hg,hn⟩ := hv'
  have hb (y : x.Space) := (paint_le l x y).2.trans
    (mul_le_mul_of_nonneg_right ht.le (combined_nn x y))
  have h₁ := profit_close (gain_diff l G α hgG hu) hb (combined_nn x) hδ hC.le g
  have h₂ := mul_le_mul_of_nonneg_left hx (mul_pos hC hδ).le
  have h₃ := mul_le_mul_of_nonneg_left hn
    (add_nonneg (div_nonneg hC.le hδ.le) hC.le)
  linarith only [h₁,h₂,h₃,h,hp' g hg G σ hvG hgG]


end
end Linnik2.Cubes.Full.Half

end

/- DewSplit -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def splitVar (β γ s t : ℝ) := β^2*s + γ^2*t - (β*s+γ*t)^2

def splitTag {Ω : Type} (A B : Set Ω) (β γ s t : ℝ) (x : Ω) :=
  β*(Ink.mask A x-s) + γ*(Ink.mask B x-t)

lemma split_poly {Ω : Type} {A B : Set Ω} (hab : Disjoint A B) (x : Ω) (β γ s t p : ℝ) :
    p*splitTag A B β γ s t x ^ 2 =
      (β^2-2*β*(β*s+γ*t))*(p*(Ink.mask A x-s)) +
      (γ^2-2*γ*(β*s+γ*t))*(p*(Ink.mask B x-t)) + p*splitVar β γ s t := by
  by_cases hx : x ∈ A
  · have h : x ∉ B := Set.disjoint_left.mp hab hx
    simp only [splitTag,splitVar,Ink.mask,hx,h,ite_true,ite_false]
    ring
  by_cases hy : x ∈ B <;> simp only [splitTag,splitVar,Ink.mask,hx,hy,ite_true,ite_false] <;> ring

lemma split_cap {Ω : Type} (A B : Set Ω) (x : Ω) (β γ : ℝ) {s t : ℝ}
    (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    |splitTag A B β γ s t x| ≤ |β|+|γ| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    unfold Ink.mask
    split <;> rw [abs_le] <;> constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]


end
end Linnik2.Cubes.Full.Crown

end

/- DewApart -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D σ τ γ ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

omit [NeZero w] in
lemma balanced_split [NeZero X] {A B : Set (ZMod X)} (l : (ZMod w)ˣ)
    (hp : 0 < 𝔼 x : ZMod X, color l x * P X x) (hab : Disjoint A B) (β γ : ℝ) :
    BalancedAt l (splitTag A B β γ (share l A) (share l B))
      (splitVar β γ (share l A) (share l B)) := by
  have h₁ := share_center l A hp
  have h₂ := share_center l B hp
  have hh : (𝔼 x : ZMod X, color l x * P X x * splitTag A B β γ (share l A) (share l B) x ^ 2) =
      (𝔼 x : ZMod X, color l x * P X x)*splitVar β γ (share l A) (share l B) := by
    simp only [split_poly hab,expect_add_distrib,←mul_expect,←expect_mul,h₁,h₂,mul_zero,zero_add]
  refine ⟨?_,?_,hh⟩
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [←hh]
    exact expect_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (color_nn l x) (P_range x).1) (sq_nonneg _)
  simp only [splitTag,mul_add,mul_left_comm _ β,mul_left_comm _ γ,expect_add_distrib,←mul_expect,
    h₁,h₂,mul_zero,zero_add]


end
end Linnik2.Cubes.Full.Crown

end

/- PineSplit -/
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

def primeTag (l : (ZMod w)ˣ) (S T : Selection) (β γ : ℝ) : FieldAt :=
  fun x => Crown.splitTag (S x) (T x) β γ (localShare l S x) (localShare l T x)

def tagVar (l : (ZMod w)ˣ) (S T : Selection) (β γ : ℝ) (x : Sample) :=
  Crown.splitVar β γ (localShare l S x) (localShare l T x)

lemma Apart.tags [NeZero w] (ht : Apart S T) (o : Run s (t+1) neutral η)
    (l : (ZMod w)ˣ) (β γ : ℝ) :
    ∀ᶠ x in o.models, Crown.BalancedAt l (primeTag l S T β γ x) (tagVar l S T β γ x) ∧
      ∀ y, |primeTag l S T β γ x y| ≤ |β|+|γ| := by
  filter_upwards [o.space_tends.eventually (Crown.colored_PNT l
    (by norm_num : (0:ℝ) < 1/2))] with x hx
  have hp : 0 < 𝔼 y : x.Space, Crown.color l y * Crown.P x.modulus y := by
    linarith only [(abs_le.mp hx).1]
  exact ⟨Crown.balanced_split l hp (ht x) β γ,fun y =>
    Crown.split_cap _ _ _ _ _ (share01 l S x) (share01 l T x)⟩


end
end Linnik2.Cubes.Full.Half

end

/- PineBound -/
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

def triField (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ) (V U : FieldAt) :=
  mixAt l S α β V + mixAt l T 0 γ U

def triLoad (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ) :=
  mixLoad l S α β + mixLoad l T 0 γ

lemma tri_load_eq (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ) (x : Sample) :
    color l * triLoad l S T α β γ x = gainLoad l (primeTag l S T β γ) α x := by
  unfold gainLoad
  congr 1
  funext y
  simp only [triLoad,mixLoad,primeField,portion,multAt,primeTag,Crown.splitTag,Crown.excessWeight,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {o₀ : Run s (k+1) neutral η}

theorem Apart.covariance [NeZero w] (hST : Apart S T)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hU : Represents 𝒱 (k+1) (portion T) U)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β γ : ℝ) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (painted l x) (triField l S T α β γ V U x) ≤
      Crown.chargePrice α (tagVar l S T β γ x) + ε := by
  have h : Represents 𝒱 (k+1) (triLoad l S T α β γ) (triField l S T α β γ V U) :=
    (hV.mix hv hk l α β).add (hU.mix hv hk l 0 γ)
  have h₄ : 0 < ε/4 := by positivity
  have ht : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  obtain ⟨F,hF,hf⟩ := h.close _ (div_pos h₄ ht)
  have hR : 0 ≤ |β|+|γ| := by positivity
  filter_upwards [hf,h.reads _ (hF.dye_mul hv l hw) _ h₄,hF.gain hv hk o₀.depth l hw α hR h₄,
    (hST.tags o₀ l β γ).filter_mono hv] with x hx hh hp hg
  rw [local_gain x l (triLoad l S T α β γ x) _ (F x),tri_load_eq]
  have he' := (painted_size x l _).trans (mul_le_mul_of_nonneg_left hx ht.le)
  rw [mul_div_cancel₀ _ ht.ne'] at he'
  rw [Pi.mul_apply,dye] at hh
  have h' := hp _ _ hg.1 hg.2
  linarith only [h',(abs_le.mp hh).1,he']


end
end Linnik2.Cubes.Full.Half

end

/- PineMean -/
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

lemma Run.portion_mean [NeZero w] (o : Run s (t+1) neutral η)
    (l : (ZMod w)ˣ) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ S, |pair (portion S x) (color l) - localShare l S x| ≤ ε := by
  have he' := half_pos he
  have ht := lt_min he' (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [o.space_tends.eventually (Crown.colored_PNT l ht),
    o.space_tends.eventually (Crown.prime_error w.totient (by positivity) he')] with x hx hy S
  let M := 𝔼 y : x.Space, Crown.color l y * Crown.P x.modulus y
  have h : |M-1| ≤ min (ε/2) (1/2) := hx
  have hp : 0 < M := by linarith only [(abs_le.mp (le_min_iff.mp h).2).1]
  have hs := share01 l S x
  have hs' : |(M-1)*localShare l S x| ≤ ε/2 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (le_min_iff.mp h).1
  let f (y : x.Space) := color l y * Ink.mask (S x) y
  have hb (y : x.Space) : |f y| ≤ w.totient := by
    unfold f Ink.mask
    split
    · rw [mul_one,abs_of_nonneg (color_nn l y)]
      exact color_le ..
    simp
  have heq : pair (portion S x) (color l) - M*localShare l S x =
      𝔼 y : x.Space, (P x.modulus y - Crown.P x.modulus y)*f y := by
    unfold localShare Crown.share
    rw [mul_div_cancel₀ _ hp.ne',Model.pair,←expect_sub_distrib]
    exact expect_congr rfl fun y _ => by unfold portion primeField f;rw [show Crown.color l y = color l y from rfl];ring
  rw [show pair (portion S x) (color l) - localShare l S x =
    pair (portion S x) (color l) - M*localShare l S x + (M-1)*localShare l S x by ring,heq]
  exact (abs_add_le ..).trans ((add_le_add (hy f hb) hs').trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- PineValues -/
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

lemma Represents.paint_mean [NeZero w] (h : Represents 𝒱 k U V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) :
    FadesAt 𝒱 fun x => pair (U x) (color l) - pair (painted l x) (V x) := by
  intro ε he
  have hh : StableBound 𝒱 k (dye l) := by
    simpa only [mul_one] using (stable_one (k:=k) hv).dye_mul hv l hw
  filter_upwards [h.reads _ hh _ he] with x hx
  refine le_trans (le_of_eq (congrArg abs ?_)) hx
  rw [Model.pair,Model.pair,Model.pair,←expect_sub_distrib]
  exact expect_congr rfl fun y _ => by simp only [painted,dye,Pi.mul_apply,Pi.sub_apply];ring

theorem Represents.local_mean [NeZero w] (h : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) :
    FadesAt 𝒱 fun x => pair (painted l x) (V x) - localShare l S x := by
  intro ε he
  filter_upwards [h.paint_mean hv l hw _ (half_pos he),
    (o.portion_mean l (half_pos he)).filter_mono hv] with x hx hy
  exact abs_sub_le_iff.mpr ⟨by linarith only [(abs_le.mp hx).1,(abs_le.mp (hy S)).2],
    by linarith only [(abs_le.mp hx).2,(abs_le.mp (hy S)).1]⟩


end
end Linnik2.Cubes.Full.Half

end

/- ElmShort -/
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

lemma full_single (d : ℕ) (a : Fin 1 → ℕ) (f : ZMod X → ℝ) :
    fullTest X d a f = shift (ray X d (a 0)) f := by
  rw [full_head]
  have h₁ : fullTest X d (fun i : Fin 0 => a i.succ) f = f := by
    funext x
    simp only [fullTest,probeList,Finset.sum_of_isEmpty,Nat.cast_zero,add_zero,
      expect_const univ_nonempty]
  rw [h₁]

variable [NeZero (span d X)]

lemma SignedTerm.shallow (hf : SignedTerm I d (k+1) n D f) :
    SignedTerm I d 1 n D f := by
  obtain ⟨e,a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  let v (i : I) := fullTest X d (fun j : Fin k => a i j.succ) (u i)
  refine ⟨e,(fun i _ => a i 0),fun _ _ => ha _ _,fun _ _ => ha' _ _,v,?_,χ,hχ,hχ',?_⟩
  · exact fun i y => fullTest_bound (fun j : Fin k => a i j.succ) (hu i) y
  congr 1
  funext x
  refine prod_congr rfl fun i _ => ?_
  rw [full_single,full_head]

lemma SignedSum.shallow (hf : SignedSum I d (k+1) n f D) : SignedSum I d 1 n f D := by
  induction hf with
  | mono h => exact .mono h.shallow
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂
  | scale s _ h => exact .scale s h


end
end Linnik2.Cubes.Full.Half

end

/- ElmShapes -/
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

lemma Run.all_shapes (o : Run s (t+1) neutral η) (hd : 0 < d) (hh : 0 < h) (T : Envelope) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.models,
    ∀ g : x.Func, ProbeShape x.modulus d h k T g →
    ∃ f : x.Func, signedBound Unit r.factorial k m D f ∧ g-f ∈ Cube x.Space ε := by
  filter_upwards [eventually_ge_atTop d] with r hr
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd hr
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  let a : Unit → Fin k → ℕ := fun _ _ => h
  let J := Unit × WordSpace b k
  let c := h*2^(d*b)
  have ha (i : J) (j : Fin k) : 0 < refineTag d b a i j ∧ refineTag d b a i j ≤ c :=
    tags_ok hd hh i.2 j
  have hR := T.pos
  refine ⟨Fintype.card J*T.radius,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop T.index,eventually_ge_atTop 1]
    with m hm hi hm'
  intro ε he
  filter_upwards [o.space_tends.eventually (split_close a hd hb' hR he)]
    with x hX g hx
  obtain ⟨u,hu,z,hz,hi',he'⟩ := hx
  let u' : Unit → x.Func := fun _ => u
  have hu' (i : Unit) (y : x.Space) : |u' i y| ≤ T.radius := cube.mp hu y
  let v := rowSum (d*b) (refineTag d b a) (share b k u')
  have hh' : signedBound Unit (d*b) k m (Fintype.card J*T.radius) v :=
    signed_row hm' (fun i j => (ha i j).1) (fun i j => (ha i j).2.trans hm)
      hR (share_bound hu')
  have h₁ := hh'.cover zero_lt_one hz (inv_widen (wheel_chain hi) hi')
  rw [one_mul] at h₁
  rw [hb]
  refine ⟨_,h₁,?_⟩
  have heq : strideTest x.modulus d k h u = rowSum d a u' := by
    funext y
    simp only [rowSum,Fintype.sum_unique]
    rfl
  rw [he',heq,←mul_sub]
  simpa only [one_mul] using cube_mult hz (cube.mpr (hX u' hu') :
    rowSum d a u'-v ∈ Cube x.Space ε)


end
end Linnik2.Cubes.Full.Half

end

/- ElmLevel -/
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

lemma StableBound.shallow (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : StableBound 𝒱 1 F := by
  filter_upwards [hf] with r hr
  obtain ⟨D,hD,h⟩ := hr
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with m hm
  intro ε he
  filter_upwards [hm ε he,(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx hs
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,⟨A,ha,ha'⟩,hu⟩ := hx
  exact ⟨f,⟨A,ha.shallow,ha'⟩,hu⟩

lemma shape_one (d h : ℕ) (hf : f ∈ Cube (ZMod X) D) (hD : 0 < D) :
    ProbeShape X d h 1 ⟨0,D,D,hD,hD⟩ (shift (ray X d h) f) := by
  exact ⟨f,hf,1,cube.mpr (fun _ => by simp),fun _ _ => rfl,by simp [ray_step]⟩

lemma forward_shallow (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hD : 0 < D) (hF : ∀ᶠ x in 𝒱, F x ∈ Cube x.Space D) :
    StableBound 𝒱 1 (forward d h F) :=
  stable_of_shape hv hd hh (hF.mono fun _ hx => shape_one d h hx hD)


end
end Linnik2.Cubes.Full.Half

end

/- ElmPolar -/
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

variable [NeZero X]

lemma size_polar (f g z : ZMod X → ℝ) :
    wsize z (f+g)-wsize z (f-g) = 4*pair (z*f) g := by
  rw [wsize,wsize,Model.pair,mul_expect,←expect_sub_distrib]
  exact expect_congr rfl fun x _ => by simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply];ring

lemma polar_change {u v : ZMod X → ℝ} [NeZero (span d X)] (hw : wheel m.factorial ∣ X)
    (hn : wheel n.factorial ∣ X) (h : Mirrored (Bool × Unit) d k m
      (wheelRaw n X-wheelRaw m X) η)
    (hf : signedBound Unit d k m C f) (hg : signedBound Unit d k m D g)
    (hu : u-f ∈ Cube (ZMod X) (δ/2)) (hv : v-g ∈ Cube (ZMod X) (δ/2))
    (hd : δ ≤ 1) (hη : 0 < η)
    (hδ : 2*(δ*(2*(C+D)+1)) + 1*(2*(δ*(2*(C+D)+1)) + (C+D)*(C+D)*η) ≤ ε) :
    |pair ((wheelRaw n X-wheelRaw m X)*u) v| ≤ ε := by
  have hp : u+v-(f+g) ∈ Cube (ZMod X) δ := by
    simpa only [show u-f+(v-g) = u+v-(f+g) by abel, add_halves] using cube_add hu hv
  have hm : u-v-(f-g) ∈ Cube (ZMod X) δ := by
    have h' : g-v ∈ Cube (ZMod X) (δ/2) := cube.mpr fun y =>
      (abs_sub_comm ..).trans_le (cube.mp hv y)
    simpa only [show u-f+(g-v) = u-v-(f-g) by abel, add_halves] using cube_add hu h'
  have h₁ := abs_le.mp ((mirror_change hw hn (hf.plus hg) hp h hη.le hd).trans hδ)
  have h₂ := abs_le.mp ((mirror_change hw hn (hf.minus hg) hm h hη.le hd).trans hδ)
  rw [sub_mul,Model.pair_sub]
  have h₃ := size_polar u v (wheelRaw n X)
  have h₄ := size_polar u v (wheelRaw m X)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄]


end
end Linnik2.Cubes.Full.Half

end

/- ElmChange -/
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

theorem StableBound.shift_change (hF : StableBound 𝒱 1 F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, Model.mass
      (shift (-(ray x.modulus d h)) ((liveWeight x-fixedWeight m x)*F x)) ≤ ε := by
  let T : Envelope := ⟨0,1,1,one_pos,one_pos⟩
  obtain ⟨r,⟨C,hC,hc⟩,⟨D,hD,hu⟩⟩ := (hF.and (o.all_shapes hd hh T 1)).exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,η,hδ,hd',hη,h₀⟩ := strand_parameters (add_pos hC hD) zero_lt_one he
  filter_upwards [o.change_at (I:=Bool × Unit) hr one_pos hη,hc,hu] with m hm h₁ h₂
  filter_upwards [hm.filter_mono hv,h₁ _ (half_pos hδ),(h₂ _ (half_pos hδ)).filter_mono hv,
    (o.span hr).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv]
    with x hx hf hg hs hn
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hf''⟩ := hf
  rw [←one_mul (Model.mass _)]
  refine Model.l1 zero_le_one fun v hv' => ?_
  rw [←pair_adj]
  obtain ⟨g,hg',hg''⟩ := hg _ (shape_one d h hv' one_pos)
  exact polar_change ((wheel_chain hn).trans (dvd_mul_right _ _)) (dvd_mul_right _ _) hx
    hf' hg' hf'' hg'' hd' hη h₀


end
end Linnik2.Cubes.Full.Half

end

/- YewEdge -/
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

lemma norm_edge {a u : ℝ} (ha : 0 ≤ a) (hD : 0 < D) (hu : |u| ≤ a*D) :
    |u / (1+a)| ≤ D := by
  have h : 0 < 1+a := by positivity
  rw [abs_div,abs_of_pos h,div_le_iff₀ h]
  linarith only [hu,hD]

lemma norm_jump {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < D)
    (hu : |u| ≤ a*D) (hv : |v| ≤ b*D) :
    (1+a)*(u/(1+a)-v/(1+b))^2 ≤ 2*D*(|u-v| + |a-b| * D) := by
  let t := u/(1+a)-v/(1+b)
  have h : |t| ≤ 2*D :=
    (abs_sub ..).trans ((add_le_add (norm_edge ha hD hu) (norm_edge hb hD hv)).trans_eq
      (two_mul D).symm)
  have h' : |(1+a)*t| ≤ |u-v|+|a-b| * D := by
    have he : (1+a)*t = u-v-(a-b)*(v/(1+b)) := by unfold t;field_simp;ring
    rw [he]
    refine (abs_sub ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_edge hb hD hv) (abs_nonneg _)
  have hh := mul_le_mul h h' (abs_nonneg _) (by positivity)
  rwa [←abs_mul,show t*((1+a)*t)=(1+a)*(u/(1+a)-v/(1+b))^2 by unfold t;ring,
    abs_of_nonneg (by positivity : 0 ≤ (1+a)*(u/(1+a)-v/(1+b))^2)] at hh

def slope (n X d h : ℕ) (f : ZMod X → ℝ) (y : ZMod X) :=
  shift (-(ray X d h)) (wheelRaw n X * f) y / (1+terrain n X d h y)


end
end Linnik2.Cubes.Full.Half

end

/- YewCost -/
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

lemma slope_cap (n d h : ℕ) (hD : 0 < D) (hf : f ∈ Cube (ZMod X) D) :
    slope n X d h f ∈ Cube (ZMod X) D :=
  cube.mpr fun y => norm_edge (terrain_nn n X d h y) hD
    (shift_scaled (-(ray X d h)) (raw_nn n X) hf y)

lemma slope_sub (n d h : ℕ) (f g : ZMod X → ℝ) :
    slope n X d h (f-g) = slope n X d h f - slope n X d h g := by
  funext y
  simp only [slope,mul_sub,map_sub,Pi.sub_apply,sub_div]

variable [NeZero X]

lemma terrain_pos (n X d h : ℕ) (y : ZMod X) :
    0 < 1+terrain n X d h y := add_pos_of_pos_of_nonneg one_pos (terrain_nn ..)

lemma slope_energy [NeZero (span d X)] (n h : ℕ) (f : ZMod X → ℝ) :
    wsize (1+terrain n X d h) (slope n X d h f) ≤ wsize (wheelRaw n X) f := by
  have he : wsize (wheelRaw n X) f =
      𝔼 y, shift (-(ray X d h)) (wheelRaw n X * f^2) y := by rw [shift_avg];rfl
  rw [he]
  refine expect_le_expect fun y _ => ?_
  have hn := terrain_pos n X d h y
  have hp := shift_positive (-(ray X d h))
    (show ∀ y, 0 ≤ (wheelRaw n X * f^2) y from
      fun y => mul_nonneg (raw_nn n X y) (sq_nonneg _)) y
  rw [Pi.add_apply,Pi.one_apply,slope,div_pow]
  field_simp
  unfold terrain
  linarith only [hp,shift_cost (-(ray X d h)) (raw_nn n X) f y]


end
end Linnik2.Cubes.Full.Half

end

/- YewStep -/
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

lemma slope_change [NeZero X] (n m d h : ℕ) (hD : 0 < D) (hf : f ∈ Cube (ZMod X) D) :
    wsize (1+terrain n X d h) (slope n X d h f-slope m X d h f) ≤
    2*D*(Model.mass (shift (-(ray X d h)) ((wheelRaw n X-wheelRaw m X)*f)) +
      Model.mass (terrain n X d h-terrain m X d h)*D) := by
  rw [sub_mul,map_sub,Model.mass,Model.mass,expect_mul,←expect_add_distrib,mul_expect]
  refine expect_le_expect fun y _ => ?_
  exact norm_jump (terrain_nn n X d h y) (terrain_nn m X d h y) hD
    (shift_scaled (-(ray X d h)) (raw_nn n X) hf y)
    (shift_scaled (-(ray X d h)) (raw_nn m X) hf y)

abbrev flow (d h : ℕ) (F : FieldAt) : FieldAt :=
  fun x => slope x.level x.modulus d h (F x)

def fixedFlow (m d h : ℕ) (F : FieldAt) : FieldAt :=
  fun x => slope m x.modulus d h (F x)

theorem StableBound.flow_close (hF : StableBound 𝒱 1 F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, wsize (1+ground d h x)
      (flow d h F x-fixedFlow m d h F x) ≤ ε := by
  obtain ⟨D,hD,hb⟩ := hF.bounded hv
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => 2*D*(t+t*D))
    (by fun_prop) (by simp) he
  filter_upwards [hF.shift_change hv hd hh hδ,o.ground_approx hd hh hδ] with m hm hn
  unfold BoundedAt at hb
  filter_upwards [hm,hn.filter_mono hv,hb] with x hx hy hz
  exact (slope_change x.level m d h hD hz).trans ((mul_le_mul_of_nonneg_left (add_le_add hx
    (mul_le_mul_of_nonneg_right hy hD.le)) (by positivity : 0 ≤ 2*D)).trans ht)


end
end Linnik2.Cubes.Full.Half

end

/- YewMask -/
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

def wall (D : ℝ) (F : FieldAt) : FieldAt :=
  fun x => if F x ∈ Cube x.Space D then F x else 0

lemma wall_cap (hD : 0 < D) (F : FieldAt) (x : Sample) : wall D F x ∈ Cube x.Space D := by
  unfold wall
  split
  · assumption
  exact cube_zero hD.le

lemma Run.wall_moment (o : Run s (t+1) neutral η) (hD : 0 < D) (F : FieldAt) (m d h : ℕ) :
    HasMoment o (fixedFlow m d h (wall D F)) 4 := by
  refine ⟨D^4,by positivity,Eventually.of_forall fun x => expect_le univ_nonempty fun y _ => ?_⟩
  have hh := cube.mp (slope_cap m d h hD (wall_cap hD F x)) y
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 4
  rw [Even.pow_abs (by decide : Even 4)] at hu
  exact hu

lemma Run.wall_smooth (o : Run s (t+1) neutral η) (hD : 0 < D) (F : FieldAt) (m d h : ℕ) :
    RaySmooth o d h (fixedFlow m d h (wall D F)) := by
  intro ε he
  let B := residueMass m.factorial * D
  have hB : 0 < B := mul_pos (zero_lt_one.trans_le (residue_ge _)) hD
  refine ⟨⟨m,B,B,hB,hB⟩,?_⟩
  filter_upwards [o.tends.eventually_ge_atTop m] with x hx
  let r : x.Func := fun y => (1+terrain m x.modulus d h y)⁻¹
  have hr : r ∈ Cube x.Space 1 := by
    refine cube.mpr fun y => ?_
    have ht := terrain_pos m x.modulus d h y
    rw [abs_of_pos (inv_pos.mpr ht)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (terrain_nn ..))
  have hw : wheel m.factorial ∣ x.modulus := (wheel_chain hx).trans (dvd_mul_right _ _)
  have hi : Invariant (wheel m.factorial) r := fun y z => by
    unfold r
    rw [terrain_inv hw d h y z]
  refine ⟨_,cube_mult (raw_cap m x.modulus) (wall_cap hD F x),r,hr,hi,?_⟩
  have hc : r * shift (-(ray x.modulus d h)) (wheelRaw m x.modulus * wall D F x) =
      fixedFlow m d h (wall D F) x := by
    funext y
    rw [Pi.mul_apply,fixedFlow,slope,div_eq_inv_mul]
  rw [hc,sub_self]
  simpa [Model.size] using he.le


end
end Linnik2.Cubes.Full.Half

end

/- YewNear -/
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

def NearOn (𝒱 : Ultrafilter Sample) (k : ℕ) (W U : FieldAt) :=
  ∀ δ : ℝ, 0 < δ → ∃ F, StableBound 𝒱 k F ∧
    ∀ᶠ x in 𝒱, wsize (W x) (U x-F x) ≤ δ

lemma ground_positive (d h : ℕ) (x : Sample) (y : x.Space) : 0 ≤ (1+ground d h) x y :=
  (terrain_pos x.level x.modulus d h y).le

lemma StableBound.flow_near (hF : StableBound 𝒱 1 F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (k : ℕ) :
    NearOn 𝒱 k (1+ground d h) (flow d h F) := by
  intro ε he
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨D,hD,hu⟩ := hF.bounded hv
  obtain ⟨m,hm⟩ := (hF.flow_close hv hd hh hδ).exists
  have hs := (o.wall_smooth hD F m d h).deep hd
  obtain ⟨G,hG,hg⟩ := hs.near_metric (o.wall_moment hD F m d h) hv hd hh hd hh k hδ
  refine ⟨G,hG,?_⟩
  unfold BoundedAt at hu
  filter_upwards [hm,hg,hu] with x hx hy hz
  rw [fixedFlow,wall,ite_eq_left hz] at hy
  refine (dock_add (v:=fixedFlow m d h F x) (ground_positive d h x)).trans ?_
  change wsize (1+ground d h x) (fixedFlow m d h F x-G x) ≤ ε/4 at hy
  rw [Pi.add_apply,Pi.one_apply]
  linarith only [hx,hy]


end
end Linnik2.Cubes.Full.Half

end

/- YewPass -/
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

theorem Lives.flow_near (hF : Lives 𝒱 1 F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (k : ℕ) :
    NearOn 𝒱 k (1+ground d h) (flow d h F) := by
  intro ε he
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨A,hA,ha⟩ := hF _ hδ
  obtain ⟨G,hG,hg⟩ := hA.flow_near hv hd hh k _ hδ
  refine ⟨G,hG,?_⟩
  filter_upwards [ha,hg,(o.span hd).filter_mono hv] with x hx hy hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  refine (dock_add (v:=flow d h A x) (ground_positive d h x)).trans ?_
  have h₁ : wsize ((1+ground d h) x) (flow d h F x-flow d h A x) ≤ ε/4 := by
    rw [flow,flow,←slope_sub]
    exact (slope_energy _ _ _).trans hx
  linarith only [h₁,hy]

lemma slope_adjoint [NeZero X] (n d h : ℕ) (f g : ZMod X → ℝ) :
    pair (wheelRaw n X*f) (shift (ray X d h) g) =
      pair ((1+terrain n X d h)*slope n X d h f) g := by
  rw [pair_adj,pair_symm g]
  congr 1
  funext y
  rw [Pi.mul_apply,Pi.add_apply,Pi.one_apply,slope,mul_div_cancel₀ _ (terrain_pos ..).ne']


end
end Linnik2.Cubes.Full.Half

end

/- YewQuiet -/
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

def Quiet (𝒱 : Ultrafilter Sample) (k : ℕ) (W F : FieldAt) :=
  ∀ G, StableBound 𝒱 k G → FadesAt 𝒱 (fun x => pair (W x*F x) (G x))

variable {W : FieldAt}

lemma cost_identity [NeZero X] (z f g : ZMod X → ℝ) :
    wsize z f = profit (z*f) z g + wsize z (f-g) := by
  simp only [profit,Model.pair,wsize,Pi.mul_apply,Pi.sub_apply,mul_expect,
    ←expect_sub_distrib,←expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

lemma NearOn.vanish (hf : NearOn 𝒱 k W F) (hw : ∀ x y, 0 ≤ W x y)
    (hq : Quiet 𝒱 k W F) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (W x) (F x) ≤ ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨G,hG,hg⟩ := hf _ hδ
  filter_upwards [hg,hq G hG _ hδ] with x hx hy
  rw [cost_identity _ _ (G x),profit]
  linarith only [hx,(abs_le.mp hy).2,wsize_nn (hw x) (G x)]

lemma Quiet.flow (hq : Quiet 𝒱 k liveWeight F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (h : ℕ) :
    Quiet 𝒱 k (1+ground d h) (flow d h F) := by
  intro G hG ε he
  filter_upwards [hq _ (hG.step hv hd h) _ he] with x hx
  exact (congrArg abs (slope_adjoint x.level d h (F x) (G x)).symm).trans_le hx


end
end Linnik2.Cubes.Full.Half

end

/- YewEliminate -/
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

lemma Quiet.forward_test (hq : Quiet 𝒱 k liveWeight F) (hf : Lives 𝒱 1 F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hg : BoundedAt 𝒱 G D) :
    FadesAt 𝒱 fun x => pair (liveWeight x*F x) (forward d h G x) := by
  intro ε he
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => Real.sqrt (t*(2*D^2)))
    (by fun_prop) (by simp) he
  have hx := (hf.flow_near hv hd hh k).vanish (ground_positive d h) (hq.flow hv hd h) hδ
  unfold BoundedAt at hg
  filter_upwards [hx,hg,(o.span hd).filter_mono hv] with x hy hu hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have hm : (𝔼 y, (1+ground d h) x y) = 2 := by
    simp only [Pi.add_apply,Pi.one_apply,expect_add_distrib,expect_const univ_nonempty]
    have hx' : (𝔼 y, ground d h x y) = 1 := terrain_mean (dvd_mul_right _ _) _
    rw [hx',one_add_one_eq_two]
  have hb := wsize_bounded (ground_positive d h x) hu
  rw [hm] at hb
  rw [forward,liveWeight,slope_adjoint]
  exact (weighted_cs (ground_positive d h x) hy hb).trans ht

lemma Lives.shallow (h : Lives 𝒱 (k+1) F) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    Lives 𝒱 1 F := by
  intro ε he
  obtain ⟨G,hG,hg⟩ := h ε he
  exact ⟨G,hG.shallow hv,hg⟩

lemma Lives.sub (hf : Lives 𝒱 k F) (hg : Lives 𝒱 k G) : Lives 𝒱 k (F-G) := by
  have he : multAt (fun _ => -1) G = -G := by
    funext x
    rw [multAt,neg_one_smul,Pi.neg_apply]
  simpa only [he,←sub_eq_add_neg] using hf.add (hg.mult (fun _ => -1)
    zero_lt_one (Eventually.of_forall (fun _ => by simp)))


end
end Linnik2.Cubes.Full.Half

end

/- YewProject -/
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

lemma Quiet.test_lives (hq : Quiet 𝒱 k liveWeight F) (hf : Lives 𝒱 1 F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hg : Lives 𝒱 k G) :
    FadesAt 𝒱 fun x => pair (liveWeight x*F x) (G x) := by
  intro ε he
  obtain ⟨B,_,hb⟩ := hf.energy hv
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => Real.sqrt (B*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨A,hA,ha⟩ := hg _ hδ
  filter_upwards [hq _ hA _ (half_pos he),ha,hb] with x hx hy hz
  have hh := (weighted_cs (live_nn x) hz hy).trans ht
  rw [pair_symm,Model.pair_sub,pair_symm (G x),pair_symm (A x)] at hh
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hh).1,
    (abs_le.mp hh).2]

theorem Lives.projection (hf : Lives 𝒱 1 F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (k : ℕ) :
    ∃ G, Lives 𝒱 k G ∧ Quiet 𝒱 k liveWeight (F-G) := by
  obtain ⟨B,_,hB⟩ := hf.energy hv
  have hb : HasBudget 𝒱 k (liveWeight*F) := by
    refine ⟨B,fun G _ => ?_⟩
    filter_upwards [hB] with x hx
    rw [cost_identity _ _ (G x)] at hx
    exact (le_add_of_nonneg_right (wsize_nn (live_nn x) _)).trans hx
  obtain ⟨G,hG⟩ := hb.represent hv
  refine ⟨G,hG.close,fun U hU ε he => ?_⟩
  filter_upwards [hG.reads _ hU ε he] with x hx
  rw [Pi.sub_apply,mul_sub]
  exact hx


end
end Linnik2.Cubes.Full.Half

end

/- YewDeep -/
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

lemma projection_gap [NeZero X] (z f g : ZMod X → ℝ) :
    wsize z (f-g) = pair (z*(f-g)) f - pair (z*(f-g)) g := by
  rw [Model.pair,Model.pair,←expect_sub_distrib]
  exact expect_congr rfl fun y _ => by simp only [Pi.mul_apply,Pi.sub_apply];ring

/-- A single average of any bounded field lies in the weighted closure of
the signed tests at every positive fixed depth, for the growing wheel. -/
theorem BoundedAt.deep_step (hG : BoundedAt 𝒱 G D) (hD : 0 < D)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (k : ℕ) :
    Lives 𝒱 (k+1) (forward d h G) := by
  have hs := (forward_shallow hv hd hh hD hG).lives
  obtain ⟨A,hA,hq⟩ := hs.projection hv (k+1)
  have hr := hs.sub (hA.shallow hv)
  have h₁ := hq.forward_test hr hv hd hh hG
  have h₂ := hq.test_lives hr hv hA
  intro ε he
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨F,hF,hf⟩ := hA _ hδ
  refine ⟨F,hF,?_⟩
  filter_upwards [h₁ _ hδ,h₂ _ hδ,hf] with x hx hy hz
  refine (dock_add (v:=A x) (live_nn x)).trans ?_
  rw [projection_gap]
  rw [Pi.sub_apply] at hx hy
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1,hz,he]


end
end Linnik2.Cubes.Full.Half

end

/- BirchShift -/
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

lemma SmoothSum.step (hf : SmoothSum 𝒱 I k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (h : ℕ) :
    SmoothSum 𝒱 I k (forward d h F) := by
  filter_upwards [hf] with r h₁
  obtain ⟨B,hB,hb⟩ := h₁
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with m hm hm'
  intro ε he
  filter_upwards [hm ε he,(o.span hd).filter_mono hv] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  exact ⟨_,hf'.after hm' (ray x.modulus d h),by rw [forward,←map_sub];exact cube_shift _ hu⟩


theorem SmoothSum.same_size [DecidableEq I] [Nonempty I] (hf : SmoothSum 𝒱 I k F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      |wsize (liveWeight x) (F x) - wsize (fixedWeight m x) (F x)| ≤ ε := by
  obtain ⟨r,D,hD,h⟩ := hf.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,η,hδ,hd,hη,hδ'⟩ := strand_parameters hD zero_lt_one he
  filter_upwards [o.change_at (I:=Bool × I) hr hk hη,h] with m hm hu
  filter_upwards [hm.filter_mono hv,hu δ hδ,(o.span hr).filter_mono hv,
    (o.tends.eventually_ge_atTop m).filter_mono hv] with x hx hu' hv' hn
  obtain ⟨g,hg,hf'⟩ := hu'
  let : NeZero (span r.factorial x.modulus) := ⟨hv'.ne'⟩
  exact (mirror_change ((wheel_chain hn).trans (dvd_mul_right _ _)) (dvd_mul_right _ _)
    hg hf' hx hη.le hd).trans hδ'



end
end Linnik2.Cubes.Full.Half

end

/- BirchPair -/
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

lemma SmoothSum.sub (hf : SmoothSum 𝒱 I k F) (hg : SmoothSum 𝒱 I k G) :
    SmoothSum 𝒱 I k (F-G) := by
  filter_upwards [hf,hg] with r h₁ h₂
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨C,hC,hc⟩ := h₂
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with m hm hm'
  intro ε he
  filter_upwards [hm _ (half_pos he),hm' _ (half_pos he)] with x hx hx'
  obtain ⟨f,hf',hu⟩ := hx
  obtain ⟨g,hg',hv⟩ := hx'
  refine ⟨f-g,hf'.minus hg',?_⟩
  have hw : g-G x ∈ Cube x.Space (ε/2) := cube.mpr fun y =>
    (abs_sub_comm ..).trans_le (cube.mp hv y)
  have h := cube_add hu hw
  rw [add_halves] at h
  rw [Pi.sub_apply,show F x-G x-(f-g) = (F x-f)+(g-G x) by abel]
  exact h

lemma StableBound.as_pair (hf : StableBound 𝒱 k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : SmoothSum 𝒱 (Bool × Unit) k F := by
  simpa only [mul_one] using hf.product (stable_one hv) hv

lemma product_bounded (hf : StableBound 𝒱 k F) (hg : StableBound 𝒱 k G)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : ∃ D : ℝ, 0 < D ∧ BoundedAt 𝒱 (F*G) D := by
  obtain ⟨A,hA,ha⟩ := hf.bounded hv
  obtain ⟨B,hB,hb⟩ := hg.bounded hv
  exact ⟨A*B,by positivity,(ha.and hb).mono fun _ hx => cube_mult hx.1 hx.2⟩


end
end Linnik2.Cubes.Full.Half

end

/- BirchSmall -/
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

variable [DecidableEq I] [Nonempty I]

lemma SmoothSum.cost_live (hf : SmoothSum 𝒱 I k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hj : p.first ≤ j) (hy : Serves (Bool × I) (p.narrow j))
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : ∀ᶠ x in 𝒱, wsize (liveWeight x) (F x) ≤ δ) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (P x.modulus) (F x) ≤ (4.001 * Setting.fee j)*(δ+ε)+ε := by
  apply (hf.pays hv hj hy hk).apply (mul_pos (by norm_num) (Setting.fee_pos _)) _ he
  filter_upwards [hf.same_size hv (by omega) he] with m hm
  filter_upwards [hm,hu] with x hx hu'
  change wsize (fixedWeight m x) (F x) ≤ δ+ε
  linarith only [(abs_le.mp hx).1,hu']

theorem SmoothSum.measured (hf : SmoothSum 𝒱 (Bool × Unit) k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × (Bool × Unit))) < k)
    (hf' : Lives 𝒱 k F) (he : 0 < ε) :
    ∃ G, StableBound 𝒱 k G ∧ ∀ᶠ x in 𝒱,
      wsize (combinedWeight x) (F x-G x) ≤ ε := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨j,hj,h⟩ := (p.arbitrary (Bool × (Bool × Unit))).exists
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => 4.001 * Setting.fee j * (t+t)+t+t)
    (by fun_prop) (by simp) he
  obtain ⟨G,hG,hg⟩ := hf' _ hδ
  have hu := (hf.sub (hG.as_pair hv)).cost_live hv hj h hk hg hδ
  refine ⟨G,hG,?_⟩
  filter_upwards [hu,hg] with x hx hy
  rw [Pi.sub_apply] at hx
  have ha : wsize (combinedWeight x) (F x-G x) =
      wsize (P x.modulus) (F x-G x) + wsize (liveWeight x) (F x-G x) := by
    simp only [combinedWeight,wsize,Pi.add_apply,add_mul,expect_add_distrib]
  rw [ha]
  exact (add_le_add hx hy).trans ht


end
end Linnik2.Cubes.Full.Half

end

/- BirchRead -/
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

lemma portion_gap {f v : x.Func} (S : Selection)
    (hb : (𝔼 y, primeField x y) ≤ 2) (he : wsize (liveWeight x) v ≤ B)
    (hf : wsize (combinedWeight x) f ≤ δ) :
    |pair (portion S x-liveWeight x*v) f| ≤ Real.sqrt (2*δ) + Real.sqrt (B*δ) := by
  rw [split_combined] at hf
  have hp := (le_add_of_nonneg_right (wsize_nn (live_nn x) _)).trans hf
  have hw := (le_add_of_nonneg_left (wsize_nn (prime_nn x) _)).trans hf
  have hu : restrSq (P x.modulus) (S x) f ≤ δ := by
    refine le_trans (expect_le_expect fun y _ => ?_) hp
    rw [mul_comm _ (Ink.mask ..)]
    exact mul_le_mul_of_nonneg_right (portion_range S x y).2 (sq_nonneg _)
  rw [Model.pair_sub]
  exact (abs_sub ..).trans (add_le_add (portion_cost S x hb hu) (weighted_cs (live_nn x) he hw))

theorem Represents.extend_read (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hf : NearOn 𝒱 k combinedWeight F) :
    FadesAt 𝒱 (overlap (portion S-liveWeight*V) F) := by
  intro ε he
  obtain ⟨B,_,hb⟩ := hV.close.energy hv
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => Real.sqrt (2*t)+Real.sqrt (B*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨G,hG,hg⟩ := hf _ hδ
  filter_upwards [o.prime_two hv,hb,hg,hV.reads _ hG _ (half_pos he)] with x hx hy hz hu
  have hh := (portion_gap S hx hy hz).trans ht
  rw [pair_symm,Model.pair_sub,pair_symm (F x),pair_symm (G x)] at hh
  rw [overlap,Pi.sub_apply,Pi.mul_apply,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2]


end
end Linnik2.Cubes.Full.Half

end

/- BirchProduct -/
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

theorem StableBound.step_product (hf : StableBound 𝒱 (k+1) F)
    (hg : StableBound 𝒱 (k+1) G) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × (Bool × Unit))) < k+1)
    (hd : 0 < d) (hh : 0 < h) :
    NearOn 𝒱 (k+1) combinedWeight (forward d h (F*G)) := by
  obtain ⟨D,hD,hfg⟩ := product_bounded hf hg hv
  exact fun _ he => ((hf.product hg hv).step hv hd h).measured hv hk
    (hfg.deep_step hD hv hd hh k) he

theorem Represents.product_read (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × (Bool × Unit))) < k+1)
    (hd : 0 < d) (hh : 0 < h)
    (hf : StableBound 𝒱 (k+1) F) (hg : StableBound 𝒱 (k+1) G) :
    FadesAt 𝒱 (overlap (portion S-liveWeight*V) (forward d h (F*G))) :=
  hV.extend_read hv (hf.step_product hg hv hk hd hh)


end
end Linnik2.Cubes.Full.Half

end

/- AlderTail -/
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

variable [NeZero (span d X)]

lemma SignedTerm.drop_first (hf : SignedTerm I d (k+1) n D f) :
    SignedTerm I d k n D f := by
  obtain ⟨e,a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  let v (i : I) := shift (ray X d (a i 0)) (u i)
  refine ⟨e,(fun i j => a i j.succ),fun _ _ => ha _ _,fun _ _ => ha' _ _,v,?_,χ,hχ,hχ',?_⟩
  · exact fun i => cube.mp (cube_shift _ (cube.mpr (hu i)))
  congr 1
  funext x
  refine prod_congr rfl fun i _ => ?_
  rw [fullTest,probe_succ];rfl

lemma SignedSum.drop_first (hf : SignedSum I d (k+1) n f D) : SignedSum I d k n f D := by
  induction hf with
  | mono h => exact .mono h.drop_first
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂
  | scale s _ h => exact .scale s h


end
end Linnik2.Cubes.Full.Half

end

/- AlderLower -/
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

lemma StableBound.drop_first (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : StableBound 𝒱 k F := by
  filter_upwards [hf] with r hr
  obtain ⟨D,hD,h⟩ := hr
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with m hm
  intro ε he
  filter_upwards [hm ε he,(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx hs
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,⟨A,ha,ha'⟩,hu⟩ := hx
  exact ⟨f,⟨A,ha.drop_first,ha'⟩,hu⟩

lemma StableBound.lower (hf : StableBound 𝒱 n F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : k ≤ n) : StableBound 𝒱 k F := by
  induction hk with
  | refl => exact hf
  | step _ ih => exact ih (hf.drop_first hv)

theorem SmoothSum.product (hf : SmoothSum 𝒱 I k F) (hg : SmoothSum 𝒱 I k G)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    SmoothSum 𝒱 (Bool × I) k (F*G) := by
  filter_upwards [hf,hg] with r h₁ h₂
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨C,hC,hc⟩ := h₂
  let D := B+C
  have hD : 0 < D := add_pos hB hC
  refine ⟨D*D,by positivity,?_⟩
  filter_upwards [hb,hc] with m hm hm'
  intro ε he
  have hδ : 0 < min 1 (ε/(1+2*D)) := by positivity
  filter_upwards [hm _ hδ,hm' _ hδ,(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx hx' hs
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  obtain ⟨g,hg',hw⟩ := hx'
  have a := hf'.weaken (le_add_of_nonneg_right hC.le)
  have b := hg'.weaken (le_add_of_nonneg_left hB.le)
  exact ⟨f*g,a.mix b,cube_product_error hD a.cap b.cap hu hw⟩


end
end Linnik2.Cubes.Full.Half

end

/- AlderWidth -/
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

def FitsDegree (𝒱 : Ultrafilter Sample) (I : Type) [Fintype I] (j : ℕ) :=
  ∀ k : ℕ, (∀ F, StableBound 𝒱 k F → SmoothSum 𝒱 I k F) ∧
    ∀ F, StableBound 𝒱 k F → ∀ u : Fin j → FieldAt, (∀ i, StableBound 𝒱 k (u i)) →
      SmoothSum 𝒱 I k (F * ∏ i, u i)

lemma degree_exists (hv : (𝒱 : Filter Sample) ≤ o.models) (j : ℕ) :
    ∃ I : Type, ∃ _ : Fintype I, Nonempty I ∧ FitsDegree 𝒱 I j := by
  induction j with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun k => ⟨fun _ h => h,?_⟩⟩
    intro F hF u _
    rw [prod_of_isEmpty,mul_one]
    exact hF
  | succ j ih =>
    obtain ⟨I,hI,h₀,h⟩ := ih
    refine ⟨Bool × I,inferInstance,inferInstance,fun k => ⟨?_,?_⟩⟩
    · intro F hf
      simpa only [mul_one] using ((h k).1 F hf).product ((h k).1 _ (stable_one hv)) hv
    intro F hf u hu
    have h₁ := (h k).2 F hf (fun i => u i.succ) (fun i => hu i.succ)
    have h₂ := (h k).1 _ (hu 0)
    rw [Fin.prod_univ_succ,mul_left_comm]
    exact h₂.product h₁ hv


end
end Linnik2.Cubes.Full.Half

end

/- AlderFull -/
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

variable [DecidableEq I] [Nonempty I]

theorem SmoothSum.full_measured (hf : SmoothSum 𝒱 I k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hi : FitsDegree 𝒱 I j) (hf' : Lives 𝒱 k F) (he : 0 < ε) :
    ∃ G, StableBound 𝒱 k G ∧ ∀ᶠ x in 𝒱,
      wsize (combinedWeight x) (F x-G x) ≤ ε := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨r,hj,h⟩ := (p.arbitrary (Bool × I)).exists
  obtain ⟨δ,hδ,_,ht⟩ := tiny_continuous (f:=fun t => 4.001 * Setting.fee r * (t+t)+t+t)
    (by fun_prop) (by simp) he
  obtain ⟨G,hG,hg⟩ := hf' _ hδ
  have hu := (hf.sub ((hi k).1 G hG)).cost_live hv hj h hk hg hδ
  refine ⟨G,hG,?_⟩
  filter_upwards [hu,hg] with x hx hy
  rw [Pi.sub_apply] at hx
  have ha : wsize (combinedWeight x) (F x-G x) =
      wsize (P x.modulus) (F x-G x) + wsize (liveWeight x) (F x-G x) := by
    simp only [combinedWeight,wsize,Pi.add_apply,add_mul,expect_add_distrib]
  rw [ha]
  exact (add_le_add hx hy).trans ht


lemma FitsDegree.measure (hi : FitsDegree 𝒱 I j)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × I)) < n+1) (hk' : k ≤ n+1)
    (hd : 0 < d) (hh : 0 < h) (hf : SmoothSum 𝒱 I (n+1) F)
    (hb : BoundedAt 𝒱 F D) (hD : 0 < D) :
    NearOn 𝒱 k combinedWeight (forward d h F) := by
  intro δ hδ
  obtain ⟨G,hG,hg⟩ := (hf.step hv hd h).full_measured hv hk hi (hb.deep_step hD hv hd hh n) hδ
  exact ⟨G,hG.lower hv hk',hg⟩


end
end Linnik2.Cubes.Full.Half

end

/- AlderStack -/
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

def towerAt (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func) (d h n : ℕ) : FieldAt :=
  fun x => χ x * weave d (k:=n) (fun _ _ => h) (u x)

def GoodTower (q : ℕ) (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func) (x : Sample) :=
  (∀ i y, |u x i y| ≤ 1) ∧ χ x ∈ Cube x.Space 1 ∧ Invariant (wheel q.factorial) (χ x)

lemma FitsDegree.tower (hi : FitsDegree 𝒱 I j)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h)
    (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func)
    (hg : ∀ᶠ x in 𝒱, GoodTower q χ u x) (n : ℕ) :
    SmoothSum 𝒱 I n (towerAt χ u d h n) := by
  have hχ : StableBound 𝒱 n χ := by
    simpa only [mul_one] using (stable_one (k:=n) hv).cover (G:=χ) (q:=q)
      zero_lt_one (hg.mono fun _ hx => hx.2)
  let v (i : Fin j) : FieldAt := fun x => strideTest x.modulus d n h (u x i)
  have hf (i) : StableBound 𝒱 n (v i) := by
    refine stable_of_shape (T:=⟨0,1,1,one_pos,one_pos⟩) hv hd hh ?_
    filter_upwards [hg] with x hx
    exact ⟨_,cube.mpr (hx.1 i),1,cube.mpr (fun _ => by simp),fun _ _ => rfl,by rw [one_mul]⟩
  have heq : towerAt χ u d h n = χ * ∏ i, v i := by
    funext x y
    simp only [towerAt,weave,Pi.mul_apply,Finset.prod_apply,v]
    rfl
  rw [heq]
  exact (hi n).2 χ hχ v hf


end
end Linnik2.Cubes.Full.Half

end

/- AlderRead -/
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

def backShift (d h : ℕ) (F : FieldAt) : FieldAt :=
  fun x => shift (-(ray x.modulus d h)) (F x)

def runout (d h : ℕ) (S : Selection) (V : FieldAt) :=
  backShift d h (portion S-liveWeight*V)

lemma tower_bounded (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func)
    (hg : ∀ᶠ x in 𝒱, GoodTower q χ u x) (b n : ℕ) :
    BoundedAt 𝒱 (towerAt χ u d b n) 1 := by
  unfold BoundedAt
  filter_upwards [hg,(o.span hd).filter_mono hv] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  exact Stacked.bound (I:=Fin j) (d:=d) (h:=b) (k:=n) (n:=q)
    ⟨_,hx.1,_,hx.2.1,hx.2.2,rfl⟩

lemma FitsDegree.read [DecidableEq I] [Nonempty I]
    (hi : FitsDegree 𝒱 I j) (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × I)) < n+1) (hk' : k ≤ n+1)
    (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func)
    (hg : ∀ᶠ x in 𝒱, GoodTower q χ u x) :
    FadesAt 𝒱 (overlap (runout d h S V) (towerAt χ u d b (n+1))) := by
  have hm := hi.measure hv hk hk' hd hh (hi.tower hv hd hb χ u hg (n+1))
    (tower_bounded hv hd χ u hg b (n+1)) one_pos
  intro ε he
  filter_upwards [hV.extend_read hv hm _ he] with x hx
  rw [overlap,forward,pair_adj,pair_symm] at hx
  exact hx


end
end Linnik2.Cubes.Full.Half

end

/- AlderPick -/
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

variable {j : ℕ}

lemma uniform_stack (D : FieldAt)
    (h : ∀ (χ : FieldAt) (u : ∀ x : Sample, Fin j → x.Func),
      (∀ᶠ x in 𝒱, GoodTower q χ u x) →
      FadesAt 𝒱 (overlap D (towerAt χ u d b n))) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ f, Stacked (Fin j) d b n q 1 f → |pair (D x) f| ≤ ε := by
  let R (x : Sample) (χ : x.Func) (u : Fin j → x.Func) :=
    (∀ i y, |u i y| ≤ 1) ∧ χ ∈ Cube x.Space 1 ∧ Invariant (wheel q.factorial) χ ∧
      ε < |pair (D x) (χ * weave d (k:=n) (fun _ _ => b) u)|
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  have hx (x) : ∃ χ u, (∃ χ' v, R x χ' v) → R x χ u := by
    by_cases h' : ∃ χ' v, R x χ' v
    · obtain ⟨c,v,hv⟩ := h'
      exact ⟨c,v,fun _ => hv⟩
    exact ⟨0,0,fun p => (h' p).elim⟩
  choose χ u hu using hx
  have hr : ∀ᶠ x in 𝒱, R x (χ x) (u x) := by
    filter_upwards [hb] with x hx
    apply hu x
    push Not at hx
    obtain ⟨f,⟨v,hv,c,hc,hi,rfl⟩,h'⟩ := hx
    exact ⟨c,v,hv,hc,hi,h'⟩
  have hg : ∀ᶠ x in 𝒱, GoodTower q χ u x :=
    hr.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  obtain ⟨x,h₁,h₂⟩ := (hr.and (h χ u hg _ he)).exists
  exact h₁.2.2.2.not_ge h₂


end
end Linnik2.Cubes.Full.Half

end

/- AlderUniform -/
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

lemma Represents.uniform_degree (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    (j : ℕ) : ∃ K : ℕ, ∀ q : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝒱, ∀ f, Stacked (Fin j) d b K q 1 f →
      |pair (runout d h S V x) f| ≤ ε := by
  obtain ⟨I,hI,hN,hi⟩ := degree_exists hv j
  let r := 2*exponent (Vertex (Bool × I))
  refine ⟨r+k+1,fun q _ he => uniform_stack _ ?_ he⟩
  exact fun χ u hg => hi.read hV hv (show r < r+k+1 by omega) (by omega) hd hh hb χ u hg

def WeightedFabric (𝒱 : Ultrafilter Sample) (d h b : ℕ) (U : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ K : ℕ, ∃ q : ℕ, ∃ A : ℝ,
    ∀ᶠ x in 𝒱, ∃ f, Built q d b K j f A ∧ wsize (1+ground d h x) (U x-f) ≤ ε

lemma runout_gap [NeZero (span d x.modulus)] {f : x.Func}
    (hp : (𝔼 y, rawPrime d h neutral x y ^ 2) ≤ A)
    (hv : wsize (liveWeight x) (V x) ≤ B) (hf : wsize (1+ground d h x) f ≤ δ) :
    |pair (runout d h S V x) f| ≤ Real.sqrt (A*δ) + Real.sqrt (B*δ) := by
  have hh := ahead_gap S x hp hv hf
  rw [pair_adj,pair_symm] at hh
  exact hh


end
end Linnik2.Cubes.Full.Half

end

/- AlderResult -/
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

theorem Represents.fabric (hV : Represents 𝒱 k (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    (hU : WeightedFabric 𝒱 d h b U) :
    FadesAt 𝒱 (overlap (runout d h S V) U) := by
  intro ε he
  obtain ⟨A,_,ha⟩ := o.raw_moment hd hh (by decide : 2 ≤ 8)
  obtain ⟨B,_,hc⟩ := hV.close.energy hv
  obtain ⟨δ,hδ,_,hp⟩ := tiny_continuous
    (f:=fun t => Real.sqrt (A*t)+Real.sqrt (B*t)) (by fun_prop) (by simp) (half_pos he)
  obtain ⟨j,hj⟩ := hU _ hδ
  obtain ⟨K,hK⟩ := hV.uniform_degree hv hd hh hb j
  obtain ⟨q,R,hq⟩ := hj K
  have h₁ : 0 < ε/2 / (|R|+1) := by positivity
  filter_upwards [ha.filter_mono hv,hc,hq,hK q _ h₁,(o.span hd).filter_mono hv]
    with x hx hy hz ht hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf,hu⟩ := hz
  have h₂ := (runout_gap (S:=S) hx hy hu).trans hp
  have ht' := (mul_le_mul_of_nonneg_right (show R ≤ |R|+1 from
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) h₁.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  have h₃ := (hf.pair_bound ht).trans ht'
  rw [pair_symm,Model.pair_sub,pair_symm (U x),pair_symm f] at h₂
  rw [overlap,abs_le]
  constructor <;> linarith only [(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]


end
end Linnik2.Cubes.Full.Half

end
