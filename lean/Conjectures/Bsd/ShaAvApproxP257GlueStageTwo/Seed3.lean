import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Seed2

/-!
Port of OAI `ShaAV/Seed/{Origins, End, Proof}.lean` over the platform definitions:
the origin, division and marked-root stages combine to `SAV.Approximation`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym
open Real Module Filter

/-! ## Origins -/

section Origins

variable [Pads] [TorusKit] [MetricKit] {X : AV} [X.Standard] {F : Amb} [NumberField F]

set_option maxRecDepth 100000 in
theorem divide (d : X.Defined F) (S : Finset Nat.Primes) (hs : Safe X S) :
    ∀ᶠ u in largeV X.g, ∀ p ∉ S, CanDivide d S u p := by
  filter_upwards [V.eventually_dim (g₀ := X.g), eventually_small_primes X.g S] with u hd hs'
  intro p hp K nK hK hb b hr
  obtain ⟨b', rfl⟩ := Tr.nsmul_surjective X _ (V.D_pos u) b
  obtain ⟨L, nL, hL, deg, hr', cheap⟩ := Tr.AV.exists_division_field X d hK (V.D_pos u) hr
  exact ⟨L, nL, b', hL, after_division hb hs' hp hL deg
    (by rw [← hd]; exact log_division u)
    (fun q hq e => (cheap q (hs q hq).1 ((hs q hq).2 u) e).le), hr', rfl⟩

variable [X.Algebraic] [X.Simple] [Auxiliary.Theory]

set_option maxRecDepth 100000 in
theorem origins (d : X.Defined F) (S : Finset Nat.Primes) (hs : Safe X S) :
    ∀ᶠ u in largeV X.g, Origins d S u := by
  obtain ⟨C, -, aux⟩ := Auxiliary.Theory.origin X F d S
  filter_upwards [V.eventually_dim (g₀ := X.g), eventually_small_primes X.g S,
    V.eventual_real (g₀ := X.g) C] with u hd hs' hc
  intro p M T h
  obtain ⟨a, K, nK, hK, defn, rat, ht, -, cost, unram, exc⟩ :=
    aux M T h.killed p (hc.trans (Nat.cast_le.mpr (p_large h.low))) h.ple
  obtain ⟨L, nL, hL, deg, grid, cheap⟩ := Tr.AV.exists_grid_field X d hK (V.D_pos u)
  have bud := start hs' h.clean unram (cost.trans (Input.money h hc))
    (fun q hq e => (exc q hq e).trans hc) hL deg
    (by rw [← hd]; exact log_grid u)
    (fun q hq e => (cheap q (hs q hq).1 ((hs q hq).2 u) e).le)
  exact ⟨L, nL, a, hK.trans hL, grid, Tr.Action.Defined.mono defn hL, rat,
    Input.height h (ht.trans (Input.money h hc)), bud⟩

end Origins

/-! ## End -/

section End

variable [NNData] [Span.API] [MetricKit]
variable {X : AV} [X.Algebraic] [X.Standard] [X.Simple] {F : Amb} [NumberField F]

set_option maxRecDepth 100000 in
theorem make (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) (hs : Safe X S) :
    ∀ᶠ u in largeV X.g, Origins d S u → (∀ p ∉ S, CanDivide d S u p) → Roots d S u →
      ∀ p M (T : @Twist F X.pts X.add (X.auto d)), SAV.Approx.Input S u p M T →
        SAV.Approx.Output S u p T := by
  obtain ⟨A, -, plain⟩ := Span.PlainAPI.plain X
  obtain ⟨c, -, switches⟩ := Span.API.for_switch X hg F d
  filter_upwards [V.eventually_dim (g₀ := X.g), V.eventual_nat (g₀ := X.g) (avE X),
    V.eventual_real (g₀ := X.g) A, V.eventual_nat (g₀ := X.g) c] with u hd he ha hc
  intro origins div roots p M T h
  obtain ⟨K, nK, a, z⟩ := origins p M T h
  obtain ⟨good, unit⟩ := hs p h.clean
  refine Origin.output z roots (div p h.clean) hd h.low h.high good (unit u) ?_ ?_
  · exact span_paid _ (plain K (defMono d z.le) _).symm.le ha he h.high (Nat.sub_le ..)
  · intro τ ht
    have sp := switches T z.le z.defined z.ralg (z.height.trans (inv_D2_le_one u))
      (z.grid _ ht) (V.D_pos u) ht (start_cost z.budget) (hc.trans (p_large h.low))
      (ordSw_pos u) (hc.trans (Y_le_ell_nat u)) (by rw [← hd]; exact cost_bound h.high)
      (h.high.trans (cP_le_ell u (c := 2) (by norm_num))) (p.prop.one_le.trans h.ple) h.killed
      (Input.for_span h hc)
    refine sp.symm.le.trans (Submodule.span_mono ?_)
    intro f hf
    exact ⟨Adelic.AV.SmallSec.mono hf.1 (end_mono u hc),
      fun e i => hf.2 e _ (mem_pair.mp i.property)⟩

end End

/-! ## Proof -/

set_option maxRecDepth 100000 in
theorem approximation [NNData] [Pads] [MetricKit] [TorusKit]
    [Auxiliary.Theory] [Volume.Theory]
    [Mark.Target] [Inner.MajorityKit] [Span.API] : SAV.Approximation where
  requests X _ _ _ := by
    have hg : 0 < X.g := (Tr.g_pos_iff X).mpr AV.Simple.nontrivial
    refine ⟨⊥, Met.numberField_bot, fun F _ _ d => ?_⟩
    obtain ⟨S₀, h⟩ := safe X
    refine ⟨S₀, fun S hS => ?_⟩
    have hs := h S hS
    filter_upwards [origins d S hs, divide d S hs, roots hg d S, make hg d S hs]
      with u origin div root finish
    exact finish origin div root

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx
