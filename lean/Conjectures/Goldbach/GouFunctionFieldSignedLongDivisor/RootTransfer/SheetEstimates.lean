import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Grades

/-!
# Uniform parameter and displacement bounds

For an odd prime and parameter share at most 1/8 the scaled map has
valuation at least 1/2. The mixed determinant costs at most n/8, with
a gain k from the k derivative columns.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Dwork TgfqtShortProof Finset MvPolynomial LongDivisor Filter

namespace RootTransfer

variable {p n d k : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {θ : ℝ}

theorem gradeBound.prod_zero {I : Type} {f : I → Sheet J p n} {s : Finset I}
    (h : ∀ i ∈ s, gradeBound θ (f i) 0) : gradeBound θ (∏ i ∈ s, f i) 0 := by
  simpa using gradeBound.same_prod h

theorem gradeBound.pow_zero {P : Sheet J p n} (h : gradeBound θ P 0) (r : ℕ) :
    gradeBound θ (P^r) 0 := by simpa using h.pow r

variable (D : Data p) (A : Family p d J n)

theorem phase_grade (θ : ℝ) (u : ZMod p → Fin (n+1)) :
    gradeBound θ (phase (ground J n D.z) u) 0 := by
  have h : gradeBound θ (ground J n D.z) 0 := gradeBound.scalar (orderBound.at_zero D.unit.le)
  exact gradeBound.prod_zero fun a _ => (h.pow_zero a.val).pow_zero _

theorem summand_grade (hθ : 0 ≤ θ) (b : ZMod d) (i : Fin n) (u : ZMod p → Fin (n+1)) :
    gradeBound θ (summand (ground J n D.z) (input D A b) i u) (p * toll p θ) := by
  rw [summand]
  split
  · apply ((phase_grade D θ u).mul (gradeBound.same_prod
      (f:=fun a => fullCoeff (input D A b) (u a).val) (s:=univ)
      (fun a _ => gradeBound.isCoeff (input_grade D A hθ b) (toll_nonpos p hθ) _))).weaken
    simp [ZMod.card]
  · exact gradeBound.zero _ _

theorem mixed_cost (p : ℕ) [Fact p.Prime] (hθ : θ ≤ 1/8) :
    (3:ℝ)/4 ≤ 1 + p * toll p θ := by
  rw [toll,mul_neg,← sub_eq_add_neg,← mul_div_assoc,le_sub_comm,
    div_le_iff₀ (sub_pos.mpr (prime_real_lower p))]
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith

variable [NeZero d]

theorem input_frob (ho : p ≠ 2) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/8) (b : ZMod d) (i : Fin n) :
    gradeBound θ (input D A b i ^ p - baseNext A b i) (3/4) := by
  have hp : (3:ℝ) ≤ p := by
    exact_mod_cast show 3 ≤ p by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨T,he⟩ := frobenius_sum p (inputTerm D A b i)
  rw [input_as_sum,he,next_as_sum,add_right_comm,add_sub_cancel_right]
  apply gradeBound.add
  · have h : gradeBound θ (inputTerm D A b i none) (1/4) := by
      rw [inputTerm]
      exact gradeBound.fixed (((level.const D.scale).mul (level.var i)).weaken (by norm_num))
    exact (h.pow p).weaken (by linarith)
  · apply gradeBound.weaken _ (mixed_cost p hθ')
    apply gradeBound.mul gradeBound.prime
    apply gradeBound.sum
    intro u _
    simpa only [card_univ,ZMod.card] using
      (gradeBound.same_prod (s:=univ) (f:=fun a => inputTerm D A b i (u a))
        (fun a _ => inputTerm_grade D A hθ b i (u a)))

theorem evolve_grade (ho : p ≠ 2) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/8) (b : ZMod d) (i : Fin n) :
    gradeBound θ (evolve D A b i) (1/2) := by
  have hz := D.hz.map_of_injective (ground_inj (J:=J) (n:=n))
  obtain ⟨T,ht⟩ := phi_decompose hz ho (input D A b) i
  rw [evolve,ht,add_sub_right_comm]
  refine ((gradeBound.scalar D.inverse).mul
    ((input_frob D A ho hθ hθ' b i).add ?_)).weaken (by norm_num)
  apply gradeBound.weaken _ (mixed_cost p hθ')
  exact gradeBound.prime.mul (gradeBound.sum fun u _ => summand_grade D A hθ b i u)

section Wide

omit [NeZero d]

theorem wide_grade (hθ : 0 ≤ θ) (b : ZMod d) (u v : Pick (Fin n) k) :
    gradeBound θ (wideDet p (input D A b) u v) ((k:ℝ) - n*θ) := by
  let r := (p-1)*n
  let B := wide p r (input D A b) u v
  have hp : (r:ℝ) * toll p θ = -(n*θ) := by
    rw [show (r:ℝ) = ((p:ℝ)-1)*n by unfold r; rw [Nat.cast_mul,
        Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one],toll]
    have hpn := (sub_pos.mpr (prime_real_lower p)).ne'
    field_simp
  have hl (i) (j : Fin n) : gradeBound θ (B i (.inl j)) 0 := by
    simp only [B,wide,Matrix.of_apply,Sum.elim_inl]
    split
    · exact gradeBound.one _
    · exact gradeBound.zero _ _
  have hr (i) (j : Fin r) : gradeBound θ (B i (.inr j)) (toll p θ) := by
    simp only [B,wide,Matrix.of_apply,Sum.elim_inr]
    split
    · exact gradeBound.isCoeff (input_grade D A hθ b) (toll_nonpos p hθ) _
    · exact gradeBound.zero _ _
  have hb : gradeBound θ B.det (-(n*θ)) := by
    rw [Matrix.det_apply']
    apply gradeBound.sum
    intro τ _
    have hi (a : ℤ) : gradeBound θ (a : Sheet J p n) 0 := by
      rw [← map_intCast (ground J n)]
      exact gradeBound.scalar (orderBound.intCast _)
    rw [Fintype.prod_sum_type]
    have h₁ := gradeBound.prod_zero (s:=univ) (f:=fun j => B (τ (.inl j)) (.inl j))
      (fun j _ => hl _ j)
    have h₂ := gradeBound.same_prod (s:=univ) (f:=fun j => B (τ (.inr j)) (.inr j))
      (fun j _ => hr _ j)
    rw [card_univ,Fintype.card_fin,hp] at h₂
    exact ((hi _).mul (h₁.mul h₂)).weaken (by simp)
  exact ((gradeBound.prime.pow k).mul hb).weaken (by rw [mul_one,sub_eq_add_neg])

end Wide

theorem H_level (ho : p ≠ 2) (b : ZMod d) {z : J → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ 1) (i : Fin n) :
    level (Hstep D A b z i) (1/2) :=
  (evolve_grade D A ho le_rfl (by norm_num) b i).specialize hz

omit [NeZero d] in
theorem W_level (b : ZMod d) {z : J → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (i j : Pick (Fin n) k) : level (Wstep D A b z k i j) 0 :=
  ((wide_grade D A le_rfl b i j).specialize hz).weaken (by simp)

theorem approx_converges (ho : p ≠ 2) {s : ℕ} (hs : 1 ≤ s) (hn : 0 < n)
    {t : J → FExt p d s} {f : Polynomial (FExt p d s)} (hf : f.IsMonicOfDegree n)
    (h : A.realizes (NeZero.pos d) hs t f) :
    Tendsto (fun N => approx D A N t) atTop (𝓝 (GFGStep.muZ f : ℂ_[p])) :=
  approx_limit D A t ho (NeZero.pos d) hs hn hf h
    (fun b => H_level D A ho _ (coords_small t b))
    (fun b => W_level D A _ (coords_small t b))

abbrev State (n N k : ℕ) := Pick (Fin n) k × Cut (Fin n) N

def price {n N k : ℕ} (i : State n N k) : ℝ :=
  k - (n:ℝ) * (1/8) + (i.2.val.degree:ℝ) * (1/2)

theorem step_grade (ho : p ≠ 2) (N k : ℕ) (b : ZMod d) (i j : State n N k) :
    EnvelopeTheta (1/8) (fun z => Tstep D A N k b z i j) (price i) := by
  have hw := wide_grade D A (by norm_num : (0:ℝ) ≤ 1/8) b i.1 j.1
  have hh := gradeBound.mon (evolve_grade D A ho (by norm_num : (0:ℝ) ≤ 1/8) le_rfl b) i.2.val
  refine ((hw.mul hh) j.2.val).congr ?_
  intro z
  simp only [Tstep,block,Wstep,Matrix.of_apply,Pi.mul_apply,mono,Finset.prod_apply,Pi.pow_apply,Hstep]

end RootTransfer
