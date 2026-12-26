import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Expand
import Conjectures.Erdos.P388.Part002
import Conjectures.Erdos.P388.Part004

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.ABC.Rational.Representatives
section FileRepresentatives
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial

variable {σ : Type} {E : ℕ}

def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i

variable (p s : ℕ) [Fact p.Prime]

def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))

variable {p s}

def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f

def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end FileRepresentatives

-- OAI.NumberTheory.ABC.Rational.Agreement
section FileAgreement
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial

variable {p s T : ℕ} {ε ρ : ℝ} {σ : Type} {E : ℕ}

private theorem powers_le (h : s * ρ ≤ ε / 2) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s - 1)
    (powers p s ε T i : ℝ) ≤
      max 0 ((((powIdx i : ℝ) - 1)/2 - (3/2) * ε * powIdx i) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * ε * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (p : ℝ) ^ (s - 1) * (T * rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate * D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i * D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime]

theorem common_eval (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (z : σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0), eval z (F.a 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _

variable [NeZero s]

private theorem base_digitW_pow (g : MvPolynomial σ ℤ) :
    W.base (digitW p s g) ^ (p ^ (s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h : q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q, iterateFrobenius_def, digitW, evalU]
  rw [← h]
  simp [q, iterateFrobenius_def]

omit [NeZero s] in

private theorem adapted_eq (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) + digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull, he, fromDir_corrected]
  rfl

theorem jet_rep (stability : StabilityLemma)
    (F : Form σ E) (hp : E < p) (h : s * ρ ≤ ε / 2)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota ε T i) * rep F ε ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota ε T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s ε T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end FileAgreement

-- OAI.NumberTheory.ABC.Rational.ResidualBounds
section FileResidualBounds
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial

variable {σ : Type} {E : ℕ}
variable (F : Form σ E)

private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl

private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ

private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _

private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, ite_eq_right (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero

private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring

variable {p s : ℕ} [Fact p.Prime]

private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW

private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)

private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _

private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _

variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}

theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring

theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end FileResidualBounds

-- OAI.NumberTheory.ABC.Rational.Residual
section FileResidual
section
namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Representatives

private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm

theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩

end OAI.NumberTheory.ABC.Rational
end
end FileResidual
