import Conjectures.Erdos.P388.Part052
import Conjectures.Erdos.P388.Part067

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

-- Runs.LabelAxis
section FileLabelAxis
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ Z : Type} {P : ProbeParameters}
  [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] [Fintype Z]
  [DecidableEq P.Target] {j k B N T L a l : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {M : MvPolynomial σ K}
  {x : P.I → P.Target → σ → K}
  {W : Tags P (Mon σ k) (Fin L) (𝓞 K)}
  {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)} {v : σ → ℝ} {b : ℝ}

omit [Fintype σ] [DecidableEq σ] [CharZero K] in
theorem vec_eq (i : σ) (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N*T) :
    Rank.FibrePair.vec K i B T L =
      extend (Fibre.tagChange K B T L) (fun r => X i ^ r.val) := by
  funext r
  unfold Rank.FibrePair.vec extend
  rw [Fibre.tagChange_eval₂ C (X i) hB hN hT hL]
  rw [Fibre.tag,Fibre.liftUniv,Polynomial.aeval_def,MvPolynomial.algebraMap_eq]

theorem Axis.accept (p : Axis σ Z)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N*T) (hLpos : 0 < L)
    (hC : Coupled W S j x (Rank.FibrePair.vec K p.i B T L) I
      (Decode.multiplier M T k) (Fibre.rowChange K p.i B N T k I))
    (hgrid : ∀ i, ∃ d : Finset K, (∀ t, x i t p.i ∈ d) ∧ d.card * (j+1) ≤ L)
    (hinj : ∀ i, Function.Injective (fun t => x i t p.i))
    (hx : ∀ i, Decode.Separated (x i) v b) (hv : ∀ t, v t ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hm : ∀ t, ∀ m ∈ I t, m p.i < N*T)
    (ha : ∀ r : Decode.Row I, r.2.val p.i < a*L)
    (hl : ∀ r : Decode.Row I, ∀ z, r.2.val (p.e z) < l)
    (hj : j ≤ k) :
    ∃ Q : Supply (Fin (3*L)) (Fibres Bool Z a 1 l) (Fin L) (Decode.Row I) K,
      Accept W S Q (Fin (singleSide j)) (Rest Z j) := by
  rw [vec_eq _ hB hN hT hL] at hC
  let D := Fibre.tagChange K B T L
  let E : Matrix (Fin L) (Fin L) K := D⁻¹
  let G := Fibre.rowChange K p.i B N T k I
  let d := fun (i : Fin (3*L)) (r : Fin L) => (i.val : K) ^ r.val
  have hD : E * D = 1 := Fibre.tagChange_inv_mul hB hN hT hL
  have hG : G⁻¹ * G = 1 := Fibre.rowChange_inv_mul hB hN hT hm k
  let s := single j p.i p.e p.hi
  have hinv := invert_basis hD (fun i => X p.i ^ i.val)
  have hc : Function.Injective (fun i : Fin (3*L) => (i.val : K)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  refine ⟨supply (evalExt D d) (basisRows E G (p.rows hLpos ha hl)), ?_⟩
  refine hC.test hG s ((Triple.axis (X p.i) hc).extend_basis D) ?_ ?_ hx hv hcov rfl hj
  · intro i
    have h := p.rep hLpos ha hl
      (fun _ : P.Target => Decode.multiplier M T k)
      (fun _ => blockChoice P i)
    exact (h.rows G).basis (extend D (fun i => X p.i ^ i.val)) E hinv
  · intro i
    obtain ⟨_,hd,hcard⟩ := hgrid i
    exact (single_tags p.i p.e p.hi hd (hinj i) hcard).basis E (fun _ => hinv)

end Consecutive.Label
end
end
end FileLabelAxis

-- Runs.LabelRates
section FileLabelRates
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ Z N : Type} {P : ProbeParameters}
  [Field K] [Fintype σ] {Γ g c b ρ δ : ℝ} {m n j k T : ℕ}
  {v : σ → ℝ}

lemma log_nodes {a b d : ℕ} (h : a ≤ b*d) :
    log (a:ℝ) ≤ log (b:ℝ) + log (d:ℝ) := by
  by_cases ha : a = 0
  · rw [ha,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hb : 0 < b*d := lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h
  have hd := Nat.pos_of_ne_zero (right_ne_zero_of_mul hb.ne')
  have hb' := Nat.pos_of_ne_zero (left_ne_zero_of_mul hb.ne')
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

def nPair (m n j : ℕ) := 3*(m*(j+1))*(3*(n*(j+1)))

theorem pair_nodes (m n j : ℕ) :
    nPair m n j ≤ m*n*(side j*side j)*1296 := by
  have h := side_bound j
  unfold nPair
  calc
    _ ≤ 3*(m*(12*side j))*(3*(n*(12*side j))) := by gcongr
    _ = _ := by ring

theorem single_nodes (m j : ℕ) :
    3*(m*(j+1)) ≤ m*singleSide j*18 := by
  have h := single_bound j
  calc
    _ ≤ 3*(m*(6*singleSide j)) := by gcongr
    _ = _ := by ring

theorem pair_cost (j : ℕ) (hN : m*n = Nat.card N) :
    log (Nat.card (Fin (nPair m n j))) ≤
    log (Nat.card (N × Fin (side j * side j))) + log 1296 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,←hN]
  simpa only [Nat.cast_ofNat] using log_nodes (pair_nodes m n j)

theorem single_cost (j : ℕ) (hN : m = Nat.card N) :
    log (Nat.card (Fin (3*(m*(j+1))))) ≤
    log (Nat.card (N × Fin (singleSide j))) + log 18 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,←hN]
  simpa only [Nat.cast_ofNat] using log_nodes (single_nodes m j)

theorem covers_short (plan : Decode.Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j ≤ k) :
    Decode.Covers (Decode.sets hv Γ g c T false) v (Decode.selectorCost b j) := by
  apply (plan.select hv hT hK false).mono
  have hb := plan.sep_nn
  unfold Decode.selectorCost
  gcongr

def radix (c ρ δ : ℝ) := Decode.width c ρ δ

def basisCost (Z : Type) (c ρ δ : ℝ) (b : ℕ) : ℝ :=
  log (Decode.toll Bool Z (radix c ρ δ) b (2*radix c ρ δ))

lemma radix_pos (plan : Decode.Plan Γ g c b ρ) (hd : 0 < δ) : 0 < radix c ρ δ := by
  have hh := plan.cost_nn
  have hr := plan.rho_pos
  exact Nat.ceil_pos.mpr (by positivity)

abbrev FibreCount (Z : Type) (c ρ δ : ℝ) (b j : ℕ) :=
  Fibres Bool Z (radix c ρ δ) b (radix c ρ δ * (j+1))

theorem basis_charge (Z : Type) [Finite Z] (c ρ δ : ℝ) (b j : ℕ) :
    log (Nat.card (FibreCount Z c ρ δ b j)) ≤
      log (Nat.card (Rest Z j)) + basisCost Z c ρ δ b := by
  refine Decode.fibre_log _ _ _ _ ?_
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem row_rate (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hd : 0 < δ)
    (hj : j = ⌊ρ*T⌋₊ / 2)
    (i : σ) (hi : δ ≤ m * v i) (r : Decode.Row (Decode.sets hv Γ g c T)) :
    r.2.val i < radix c ρ δ * (m*(j+1)) :=
  plan.exponent_lt hΓ hv hd hj r.2.property i hi

theorem other_rate (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hd : 0 < δ)
    (hj : j = ⌊ρ*T⌋₊ / 2)
    (e : Z ↪ σ) (he : ∀ z, δ ≤ v (e z))
    (r : Decode.Row (Decode.sets hv Γ g c T)) (z : Z) :
    r.2.val (e z) < radix c ρ δ * (j+1) := by
  simpa using row_rate (m:=1) plan hΓ hv hd hj (e z) (by simpa using he z) r

end Consecutive.Label
end
end
end FileLabelRates

-- Runs.LabelPanels
section FileLabelPanels
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.IntegerProxy OAI.NumberTheory.ABC.Witt

variable {σ Z K N : Type} {P : ProbeParameters} [Field K]
  {m n : ℕ} {v : σ → ℝ} {x : N → σ → K}

structure Pair.Panel (p : Pair σ Z) (x : N → σ → K) (m n : ℕ) : Prop where
  support : ∃ d f : Finset K, (∀ t, x t p.i ∈ d) ∧ (∀ t, x t p.j ∈ f) ∧
    d.card ≤ m ∧ f.card ≤ n
  inj : Function.Injective (fun t => (x t p.i,x t p.j))

structure Axis.Panel (p : Axis σ Z) (x : N → σ → K) (m : ℕ) : Prop where
  support : ∃ d : Finset K, (∀ t, x t p.i ∈ d) ∧ d.card ≤ m
  inj : Function.Injective (fun t => x t p.i)

omit [Field K] in
lemma Axis.Panel.of_inj [Fintype N] {p : Axis σ Z}
    (h : Function.Injective (fun t => x t p.i)) :
    p.Panel x (Fintype.card N) :=
  ⟨⟨Finset.univ.image (fun t => x t p.i),
      fun t => Finset.mem_image_of_mem _ (Finset.mem_univ t),
      Finset.card_image_le.trans_eq Finset.card_univ⟩,h⟩

lemma Axis.Panel.separated {p : Axis σ Z} (h : p.Panel x m)
    (hv : ∀ i, 0 < v i) : Decode.Separated x v (m*v p.i) := by
  obtain ⟨d,hd,hm⟩ := h.support
  have hx := Decode.separated_grid (x := x) (v := v)
    (fun _ : Unit => X p.i) (fun _ => d) (fun _ => v p.i) (fun _ => (hv _).le)
    (fun _ => Deg.X le_rfl) (fun _ t => by simpa using hd t)
    (fun t u he => h.inj (by simpa using congrFun he ()))
  apply hx.mono
  simp only [Fintype.sum_unique]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hv _).le

lemma Pair.Panel.separated {p : Pair σ Z} (h : p.Panel x m n)
    (hv : ∀ i, 0 < v i) : Decode.Separated x v (m*v p.i + n*v p.j) := by
  obtain ⟨d,f,hd,hf,hm,hn⟩ := h.support
  let z (b : Bool) := if b then p.i else p.j
  let s (b : Bool) := if b then d else f
  have hx := Decode.separated_grid (x := x) (v := v)
    (fun b => X (z b)) s (fun b => v (z b)) (fun _ => (hv _).le)
    (fun _ => Deg.X le_rfl) (fun b t => by
      cases b <;> simp [s,z,hf,hd]) (fun t u he => h.inj
        (Prod.ext (by simpa [z] using congrFun he true) (by simpa [z] using congrFun he false)))
  apply hx.mono
  simp only [Fintype.sum_bool,s,z,Bool.false_eq_true,ite_false,ite_true]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hv _).le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hv _).le)

omit [Field K] in
lemma Pair.Panel.of_grid {p : Pair σ Z}
    (a : N → Fin m) (b : N → Fin n) (u : Fin m → K) (w : Fin n → K)
    (hinj : Function.Injective (fun t => (a t,b t)))
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hi : ∀ t, x t p.i = u (a t)) (hj : ∀ t, x t p.j = w (b t)) :
    p.Panel x m n := by
  refine ⟨⟨Finset.univ.image u, Finset.univ.image w, ?_, ?_,
    Finset.card_image_le.trans_eq (by simp),Finset.card_image_le.trans_eq (by simp)⟩,?_⟩
  · intro t
    rw [hi]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro t
    rw [hj]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro t s he
    simp only [hi,hj,Prod.mk.injEq,hu.eq_iff,hw.eq_iff] at he
    exact hinj (Prod.ext he.1 he.2)

lemma Pair.Panel.translated {p : Pair σ Z} [CharZero K] (X Y : K)
    (a : N → Fin m) (b : N → Fin n)
    (hinj : Function.Injective (fun t => (a t,b t)))
    (hi : ∀ t, x t p.i = X + (a t).val) (hj : ∀ t, x t p.j = Y + (b t).val) :
    p.Panel x m n := by
  apply of_grid a b (fun z => X + z.val) (fun z => Y + z.val) hinj _ _ hi hj
  all_goals exact fun _ _ he => Fin.ext (Nat.cast_injective (add_left_cancel he))

end Consecutive.Label
end
end
end FileLabelPanels

-- Runs.LabelWeighted
section FileLabelWeighted
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ Z : Type} {P : ProbeParameters}
  [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] [Fintype Z]
  [DecidableEq P.Target] {j k T m n B N : ℕ}
  {M : MvPolynomial σ K} {x : P.I → P.Target → σ → K}
  {v : σ → ℝ} {Γ g c β ρ δ : ℝ}

theorem Pair.supply (p : Pair σ Z)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (hy : δ ≤ n * v p.j)
    (he : ∀ z, δ ≤ v (p.e z)) (hb : m * v p.i + n * v p.j ≤ β)
    (hx : ∀ i, p.Panel (x i) m n)
    {W : Tags P (Mon σ k) (Box (m*(j+1)) (n*(j+1))) (𝓞 K)}
    {S : Rows P (Decode.Row (Decode.sets hv Γ g c T)) (Mon σ k) (𝓞 K)}
    (hC : Coupled W S j x (grid (X p.i) (X p.j)) (Decode.sets hv Γ g c T)
      (Decode.multiplier M T k) 1) :
    ∃ Q : Supply (Fin (nPair m n j)) (FibreCount Z c ρ δ (radix c ρ δ) j)
      (Box (m*(j+1)) (n*(j+1))) (Decode.Row (Decode.sets hv Γ g c T)) K,
      Accept W S Q (Fin (side j * side j)) (Rest Z j) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hy)
  have hk : j = ⌊ρ*T⌋₊ / 2 := by rw [hj, hK]
  have hle : j ≤ k := by omega
  refine p.accept (by positivity) (by positivity) hC ?_
    (fun i => (hx i).inj) (fun i => ((hx i).separated hv).mono hb) hv'
    (covers_short plan hv hT hK hle)
    (row_rate plan hΓ hv hd hk _ hi) (row_rate plan hΓ hv hd hk _ hy)
    (other_rate plan hΓ hv hd hk p.e he) hle
  intro i
  obtain ⟨d,f,h₁,h₂,hd',hf⟩ := (hx i).support
  exact ⟨d,f,h₁,h₂,Nat.mul_le_mul_right _ hd',Nat.mul_le_mul_right _ hf⟩

theorem Axis.supply (p : Axis σ Z)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (he : ∀ z, δ ≤ v (p.e z))
    (hb : m * v p.i ≤ β) (hx : ∀ i, p.Panel (x i) m)
    (hB : 0 < B) (hL : m*(j+1) ≤ N*T)
    (hm : ∀ t, ∀ e ∈ Decode.sets hv Γ g c T t, e p.i < N*T)
    {W : Tags P (Mon σ k) (Fin (m*(j+1))) (𝓞 K)}
    {S : Rows P (Decode.Row (Decode.sets hv Γ g c T)) (Mon σ k) (𝓞 K)}
    (hC : Coupled W S j x (Rank.FibrePair.vec K p.i B T (m*(j+1)))
      (Decode.sets hv Γ g c T) (Decode.multiplier M T k)
      (Fibre.rowChange K p.i B N T k (Decode.sets hv Γ g c T))) :
    ∃ Q : Supply (Fin (3*(m*(j+1)))) (FibreCount Z c ρ δ 1 j)
      (Fin (m*(j+1))) (Decode.Row (Decode.sets hv Γ g c T)) K,
      Accept W S Q (Fin (singleSide j)) (Rest Z j) := by
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hT' : 0 < T := Nat.pos_of_ne_zero (fun h => by norm_num [h] at hT)
  have hk : j = ⌊ρ*T⌋₊ / 2 := by rw [hj, hK]
  have hle : j ≤ k := by omega
  refine p.accept (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
    hT' hL (by positivity) hC ?_ (fun i => (hx i).inj)
    (fun i => ((hx i).separated hv).mono hb) hv'
    (covers_short plan hv hT hK hle) hm (row_rate plan hΓ hv hd hk _ hi)
    (other_rate plan hΓ hv hd hk p.e he) hle
  intro i
  obtain ⟨d,h₁,hd'⟩ := (hx i).support
  exact ⟨d,h₁,Nat.mul_le_mul_right _ hd'⟩

end Consecutive.Label
end
end
end FileLabelWeighted

-- Runs.LabelSizes
section FileLabelSizes
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open OAI.NumberTheory.Transcendence.PolyAction Filter

variable {σ : Type} [Fintype σ] {Γ g c b ρ : ℝ} {v : σ → ℝ} {k T : ℕ}

def rowFactor (v : σ → ℝ) (c ρ : ℝ) : ℕ :=
  2 * ∏ i, radix c ρ (v i)

theorem orders_le (plan : Decode.Plan Γ g c b ρ) (hT : 2 ≤ T) :
    ⌊ρ*T⌋₊ + 1 ≤ T^2 := by
  have hs : ⌊ρ*T⌋₊ ≤ T := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [plan.rho_le])
  nlinarith

theorem order_size (σ : Type) [Fintype σ] (h : k+1 ≤ T^2) :
    Nat.card (Mon σ k) ≤ T^(2 * Fintype.card σ) := by
  rw [Nat.card_eq_fintype_card, pow_mul]
  exact (Mon.card_le σ k).trans (Nat.pow_le_pow_left h _)

theorem row_size (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c) (hv : ∀ i, 0 < v i)
    (hT : 2 ≤ T) (hf : rowFactor v c ρ ≤ T) :
    Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2 * Fintype.card σ + 1) := by
  have hd := plan.dimension hΓ hv (a := fun i => radix c ρ (v i))
    (fun i => (div_le_iff₀ (hv i)).mp (Nat.le_ceil _)) T
  have hsize := order_size σ (k := ⌊ρ*T⌋₊/2) (T := T)
    ((Nat.add_le_add_right (Nat.div_le_self _ 2) 1).trans (orders_le plan hT))
  rw [Nat.card_eq_fintype_card] at hsize ⊢
  rw [pow_succ']
  exact hd.trans (Nat.mul_le_mul hf hsize)

theorem pair_size (m n : ℕ) (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) :
    ∀ᶠ T : ℕ in atTop,
      Nat.card (Mon σ ⌊ρ*T⌋₊) ≤ T^(2*Fintype.card σ) ∧
      Nat.card (Box (m*(⌊ρ*T⌋₊/2+1)) (n*(⌊ρ*T⌋₊/2+1))) ≤ T^6 ∧
      Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m, eventually_ge_atTop n,
    eventually_ge_atTop (rowFactor v c ρ)] with T hT hm hn hf
  have h := orders_le plan hT
  refine ⟨order_size σ h,?_,row_size plan hΓ hv hT hf⟩
  have hj : ⌊ρ*T⌋₊/2 + 1 ≤ T^2 := (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans h
  rw [Box,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hm hj) (Nat.mul_le_mul hn hj)).trans_eq (by ring)

theorem axis_size (m : ℕ) (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) :
    ∀ᶠ T : ℕ in atTop,
      Nat.card (Mon σ ⌊ρ*T⌋₊) ≤ T^(2*Fintype.card σ) ∧
      Nat.card (Fin (m*(⌊ρ*T⌋₊/2+1))) ≤ T^3 ∧
      Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m,
    eventually_ge_atTop (rowFactor v c ρ)] with T hT hm hf
  have h := orders_le plan hT
  refine ⟨order_size σ h,?_,row_size plan hΓ hv hT hf⟩
  have hj : ⌊ρ*T⌋₊/2 + 1 ≤ T^2 := (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans h
  rw [Nat.card_fin]
  exact (Nat.mul_le_mul hm hj).trans_eq (by ring)

end Consecutive.Label
end
end
end FileLabelSizes
