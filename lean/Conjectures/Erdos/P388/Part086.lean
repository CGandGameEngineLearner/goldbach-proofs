import Conjectures.Erdos.P388.Part063
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part081
import Conjectures.Erdos.P388.Part083
import Conjectures.Erdos.P388.Part084
import Conjectures.Erdos.P388.Part085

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

-- Runs.ProjFrame
section FileProjFrame
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

def multiplierCap (P : Plan U γ) : ℝ :=
  movingCap P.A P.e P.C₀ P.W₀ P.δ U P.G P.R

abbrev axisWeights (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  weights (P.Digits x k y l M ω) (axisCost x y M) ω

def price (P : Plan U γ) (x k y l : ℕ) (M : ℝ) :=
  P.Δ x k y l M + P.τ x k y l M

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

lemma f_degree :
    Deg (P.axisWeights x k y l M ω) (P.price x k y l M + P.g) (P.f x k y l M ω) :=
  h.admissible.degree

lemma f_degree_cap :
    Deg (P.axisWeights x k y l M ω) P.multiplierCap (P.f x k y l M ω) :=
  h.f_degree.mono (h.admissible.gamma_le_cap P.C₀)

lemma shared_ne : P.shared x k y l ≠ 0 := by
  exact (h.targets 0 (fun i => by simp)).2.1

lemma shared_gain :
    (P.price x k y l M - P.g)*M ≤ log (P.shared x k y l) :=
  (h.targets 0 (fun i => by simp)).2.2.2.2

lemma norm_bound (hle : 2*P.e+P.N ≤ max k l) :
    let D := (↑(max k l) : ℝ)
    let C := 2 * Direction.cap P.e * (P.N : ℝ)
    ‖P.f x k y l M ω‖ ≤ exp (P.b * log (P.lenCap ω) + C * (D * log D)) := by
  refine (mZero_exp _ P.supply.cap (P.len_pos _ _ _ _) hle).trans ?_
  have he := log_le_log (Nat.cast_pos.mpr (P.len_pos (dNorm x k y l M)
    (P.τ x k y l M) ω divSlot)) (Nat.cast_le.mpr (h.len_bound divSlot))
  gcongr

end Frame

section Asymptotic
variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {ε : ℝ}

theorem leading_eventually (P : Plan U γ) (hs : PairShape x k y l M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(P.table (k n) (l n)).t‖ ≤ exp (ε * M n) := by
  let len : Entry Unit → ℕ := fun _ => 1
  have hi : Function.Injective (HighLabels.axis (len:=len)) := fun _ _ h => Sum.inl.inj h
  filter_upwards [mZero_small hs P.N 0 len P.supply.cap (by exact Nat.zero_lt_one) hε] with n hn
  rw [mZero, pow_zero, one_mul, norm_rename hi] at hn
  exact hn

theorem multiplier_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    (ω : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ‖P.f (x n) (k n) (y n) (l n) (M n) ω‖ ≤ exp (ε * M n) := by
  let C : ℝ := 2 * Direction.cap P.e * P.N
  have hC : 0 ≤ C := by unfold C; positivity
  let d := (P.b:ℝ) * log (P.lenCap ω)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (Nat.one_le_cast.mpr (HighLabels.length_pos ..)))
  filter_upwards [hs.max_tendsto.eventually (eventually_ge_atTop (2*P.e+P.N)),
    hs.small_const d (ε/2) (by positivity), hs.small (ε/2/(C+1)) (by positivity)]
    with n hn hd' hs'
  intro E h
  refine (h.norm_bound hn).trans (exp_le_exp.mpr ?_)
  have h1 : 1 ≤ (↑(max (k n) (l n)) : ℝ) :=
    Nat.one_le_cast.mpr (h.kpos.trans_le (le_max_left ..))
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  rw [mul_one, mul_comm] at h2
  rw [div_mul_eq_mul_div] at hs'
  have h3 := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hs'
  have h4 := mul_nonneg (zero_le_one.trans h1) (log_nonneg h1)
  change d + C * _ ≤ _
  linarith only [h2, hd', h3, h4]

end Asymptotic

end Consecutive.Elim.Plan
end
end
end FileProjFrame

-- Runs.ProjDecode
section FileProjDecode
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open OAI.NumberTheory.Transcendence.PolyAction

variable {Λ K : Type} [Field K] {p m b T j : ℕ} [Fact p.Prime] [CharP K p]
  {A k l N C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}

omit [Fact p.Prime] [CharP K p] in
theorem probe_map {σ : Type} (I : Bool → Finset (σ →₀ ℕ))
    (q : MvPolynomial σ ℤ) (z : σ → ℤ) (a : Bool) :
    (probe j I (factor q T j) z a).map (Int.castRingHom K) =
      probe j I (Decode.multiplier (liftPoly K q) T j) (fun i => (z i : K)) a := by
  let φ := Int.castRingHom K
  have he : φ ∘ z = (fun i => (z i : K)) := rfl
  have hf : MvPolynomial.map φ (factor q T j a) = Decode.multiplier (liftPoly K q) T j a := by
    cases a <;> simp [factor, Decode.multiplier, liftPoly, φ]
  ext t d
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map_apply, map_translate, map_mul, MvPolynomial.map_monomial, map_one]
    change coeff _ (translate (φ ∘ z) (MvPolynomial.map φ _ * _)) = _
    rw [he, hf]
  · exact map_zero _

theorem center_witt {ι : Type} {len : Entry ι → ℕ} (z : Col len → ℤ) :
    center (witt p m K z) = fun i => (z i : K) := by
  funext i
  exact congrFun (base_witt (m:=m) (p:=p) (K:=K) z) i

theorem probe_witt (I : Bool → Finset (Col len →₀ ℕ))
    (q : MvPolynomial (Col len) ℤ) (z : Col len → ℤ) (a : Bool) :
    (probe j I (factor q T j) z a).map (Int.castRingHom K) =
      probe j I (Decode.multiplier (liftPoly K q) T j) (center (witt p m K z)) a := by
  rw [center_witt, probe_map]

variable [Fintype Λ] [DecidableEq Λ] {S : Set (Col len → ℤ)} {x : Λ → Col len → ℤ}

theorem Admissible.q_degree (ha :
    Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) :
    Deg (weights len c ω) (movingCap A e C₀ W₀ δ U G R)
      (liftPoly K (mZero len b (movingLeading e k l N))) :=
  (ha.degree.mono (ha.gamma_le_cap C₀)).map _

variable {ρ b₀ : ℝ}

def Γ (Δ : ℝ) (e k l N : ℕ) (c : Bool → ℝ) :=
  Δ + movingLeadingCost e k l N (c false) (c true)

theorem Supply.decoder [Fintype K] [PerfectRing K p] {ι : Type}
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (z : ι → Col len → ℤ) (target : Λ → ι) (hz : ∀ i, z i ∈ S)
    (hc : IntegerCenters k l b B B' e N len S (z ∘ target))
    (hk : 20*k < p) (hl : 20*l < p) (he : e < p)
    (hchar : charThreshold e k l ≤ p) (hcard : Fintype.card Λ < Fintype.card K)
    (hp : ∀ a, (eval (z (target a)) (mZero len b (movingLeading e k l N))).natAbs < p)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊)
    (hsep : Separated (fun a => center (witt p m K (z (target a)))) (weights len c ω) b₀) :
    let H := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H T
    let q := mZero len b (movingLeading e k l N)
    SimCert (fun i => witt p m K (z i))
      (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom K))
      false target ((H+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨_,_,_,F,G',hfg⟩ := sp.realize ha hc hk hl he hchar hcard hp
  let H := movingCap A e C₀ W₀ δ U G R
  let I := sets hw (Γ Δ e k l N c) g H T
  let q := mZero len b (movingLeading e k l N)
  let y := fun i => witt p m K (z i)
  have h' := from_pair (z:=y) (target:=target) pl hw hw' hT hsize hj
    (ha.q_degree (K:=K) (C₀:=C₀))
    (fun i => Set.mem_image_of_mem (witt p m K) (hz i)) hfg hsep
  have heq : (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom K)) =
      (fun i => probe j I (Decode.multiplier (liftPoly K q) T j) (center (y i))) :=
    funext fun i => funext fun a => probe_witt _ _ _ _
  dsimp only
  rw [heq]
  exact h'

end Consecutive.HighLabels
end
end
end FileProjDecode

-- Runs.ProjEventually
section FileProjEventually
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open OAI.NumberTheory.Transcendence.PolyAction Filter

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ : ℝ}
  {X h : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}

theorem Supply.eventually_decode
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ)
    (hd : 0 < d) (ht : ∀ t, eval (node X u t) (movingLeading e k l N) ≠ 0)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (hu : Function.Injective u) (hb : ∀ t i, |u t i| ≤ (h i : ℤ))
    (hs : spanCost (weights len c ω) axis (boxes X h) ≤ b₀)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊) :
    let H := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H T
    let q := mZero len b (movingLeading e k l N)
    let z := points (grid L J k l b B B' (movingLeading e k l N)) x S s
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      SimCert (fun i => witt p m (ZMod p) (z i))
        (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom (ZMod p)))
        false (Prod.mk none) ((H+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  intro H I q z
  have hp : ∀ᶠ p : ℕ in atTop, ∀ a, (eval (x a) q).natAbs < p :=
    eventually_all.mpr (fun _ => eventually_gt_atTop _)
  have hh : ∀ᶠ p : ℕ in atTop, ∀ i, 2*h i < p :=
    eventually_all.mpr (fun _ => eventually_gt_atTop _)
  filter_upwards [hp, hh, eventually_gt_atTop (20*k), eventually_gt_atTop (20*l),
    eventually_gt_atTop e, eventually_ge_atTop (charThreshold e k l),
    eventually_gt_atTop (Fintype.card Λ)] with p hp hh hk hl he hchar hcard
  intro _
  have hcard' : Fintype.card Λ < Fintype.card (ZMod p) := by rw [ZMod.card]; exact hcard
  have hsep := F.separated hu hb hw hs hh m
  exact sp.decoder ha z (Prod.mk none) (fun i => points_mem i) (F.centers S s hd ht)
    hk hl he hchar hcard' hp hw hw' pl hT hsize hj hsep

end Consecutive.HighLabels
end
end
end FileProjEventually

-- Runs.ElimCard
section FileElimCard
section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels

variable {U γ M ω E : ℝ} {x k y l : ℕ} (P : Plan U γ)

def colCap (ω : ℝ) : ℕ := 3 + Fintype.card (Entry (Index P.L P.J)) * P.lenCap ω

def colCost : ℝ := 3 + Fintype.card (Entry (Index P.L P.J)) * P.R

lemma colCap_weight (hω : 0 < ω) (hw : ω ≤ 1) : P.colCap ω * ω ≤ P.colCost := by
  have h : P.lenCap ω * ω ≤ P.R :=
    (length_cost hω P.R₀_nonneg).2.le.trans (by unfold R; linarith)
  rw [colCap,colCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

namespace Frame
variable {P} (h : Frame P x k y l M ω E)
include h

lemma Γ_lower : 8*P.g ≤ P.Δ x k y l M + P.τ x k y l M := by
  have h₁ : γ ≤ P.b * dNorm x k y l M :=
    h.div_low.trans (le_mul_of_one_le_left h.d_nonneg (Nat.one_le_cast.mpr P.b_pos))
  exact (show 8*P.g ≤ γ by linarith only [P.saving,P.scale]).trans
    (h₁.trans (le_add_of_nonneg_right h.τ_nonneg))

lemma col_count : Fintype.card (Col (P.Digits x k y l M ω)) ≤ P.colCap ω := by
  rw [card_col,colCap]
  apply Nat.add_le_add_left
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.len_bound i)
  simpa using ht

lemma col_cost : Fintype.card (Col (P.Digits x k y l M ω)) * ω ≤ P.colCost :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.col_count) h.digits.le).trans
    (P.colCap_weight h.digits h.width_cost.2.2)

end Frame
end Consecutive.Elim.Plan
end
end
end FileElimCard

-- Runs.ElimDetector
section FileElimDetector
section
namespace Consecutive.Final.PairShape
open Real Filter Elim

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ}

theorem detector (h : PairShape x k y l M) (hnc : NoCancellation x y)
    (hγ : 0 < γ) (hbig : BigGCD x k y l M γ) :
    ∃ (U : ℝ) (P : Plan U γ), ∀ ω : ℝ, 0 < ω → ω ≤ P.precision →
      ∀ ε : ℝ, 0 < ε → ∀ E : ℕ → ℝ, (∀ᶠ n in atTop, ε*M n ≤ E n ∧ E n ≤ M n) →
        ∀ᶠ n in atTop,
          Plan.Frame P (x n) (k n) (y n) (l n) (M n) ω (E n) ∧
          ∃ z, P.Labels (x n) (k n) (y n) (l n) (M n) ω z := by
  obtain ⟨U,hU,hsize⟩ := h.size
  obtain ⟨P⟩ := Plan.exists_plan hU hγ
  refine ⟨U,P,?_⟩
  intro ω hω hω' ε hε E hE
  filter_upwards [h.eventual_frame hnc hbig P hsize hω hω' hε hE] with n hn
  exact ⟨hn,hn.exists_labels⟩

end Consecutive.Final.PairShape
end
end FileElimDetector
