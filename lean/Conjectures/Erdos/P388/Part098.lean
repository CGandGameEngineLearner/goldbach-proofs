import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part080
import Conjectures.Erdos.P388.Part088
import Conjectures.Erdos.P388.Part096
import Conjectures.Erdos.P388.Part097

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

-- Runs.DetectSetup
section FileDetectSetup
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

variable {L J : ℕ}

structure FixedSetup (P : Params) (m A C₀ W₀ N : ℕ) (len : Entry L J → ℕ)
    (wx wy ω Δ g rs qs R : ℝ) : Prop where
  packets : FixedParameters P.l m A P.b C₀ W₀ P.m
  adm : Admissible P
  large : 51 ≤ P.k
  degree : P.m ≤ P.k
  leading : (P.m+1)*(P.k*P.m)+P.k ≤ P.n
  tableX : P.n+P.k+P.m*(P.k*P.m)+P.k*P.m < (L+1)*P.Bx
  tableθ : (P.m+P.m)*(len .Y-1) < (J+1)*P.Bθ
  rem : ∀ i, len (.rem i) * ω ≤ rs
  quot : ∀ i, len (.quo i) * ω ≤ qs
  budget : FixedBudget A P.b P.k P.l P.n N P.m m W₀ P.Bx P.Bθ
    (rawWeight len wx ω) wx ω wy ω Δ g rs qs R

def primeFloor (P : Params) (L card : ℕ) :=
  20*P.k + P.l + P.k*P.m + (P.x+P.k+P.n) + P.y + P.B₀ + L*P.Bx + card

def fixedΓ (P : Params) (wx wy Δ : ℝ) := Δ+(P.n*wx+P.m*wy)
def fixedC (P : Params) (A C₀ W₀ N : ℕ) (R : ℝ) :=
  fixedCap A P.b P.l N P.m C₀ W₀ R

def ordinaryMultiplier (K : Type) [Field K] (P : Params) (len : Entry L J → ℕ) :=
  Fibre.multiplier K (.x : Slot len) P.B₀ P.n P.b P.m (digitPoly len .D) (digitPoly len .Y)

namespace FixedSetup

variable {P : Params} {m A C₀ W₀ N : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem x_pos : 0 < wx := by
  have hx := h.budget.xlower
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith [h.budget.saving]) hx)
    (Nat.cast_nonneg _)

theorem ω_pos : 0 < ω := h.x_pos.trans_le h.budget.xsmall

theorem ω_le : ω ≤ 1 := by
  have hd : 1 ≤ 6*((denExp m W₀ : ℝ) + P.b + P.m + 1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (denExp m W₀),
      Nat.cast_nonneg (α:=ℝ) P.b, Nat.cast_nonneg (α:=ℝ) P.m]
  linarith [mul_le_mul_of_nonneg_right hd h.ω_pos.le, h.budget.precision, h.budget.small]

theorem slot_pos (i : Slot len) : 0 < slotWeight len wx ω i := by
  cases i <;> first | exact h.x_pos | exact h.ω_pos

theorem slot_le (i : Slot len) : slotWeight len wx ω i ≤ 1 := by
  cases i <;> first | exact h.budget.xsmall.trans h.ω_le | exact h.ω_le

theorem cost_le : fixedΓ P wx wy Δ + g ≤ fixedC P A C₀ W₀ N R := by
  have hr := h.budget.rangeNonneg
  have hu : 0 ≤ 2*A + 42*W₀ + 2*W₀*P.l + 3*W₀*R + 1 := by positivity
  have hv := h.budget.gamma
  unfold fixedΓ fixedC fixedCap cap
  linarith only [hu,hv,h.budget.small,hr, Nat.cast_nonneg (α:=ℝ) P.m,
    Nat.cast_nonneg (α:=ℝ) C₀, Nat.cast_nonneg (α:=ℝ) W₀]

theorem gamma_low : 0 ≤ fixedΓ P wx wy Δ - 8*g := by
  have hy := h.budget.ylower
  have hy' : 0 ≤ wy := by linarith [h.budget.saving]
  have hA : (100 : ℝ) ≤ A := by exact_mod_cast h.budget.size
  unfold fixedΓ
  linarith only [hA,h.budget.dlower,h.budget.small,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.n) h.x_pos.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.m) hy']

end FixedSetup

end Consecutive.Detect
end
end
end FileDetectSetup

-- Runs.DetectLabels
section FileDetectLabels
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

variable {Λ ι K : Type} [Field K] [Fintype K] [Fintype Λ]
  {p m A C₀ W₀ N L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {P : Params} {len : Entry L J → ℕ} {wx wy ω Δ g rs qs R : ℝ}
  {δ : Λ → ℤ} {T : Λ → Slot len → ℤ}
  {z : ι → Slot len → W p (m+1) K} {target : Λ → ι}

structure Labels (P : Params) (z : ι → Slot len → W p (m+1) K) : Prop where
  unit : ∀ i, W.base (z i .unit) ≠ 0
  eqs : ∀ i, Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (z i)

omit [Fintype Λ] [Fintype K] [PerfectRing K p] in
theorem target_labels (hP : Admissible P) (hT : ∀ a, Target P (δ a) (T a))
    (hδ : ∀ a, |δ a| ≤ P.k) (hp : 4*P.k+1 < p) :
    Labels P (fun a => castLabel p m K (T a)) :=
  ⟨fun a => castLabel_unit (hT a) hp, fun a => castLabel_encoded (hT a) hP (hδ a)⟩

omit [Fintype Λ] [Fintype K] [PerfectRing K p] [CharP K p] in
theorem Labels.join {z' : Λ → Slot len → W p (m+1) K}
    (h : Labels P z') (h' : Labels P z) : Labels P (Sum.elim z' z) := by
  constructor
  · rintro (i|j)
    · exact h.unit i
    · exact h'.unit j
  · rintro (i|j)
    · exact h.eqs i
    · exact h'.eqs j

theorem FixedSetup.pair (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (hT : ∀ a, Target P (δ a) (T a)) (hδ : ∀ a, |δ a| ≤ P.k)
    (hp : primeFloor P L (Fintype.card Λ) < p)
    (hz : ∀ a, z (target a) = castLabel p m K (T a))
    (hc : Labels P z) :
    let v := slotWeight len wx ω
    let Γ := fixedΓ P wx wy Δ
    let c := fixedC P A C₀ W₀ N R
    let q := ordinaryMultiplier K P len
    Deg v c q ∧
      ∃ F G, Pair v (Set.range z) (z ∘ target) q (Γ-8*g) c c c F G := by
  unfold primeFloor at hp
  have hpK : Fintype.card Λ < Fintype.card K := by
    have hle := Fintype.card_le_of_injective _ (cast_fin_injective (K:=K) (le_refl p))
    rw [Fintype.card_fin] at hle
    omega
  have htar (i : Λ) :
      decode ((z ∘ target) i) = WittGrid.target p m K P.x P.y P.k P.l P.b₀ P.B₀ (δ i) := by
    rw [Function.comp_apply,hz]
    exact castLabel_decode (hT i)
  have hu (u) (hu : u ∈ Set.range z) : W.base (u .unit) ≠ 0 := by
    obtain ⟨i,rfl⟩ := hu
    exact hc.unit i
  have he (u) (hu : u ∈ Set.range z) :
      Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ u := by
    obtain ⟨i,rfl⟩ := hu
    exact hc.eqs i
  have hdet := h.packets.pair h.large h.degree h.leading h.adm.large h.adm.y h.adm.clearing
    (by omega : 20*P.k < p) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega : L*P.Bx < p) h.tableX h.tableθ h.x_pos.le h.ω_pos.le h.rem h.quot hpK
    (fun i => abs_le.mp (hδ i)) htar (fun i => Set.mem_range_self (target i)) hu he
  obtain ⟨_,_,hd,hb⟩ := h.budget.output (C:=C₀) hdet
  unfold ordinaryMultiplier
  rw [← fixedFactor_mul]
  exact ⟨hd.mono h.cost_le,hb⟩

end Consecutive.Detect
end
end
end FileDetectLabels

-- Runs.DetectDecode
section FileDetectDecode
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final
open OAI.NumberTheory.ABC.Split (center)

variable {Λ ι K : Type} [Field K] [Fintype K] [Fintype Λ]
  {p m A C₀ W₀ N L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {P : Params} {len : Entry L J → ℕ} {wx wy ω Δ g rs qs R : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {z : ι → Slot len → W p (m+1) K} {target : Λ → ι}
  {sep ρ : ℝ} {T J₀ U : ℕ}

namespace FixedSetup

variable (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem row_lt
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx)
    (hT : 0 < T) (a : Bool) {i : Slot len →₀ ℕ}
    (hi : i ∈ Decode.sets h.slot_pos (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) T a) :
    i .x < U*T := by
  have hΓ := (le_add_of_nonneg_right h.budget.saving.le).trans h.cost_le
  have hw := (nsmul_le_weight (fun j => (h.slot_pos j).le) i Slot.x).trans
    (((Decode.mem_rowset h.slot_pos).mp hi).trans (plan.budget_le hΓ T a))
  rw [nsmul_eq_mul] at hw
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply (mul_lt_mul_iff_left₀ h.x_pos).mp
  rw [mul_right_comm]
  exact hw.trans_lt (mul_lt_mul_of_pos_right hU (Nat.cast_pos.mpr hT))

theorem decoder [DecidableEq Λ]
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hp : primeFloor P L (Fintype.card Λ) < p)
    (hz : ∀ i, z (target i) = castLabel p m K (t i))
    (hc : Labels P z)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hUp : U < p)
    {μ : ι → W p (m+1) K} (hμ : ∀ i, W.base (μ i) ≠ 0) (hone : ∀ i, μ (target i) = 1) :
    let Γ := fixedΓ P wx wy Δ
    let c := fixedC P A C₀ W₀ N R
    Decode.SimCert (fun i => Decode.lift (μ i) (z i))
      (fun i => Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (Decode.sets h.slot_pos Γ g c T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (center (z i)))
      false target ((((m:ℝ)+3)*(c+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨hd,F,G,hpair⟩ := h.pair ht hδ hp hz hc
  have hT' : 0 < T := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  unfold primeFloor at hp
  have hsep' : Decode.Separated (fun i => center (z (target i))) (slotWeight len wx ω) sep := by
    simp_rw [hz]
    exact (separated_target m wx ω h.x_pos.le h.adm ht hδ hinj (by omega : P.x+P.k < p)).mono hsep
  have hB : (P.B₀:K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial h.adm.clearing le_rfl)
    (by omega : P.B₀ < p)
  exact Decode.fixed_from_pair plan h.slot_pos h.slot_le hT hf hj hd
    (Set.mem_range_self) hpair hsep' hμ hone hB (factorial_nonzero K hUp)
    (fun a _ hi => h.row_lt plan hU hT' a hi)

end FixedSetup

end Consecutive.Detect
end
end
end FileDetectDecode

-- Runs.DetectReduction
section FileDetectReduction
section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize

variable {R ι : Type} [CommRing R]

theorem eventually_nonzero [IsDomain R] {u : R} (hu : u ≠ 0) (ha : IsAlgebraic ℤ u) :
    ∀ᶠ p : ℕ in atTop, ∀ {K : Type} [CommRing K] [CharP K p] (φ : R →+* K), φ u ≠ 0 := by
  obtain ⟨a,ha,hd⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hu)
  filter_upwards [eventually_gt_atTop a.natAbs] with p hp K _ _ φ h
  have hzero := map_dvd φ hd
  rw [h,zero_dvd_iff,algebraMap_int_eq, Int.coe_castRingHom] at hzero
  change φ (a:R) = 0 at hzero
  rw [map_intCast, CharP.intCast_eq_zero_iff K p] at hzero
  have hh : p ∣ a.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzero)
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hh)

theorem eventually_base_nonzero [IsDomain R] [Algebra.IsIntegral ℤ R] [Finite ι]
    (m : ℕ) {u : ι → R} (hu : ∀ i, u i ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p (m+1) (ZMod p)),
      ∀ i, W.base (φ (u i)) ≠ 0 := by
  have h := Filter.eventually_all.mpr fun i =>
    eventually_nonzero (hu i) (Algebra.IsIntegral.isIntegral _).isAlgebraic
  filter_upwards [h] with p hp _ φ i
  exact hp i (W.base.comp φ)

variable {P : Params} {L J : ℕ} {len : Entry L J → ℕ}

structure IntegralLabels (P : Params) (z : ι → Slot len → R) : Prop where
  unit : ∀ i, z i .unit ≠ 0
  eqs : ∀ i, Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (z i)

theorem IntegralLabels.eventually_labels [IsDomain R] [Algebra.IsIntegral ℤ R] [Finite ι]
    {z : ι → Slot len → R} (h : IntegralLabels P z) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p (m+1) (ZMod p)),
      Labels P (fun i => φ ∘ z i) := by
  filter_upwards [eventually_base_nonzero m (u:=fun i => z i .unit) h.unit] with p hp _ φ
  exact ⟨hp φ, fun i => (h.eqs i).map φ⟩

theorem integral_targets [CharZero R] {δ : ι → ℤ} {t : ι → Slot len → ℤ}
    (hP : Admissible P) (ht : ∀ i, Target P (δ i) (t i)) (hu : ∀ i, |δ i| ≤ P.k) :
    IntegralLabels P (fun i => Int.castRingHom R ∘ t i) := by
  refine ⟨fun i => ?_, fun i => ((ht i).encoded hP (hu i)).map (Int.castRingHom R)⟩
  exact Int.cast_ne_zero.mpr (ht i).unit_pos.ne'

theorem IntegralLabels.join {Λ : Type}
    {z : ι → Slot len → R} {t : Λ → Slot len → R}
    (h : IntegralLabels P t) (h' : IntegralLabels P z) : IntegralLabels P (Sum.elim t z) := by
  constructor
  · rintro (i|j)
    · exact h.unit i
    · exact h'.unit j
  · rintro (i|j)
    · exact h.eqs i
    · exact h'.eqs j

end Consecutive.Detect
end
end
end FileDetectReduction

-- Runs.DetectIntegral
section FileDetectIntegral
section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

def homogeneous {σ R : Type} [CommRing R] (μ : R) (x : σ → R) : Option σ → R
  | none => μ
  | some i => μ * x i

variable {Λ ι K S : Type} [CommRing S] [Field K]
  {p m : ℕ} [Fact p.Prime]

theorem homogeneous_map {σ : Type} (φ : S →+* W p (m+1) (ZMod p)) (μ : S) (x : σ → S) :
    φ ∘ homogeneous μ x = Decode.lift (φ μ) (φ ∘ x) := by
  funext i
  cases i
  · rfl
  · exact map_mul φ _ _

namespace FixedSetup

variable {P : Params} {A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {target : Λ → ι} {x : ι → Slot len → S} {μ : ι → S}

def rows (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R) (T : ℕ) :=
  Decode.sets h.slot_pos (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) T

variable [Fintype Λ] [DecidableEq Λ] [CharZero K]

theorem reduced (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {f : S →+* K} (hf : Function.Injective f)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom S ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) S}
    (hr : ∀ i a, (r i a).map f = Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
      (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (f ∘ x i) a)
    (φ : S →+* W p (m+1) (ZMod p))
    (hp : primeFloor P L (Fintype.card Λ) < p) (hUp : U < p)
    (hunit : ∀ i, W.base (φ (x i .unit)) ≠ 0)
    (hμ : ∀ i, W.base (φ (μ i)) ≠ 0) :
    Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
      (fun i a => (r i a).map (W.base.comp φ)) false target
      ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hz (i : Λ) : φ ∘ x (target i) = castLabel p m (ZMod p) (t i) := by
    rw [hx i]
    funext j
    exact map_intCast φ _
  have he : Labels P (fun i => φ ∘ x i) :=
    ⟨hunit, fun i => (hc.eqs i).map φ⟩
  have hT' : 0 < T := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  have hs := h.decoder ht hδ hinj hp (target:=target) (z:=fun i => φ ∘ x i) hz he
    plan hsep hT hdim hj hU hUp (μ:=φ ∘ μ) hμ
    (fun i => by rw [Function.comp_apply,hone,map_one])
  simp_rw [homogeneous_map]
  exact Decode.SimCert.binomial_reduction (r:=r) (x:=x) (q:=Slot.x)
    (D:=digitPoly len .D) (Y:=digitPoly len .Y) (B:=P.B₀) (n:=P.n) (b:=P.b) (m:=P.m)
    φ hf (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero U)) hUp hnU hT'
    (h.adm.n.trans_le hnU) (fun a i hi => h.row_lt plan hU hT' a hi) hr hs

theorem eventually_reduced [IsDomain S] [Algebra.IsIntegral ℤ S] [Finite ι]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {f : S →+* K} (hf : Function.Injective f)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom S ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) S}
    (hr : ∀ i a, (r i a).map f = Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
      (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (f ∘ x i) a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : S →+* W p (m+1) (ZMod p)),
      Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
        (fun i a => (r i a).map (W.base.comp φ)) false target
        ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  filter_upwards [eventually_gt_atTop (primeFloor P L (Fintype.card Λ)), eventually_gt_atTop U,
    eventually_base_nonzero m (u:=fun i => x i .unit) hc.unit,
    eventually_base_nonzero m hμ] with p hp hUp hu hm _ φ
  exact h.reduced hf ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hone hr φ hp hUp (hu φ) (hm φ)

theorem frequently_reduced [NumberField K] [Finite ι]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {x : ι → Slot len → 𝓞 K} {μ : ι → 𝓞 K}
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K)}
    (hr : ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
      Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
      Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
        (fun i a => (r i a).map (W.base.comp φ)) false target
        ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  apply Gamma.certificate_primes
  exact h.eventually_reduced (f:=algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
    ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hμ hone hr

end FixedSetup

end Consecutive.Detect
end
end
end FileDetectIntegral

-- Runs.DetectMatrices
section FileDetectMatrices
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

variable {S K σ : Type} [CommRing S] [Field K] [CharZero K]
  {B U d n T J j a c : ℕ}

def BinomialPoint (B U : ℕ) (x : S) : Prop :=
  (∃ t : ℤ, x = t) ∨ ∃ (d : ℕ) (α : S) (u r : ℤ), 0 < d ∧ B = Fibre.clearing d U ∧
    x = α + u ∧ (ascPochhammer S d).eval (α+1) = d.factorial * (r : S)

theorem BinomialPoint.jetLabel (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) :
    Fibre.JetLabel f q B U (f ∘ x) := by
  refine ⟨fun i => ⟨x i,rfl⟩, ?_⟩
  intro m hm v
  rw [Function.comp_apply]
  rcases h with ⟨t,ht⟩ | ⟨d,α,u,r,hd,rfl,hx,hr⟩
  · rw [ht,map_intCast]
    have hh := (Fibre.integer_jetLabel K () B U (fun _ : Unit => t)).binomials m hm v
    obtain ⟨a,ha⟩ := hh
    exact ⟨a, by rw [map_intCast]; exact ha⟩
  · rw [hx,map_add,map_intCast,add_assoc,← Int.cast_add]
    apply Fibre.clearing_mul_multichoose_mem (S:=f.range) (α:=f α) hd ⟨α,rfl⟩ _ hm
    have hα := congrArg f hr
    rw [map_rising,map_mul,map_add,map_one,map_natCast,map_intCast] at hα
    rw [Fibre.multichoose_of_root hα]
    exact intCast_mem _ _

theorem BinomialPoint.coupled_entry (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) (hn : n ≤ U)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < U*T)
    (ha : a < U*T) (hc : c < U*T) (hj : j ≤ J)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    Fibre.coupledProbe q B U T J j I (Fibre.multiplier K q B n b m D Y)
      (f ∘ x) alt a c row u ∈ f.range := by
  have hZ := h.jetLabel f
  have hQ := hZ.multiplier_mem hn b m D Y
  rw [Fibre.coupledProbe, Matrix.of_apply]
  split
  · have hp := Subring.pow_mem _ hQ (Fibre.blockExponent T J alt)
    rw [← map_pow] at hp
    exact hZ.probeEntry_mem hT (hi _ _ row.2.property) ha hc (u.le.trans hj) hp
  · exact zero_mem _

theorem BinomialPoint.matrix (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) (hn : n ≤ U) (hu : 0 < U)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < U*T)
    (J b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool) :
    ∃ r : Matrix (Decode.Row I) (Mon σ J) S,
      r.map f = Fibre.binomialProbe q B U T J J I
        (Decode.multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x) alt := by
  have h0 := Nat.mul_pos hu hT
  let M := Fibre.coupledProbe q B U T J J I (Fibre.multiplier K q B n b m D Y)
    (f ∘ x) alt 0 0
  have he (i j) : ∃ r : S, f r = M i j :=
    h.coupled_entry f hn hT hi h0 h0 le_rfl b m D Y alt i j
  choose r hr using he
  refine ⟨Matrix.of r, ?_⟩
  rw [← Decode.coupled_zero]
  exact Matrix.ext fun i j => hr i j

end Consecutive.Detect
end
end
end FileDetectMatrices

-- Runs.DetectCertificates
section FileDetectCertificates
section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

variable {Λ ι K : Type} [Field K] [NumberField K] {L J : ℕ} {len : Entry L J → ℕ}
  {P : Params} {m A C₀ W₀ N U T J₀ : ℕ} {wx wy ω Δ g rs qs R sep ρ : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {target : Λ → ι} {x : ι → Slot len → 𝓞 K} {μ : ι → 𝓞 K}

theorem integral_of_realized {S : Type} [CommRing S]
    {x : ι → Slot len → S} {μ : ι → S}
    (hc : ∀ i, Realized P (x i) (μ i)) : IntegralLabels P x :=
  ⟨fun i => (hc i).unit, fun i => (hc i).eqs⟩

namespace FixedSetup

variable (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem ordinary_matrices (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hT : 0 < T) (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x)) (J₀ : ℕ) :
    ∃ r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K),
      ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
        Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
          (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a := by
  choose r hr using fun i a => (hB i).matrix (algebraMap (𝓞 K) K) hnU (h.adm.n.trans_le hnU)
    (I := h.rows T) hT (fun a _ hi => h.row_lt plan hU hT a hi) J₀
    P.b P.m (digitPoly len .D) (digitPoly len .Y) a
  exact ⟨r,hr⟩

variable [Fintype Λ] [DecidableEq Λ] [Finite ι]

theorem certificates
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : ∀ i, Realized P (x i) (μ i))
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x))
    (hone : ∀ i, μ (target i) = 1)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U) :
    ∃ r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K),
      (∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
        Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
          (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
        Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
          (fun i a => (r i a).map (W.base.comp φ)) false target
          ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hT' : 0 < T := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  obtain ⟨r,hr⟩ := h.ordinary_matrices plan hT' hU hnU hB J₀
  exact ⟨r,hr,h.eventually_reduced (f:=algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
    ht hδ hinj hx (integral_of_realized hc) plan hsep hT hdim hj hU hnU
    (fun i => (hc i).scale) hone hr⟩

end FixedSetup

end Consecutive.Detect
end
end
end FileDetectCertificates

-- Runs.DetectScale
section FileDetectScale
section
noncomputable section

namespace Consecutive.Detect

open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

theorem fixed_parameters_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C₀ W₀ a, 10^6 ≤ m ∧ FixedParameters l m A b C₀ W₀ a := by
  obtain ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩ := fixed_detector_large hl
  exact ⟨m,A,b,C₀,W₀,a,hm,(show 0 < 10^6 by norm_num).trans_le hm,hA,hb,hC,ha,h⟩

def rhoLimit (c g : ℝ) := min (1/4) (min (g / (3*(c+1))) (g/8))

theorem rhoLimit_pos {c g : ℝ} (hc : 0 ≤ c) (hg : 0 < g) : 0 < rhoLimit c g := by
  unfold rhoLimit; positivity

def cutoffScale (N L : ℕ) (c g : ℝ) := N + L + 5 + ⌈(c+2)/(32*g)⌉₊

theorem cutoffScale_pos (N L : ℕ) (c g : ℝ) : 0 < cutoffScale N L c g := by
  unfold cutoffScale; omega

theorem cutoffScale_large (N L : ℕ) (c : ℝ) {g : ℝ} (hg : 0 < g) :
    c + 2 < cutoffScale N L c g * (32*g) := by
  apply (div_lt_iff₀ (by positivity : 0 < 32*g)).mp
  apply lt_of_le_of_lt (Nat.le_ceil _)
  rw [Nat.cast_lt]
  unfold cutoffScale
  omega

variable {Λ : Type} [Fintype Λ] {δ : Λ → ℤ} {k : ℕ}

theorem offset_count (hδ : ∀ i, |δ i| ≤ (k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ ≤ 2*k+1 := by
  let j : Λ → Fin (2*k+1) := fun i => ⟨(δ i + k).toNat, by have := abs_le.mp (hδ i); omega⟩
  have hj : Function.Injective j := by
    intro a b h
    apply hi
    have h' := congrArg Fin.val h
    dsimp only [j] at h'
    have ha := abs_le.mp (hδ a)
    have hb := abs_le.mp (hδ b)
    omega
  simpa using Fintype.card_le_of_injective j hj

namespace FixedSetup

variable {P : Params} {m A C₀ W₀ N L J T j : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R ρ : ℝ}
  (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem cap_pos : 0 < fixedC P A C₀ W₀ N R :=
  zero_lt_one.trans_le (h.budget.capped C₀).key

theorem plan (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit (fixedC P A C₀ W₀ N R) g) :
    Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) 3 ρ := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hc := h.cap_pos
  refine ⟨hc.le,by norm_num,h.budget.saving,by linarith [h.budget.small],h.gamma_low,hρ,h₁,?_,?_⟩
  · have ha := (le_div_iff₀ (by positivity)).mp h₃
    linarith
  · linarith

theorem three (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ ≤ 3 * P.k := by
  have := h.budget.pos
  have := offset_count hd hi
  omega

theorem separator (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ * wx ≤ 3 := by
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (h.three hd hi)) h.x_pos.le
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  linarith [h.budget.xupper]

def cutoff (_h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R) : ℕ :=
  cutoffScale N L (fixedC P A C₀ W₀ N R) g * P.k

theorem cutoff_degree : fixedC P A C₀ W₀ N R + 2 < h.cutoff*wx := by
  apply (cutoffScale_large N L _ h.budget.saving).trans_le
  rw [cutoff, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.budget.xlower (Nat.cast_nonneg _)

theorem cutoff_n : P.n ≤ h.cutoff := by
  apply h.budget.upper.trans
  exact Nat.mul_le_mul_right _ (by unfold cutoffScale; omega)

theorem cutoff_center : 4 * P.k + 1 ≤ h.cutoff := by
  have := h.budget.pos
  apply le_trans (b := 5*P.k) (by omega)
  exact Nat.mul_le_mul_right _ (by unfold cutoffScale; omega)

theorem cutoff_table : L * P.Bx ≤ h.cutoff := by
  have hle : P.Bx * wx ≤ P.k * wx := by
    linarith [h.budget.xb,h.budget.saving,h.budget.xlower]
  have hbx : P.Bx ≤ P.k := Nat.cast_le.mp ((mul_le_mul_iff_left₀ h.x_pos).mp hle)
  exact Nat.mul_le_mul (by unfold cutoffScale; omega) hbx

theorem cutoff_tags (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ)
    (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit (fixedC P A C₀ W₀ N R) g)
    (hT : 1 ≤ ρ*T) (hj : j = ⌊ρ*T⌋₊ / 2) :
    Fintype.card Λ * (j+1) ≤ h.cutoff*T := by
  obtain ⟨h₁,h₂,_⟩ := (h.plan hρ hr).sizes hT (rfl : ⌊ρ*T⌋₊ = _)
  exact Nat.mul_le_mul ((h.three hd hi).trans (by linarith [h.cutoff_center])) (by omega)

end FixedSetup

end Consecutive.Detect
end
end
end FileDetectScale
