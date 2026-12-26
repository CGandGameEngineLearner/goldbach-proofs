import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part054
import Conjectures.Erdos.P388.Part080
import Conjectures.Erdos.P388.Part095
import Conjectures.Erdos.P388.Part096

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

-- Runs.DetectSlots
section FileDetectSlots
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Five Six

variable {L J : ℕ} {len : Entry L J → ℕ} {wx ω rs qs : ℝ}

def slotWeight (len : Entry L J → ℕ) (wx ω : ℝ) : Slot len → ℝ
  | .x => wx
  | _ => ω

def rawWeight (len : Entry L J → ℕ) (wx ω : ℝ) : Six → ℝ :=
  six wx ω fun e => len e * ω

theorem digitPoly_deg (len : Entry L J → ℕ) (wx : ℝ) (ho : 0 ≤ ω) (e : Entry L J) :
    Deg (slotWeight len wx ω) (len e * ω) (digitPoly len e) := by
  apply Deg.sum
  intro i _
  have h1 : Deg (slotWeight len wx ω) ω (X (.digit e i) : MvPolynomial (Slot len) ℤ) :=
    Deg.X le_rfl
  have h2 : Deg (slotWeight len wx ω) ω (X .radix : MvPolynomial (Slot len) ℤ) :=
    Deg.X le_rfl
  apply (h1.mul (h2.pow i.val)).mono
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.val+1 ≤ len e from i.isLt)) ho
  simpa [add_mul, add_comm] using h

theorem rawWeight_nonneg (len : Entry L J → ℕ) (hx : 0 ≤ wx) (ho : 0 ≤ ω) :
    ∀ i, 0 ≤ rawWeight len wx ω i := by
  rintro (((_ | _) | _ | (_ | _)) | _)
  all_goals dsimp [rawWeight, six]
  all_goals positivity

theorem slotWeight_nonneg (len : Entry L J → ℕ) (hx : 0 ≤ wx) (ho : 0 ≤ ω) :
    ∀ i, 0 ≤ slotWeight len wx ω i := by
  intro i
  cases i <;> first | exact hx | exact ho

theorem code_of_slots (hx : 0 ≤ wx) (ho : 0 ≤ ω)
    (hr : ∀ i, len (.rem i) * ω ≤ rs) (hq : ∀ i, len (.quo i) * ω ≤ qs) :
    FixedCode (Q len) (fun i => digitPoly len (.rem i)) (fun i => digitPoly len (.quo i))
      .x .radix (Slot.digit .Y) (rawWeight len wx ω) (slotWeight len wx ω) ω rs qs := by
  refine ⟨rfl,rfl,by simp,fun i => by simp, rawWeight_nonneg len hx ho,
    slotWeight_nonneg len hx ho, ho, fun _ => le_rfl, ?_,
    fun i => (digitPoly_deg len wx ho _).mono (hr i),
    fun i => (digitPoly_deg len wx ho _).mono (hq i)⟩
  intro i
  cases i with
  | unit => exact Deg.X le_rfl
  | five i =>
    cases i with
    | coord i =>
      cases i
      · exact Deg.X le_rfl
      · exact digitPoly_deg len wx ho .Y
    | common => exact digitPoly_deg len wx ho .D
    | aux i =>
      cases i
      · exact digitPoly_deg len wx ho .R
      · exact digitPoly_deg len wx ho .S

variable {K : Type} [Field K] {p m : ℕ}

@[simp] theorem eval_digit_lift (z : Slot len → K) (e : Entry L J) :
    eval z (liftPoly K (digitPoly len e)) = unpack z e := by
  rw [liftPoly, eval_map, eval_digitPoly]

@[simp] theorem eval_Q_lift (z : Slot len → K) (j : Six) :
    eval z (liftPoly K (Q len j)) = decode z j := by
  rw [liftPoly, eval_map, eval_Q]

end Consecutive.Detect
end
end
end FileDetectSlots

-- Runs.DetectEquations
section FileDetectEquations
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Elim Five Six
open scoped Polynomial

variable {σ K : Type} [Field K] {p m k l n z b B Bx Bθ L J : ℕ}
  {len : Entry L J → ℕ}

theorem eval_poly (u : σ → K) (x : MvPolynomial σ K) (f : K[X]) :
    eval u (Polynomial.aeval x f) = f.eval (eval u x) := by
  rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

theorem eval_leading (u : Slot len → K) (f : K[X]) (z : ℕ) :
    eval u (leadingTerm (Q len) f z) =
      f.eval (u .x) * (decode u (five (coord true))) ^ z := by
  rw [leadingTerm, xySub, map_mul, map_pow, atX,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X,
    map_mul, map_pow, eval_poly, xy, xy, eval_Q_lift, eval_Q_lift]
  rfl

variable [Fact p.Prime] [CharP K p]

theorem eval_scaled_of_cleared {u a : K}
    (hp : n < p)
    (h : (n.factorial:K)*a =
      (if n = 0 then 1 else (B:K)) * (ascPochhammer K n).eval u) :
    (scaledN K B n).eval u = a := by
  rw [scaledN, Polynomial.eval_mul, Polynomial.eval_C]
  apply mul_left_cancel₀ (factorial_nonzero K hp)
  rw [h, ← mul_assoc, normalScale]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn, ite_eq_right hn, mul_div_cancel₀ _ (factorial_nonzero K hp)]

theorem projected_encoded {u : Slot len → W p (m+1) K}
    (h : Encoded k l b n z B Bx Bθ u) :
    Encoded k l b n z B Bx Bθ (point u) :=
  h.map ((iterateFrobenius K p m).comp W.base)

theorem encoded_table {u : Slot len → W p (m+1) K}
    (h : Encoded k l b n z B Bx Bθ u) (hnt : 0 < n) (hn : n < p) (hL : L * Bx < p) :
    FixedTable (Q len) (fun i => digitPoly len (.rem i)) (fun i => digitPoly len (.quo i))
      .x .radix B n z b Bx Bθ u := by
  obtain ⟨tx,A,he⟩ := projected_encoded h
  have ht : (scaledT K B n).eval (point u .x) = tx := by
    rw [scaledT, Polynomial.taylor_eval]
    apply eval_scaled_of_cleared hn
    rw [ite_eq_right hnt.ne']
    exact he.tX
  intro i
  have hi := (Nat.mul_le_mul_right Bx (Nat.le_of_lt_succ i.1.isLt)).trans_lt hL
  have hA : (scaledN K B (i.1.val*Bx)).eval (point u .x) = A i :=
    eval_scaled_of_cleared hi (he.blockX i)
  rw [divPower, map_pow, eval_Q_lift, binomTable, map_mul, map_pow, eval_poly, eval_X,
    eval_X, hA, eval_digit_lift, eval_digit_lift, eval_leading, ht, ← mul_assoc]
  exact he.table i

end Consecutive.Detect
end
end
end FileDetectEquations

-- Runs.DetectFinite
section FileDetectFinite
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Five Six

structure FixedParameters (l m A b C₀ W₀ a : ℕ) : Prop where
  depth : 0 < m
  size : 100 ≤ A
  exponent : 10*b = 9*A
  count : 0 < C₀
  cap : 0 < a
  system : ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
    ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
      20*k < p → l < p → k*a < p →
      ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
      ∀ (t : Polynomial K), t.natDegree ≤ n →
      ∀ (κ : Bool → W p (m+1) K),
      ∃ S : Indices m, ∃ g L R V,
        FixedSystem b C₀ W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V

theorem fixed_parameters {l : ℕ} (hl : 0 < l) :
    ∃ m A b C₀ W₀ a, FixedParameters l m A b C₀ W₀ a := by
  obtain ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩ := fixed_detector hl
  exact ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩

variable {α K : Type} [Field K] [Fintype K] [Fintype α]
  {p m k l n a b A C₀ W₀ B Bx Bθ L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {len : Entry L J → ℕ} {x y b₀ : ℕ} {wx ω rs qs : ℝ}
  {δ : α → ℤ} {Z : Set (Slot len → W p (m+1) K)}
  {T : α → Slot len → W p (m+1) K}

theorem FixedParameters.pair (h : FixedParameters l m A b C₀ W₀ a)
    (hk : 51 ≤ k) (ha : a ≤ k) (hn : (a+1)*(k*a)+k ≤ n)
    (hx : 3*k+1 ≤ x) (hy : 0 < y) (hB : 0 < B)
    (hpk : 20*k < p) (hpl : l < p) (hpa : k*a < p)
    (hp : x+k+n < p) (hpy : y < p) (hpB : B < p) (hpL : L*Bx < p)
    (hL : n+k+a*(k*a)+k*a < (L+1)*Bx)
    (hJ : (a+a)*(len .Y-1) < (J+1)*Bθ)
    (hwx : 0 ≤ wx) (ho : 0 ≤ ω)
    (hr : ∀ i, len (.rem i) * ω ≤ rs) (hq : ∀ i, len (.quo i) * ω ≤ qs)
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : ∀ i, -(k:ℤ) ≤ δ i ∧ δ i ≤ k)
    (hT : ∀ i, decode (T i) = target p m K x y k l b₀ B (δ i))
    (hZ : ∀ i, T i ∈ Z)
    (hu : ∀ u ∈ Z, W.base (u .unit) ≠ 0)
    (he : ∀ u ∈ Z, Encoded k l b n a B Bx Bθ u) :
    let v := rawWeight len wx ω
    let j := denExp m W₀ * ω
    let d := b*dWt v
    let t := leadingCost v n a
    let res := residualCost wx ω ω Bx Bθ a a
    let f := inputCost v (0.03*k*A) (1.20*A)
    let c := contactCost v (0.03*k*A) (1.20*A) k l m W₀
    let m₀ := fixedFactor K (Q len) B n a b
    Deg (slotWeight len wx ω) (d+t) m₀ ∧
    ∃ F G, Pair (slotWeight len wx ω) Z T m₀
      (leftCost j d t (errorCost v k n a) (res+rs) f)
      (rightCost j d t (res+qs) c)
      (leftCost 0 0 0 0 a C₀) (rightCost 0 0 0 a W₀) F G := by
  have hBK : (B:K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have htn := (scaledT_natDegree (n:=n) hBK (by omega : n < p)).le
  obtain ⟨κ,hκ,hκ'⟩ := exists_scale p m k B K hBK
  obtain ⟨S,g,M,R,V,hs⟩ := h.system hk ha hpk hpl hpa hn _ htn κ
  have hc := code_of_slots hwx ho hr hq
  constructor
  · exact ((lift_deg (K:=K) (hc.coord (five common))).pow b).mul
      (leading_degree a hc.coord hc.v_nonneg htn)
  · apply hc.pair hs hx hy hB (by omega) hp hpy hpB hpL hL hJ hcard hδ
      (b₀ := b₀) _ hZ
    · intro u hz
      obtain ⟨_,_,hu'⟩ := he u hz
      exact hu'.normalized_readAt (hu u hz) hBK hκ hκ'
    · exact fun u hz => encoded_table (he u hz) (by omega) (by omega) hpL
    · intro i
      rw [readAt_Q, hT]

end Consecutive.Detect
end
end
end FileDetectFinite

-- Runs.DetectFactor
section FileDetectFactor
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial Consecutive.WittGrid Consecutive.Realize Consecutive.Elim Five Six

variable {L J : ℕ}

theorem scaledN_eq_binomial (K : Type) [Field K] (B n : ℕ) :
    scaledN K B n = Fibre.binomialPoly K B n := by
  by_cases hn : n = 0
  · simp [hn,Fibre.binomialPoly,Fibre.basisFactor]
  · simp [scaledN,Fibre.binomialPoly,Fibre.basisFactor,normalScale,hn]

theorem fixedFactor_mul (K : Type) [Field K] (len : Entry L J → ℕ) (B n z b : ℕ) :
    fixedFactor K (Q len) B n z b =
      Fibre.multiplier K (.x : Slot len) B n b z (digitPoly len .D) (digitPoly len .Y) := by
  rw [fixedFactor, divPower, leadingTerm, xySub, map_mul, map_pow, atX,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X, scaledT, scaledN_eq_binomial,
    Polynomial.taylor_apply, Fibre.multiplier, Fibre.shiftedFactor, Fibre.liftUniv,
    Int.cast_one, Polynomial.C_1]
  have hx : liftPoly K (xy (Q len) false) = X Slot.x := by
    change MvPolynomial.map (Int.castRingHom K) (X Slot.x : MvPolynomial (Slot len) ℤ) = _
    exact map_X ..
  rw [hx]
  rfl

def clearedFactor (len : Entry L J → ℕ) (B n z b : ℕ) : MvPolynomial (Slot len) ℤ :=
  digitPoly len .D ^ b *
    (C (Fibre.basisFactor B n : ℤ) *
      Polynomial.aeval (X Slot.x + 1) (ascPochhammer ℤ n) * digitPoly len .Y ^ z)

theorem lift_asc (K : Type) [Field K] {σ : Type} (x : MvPolynomial σ ℤ) (n : ℕ) :
    liftPoly K (Polynomial.aeval x (ascPochhammer ℤ n)) =
      Polynomial.aeval (liftPoly K x) (ascPochhammer K n) := by
  induction n with
  | zero => simp [liftPoly]
  | succ n ih =>
    simp only [liftPoly, ascPochhammer_succ_right, map_mul, map_add, map_natCast,
      Polynomial.aeval_X] at *
    rw [ih]

theorem lift_clearedFactor (K : Type) [Field K] (len : Entry L J → ℕ) (B n z b : ℕ)
    (hn : (n.factorial:K) ≠ 0) :
    liftPoly K (clearedFactor len B n z b) =
      C (n.factorial : K) * fixedFactor K (Q len) B n z b := by
  have hx := lift_asc K (X Slot.x + 1 : MvPolynomial (Slot len) ℤ) n
  rw [fixedFactor_mul, Fibre.multiplier, Fibre.shiftedFactor, Fibre.liftUniv, Fibre.binomialPoly,
    Polynomial.aeval_comp, map_add, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
    Int.cast_one, map_one, map_mul, Polynomial.aeval_C, algebraMap_eq]
  simp only [liftPoly,clearedFactor,map_mul,map_pow, map_add, map_X, map_one, map_natCast] at hx ⊢
  rw [hx]
  have he : C (n.factorial : K) *
      (C ((Fibre.basisFactor B n : K) / n.factorial) : MvPolynomial (Slot len) K) =
      C (Fibre.basisFactor B n : K) := by rw [← map_mul, mul_div_cancel₀ _ hn]
  simp only [map_natCast] at he
  rw [← he]
  ring

end Consecutive.Detect
end
end
end FileDetectFactor

-- Runs.DetectTargets
section FileDetectTargets
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize
open OAI.NumberTheory.ABC.Split (center)

variable {σ α K : Type} [Field K] {p m L J : ℕ} {len : Entry L J → ℕ}
  {P : Params} {u : ℤ} {z : Slot len → ℤ}

def castLabel (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : σ → ℤ)
    (i : σ) : W p (m+1) K := z i

variable [Fact p.Prime]

theorem castLabel_decode (h : Target P u z) :
    decode (castLabel p m K z) = target p m K P.x P.y P.k P.l P.b₀ P.B₀ u := by
  change decode (Int.castRingHom (W p (m+1) K) ∘ z) = _
  rw [← map_decode,h.decode_eq]
  funext j
  simp only [Function.comp_apply, Int.coe_castRingHom, Int.cast_natCast]
  rfl

theorem castLabel_encoded (h : Target P u z) (hP : Admissible P) (hu : |u| ≤ P.k) :
    Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (castLabel p m K z) :=
  (h.encoded hP hu).map (Int.castRingHom (W p (m+1) K))

variable [CharP K p]

theorem castLabel_unit (h : Target P u z) (hp : 4*P.k+1 < p) :
    W.base (castLabel p m K z .unit) ≠ 0 := by
  rw [castLabel,map_intCast,h.unit,Int.cast_natCast]
  exact unit_ne K hp

theorem castLabel_point (v : σ → ℤ) (i : σ) :
    point (castLabel p m K v) i = (v i:K) := by
  rw [point, castLabel, ← W.base_apply, map_intCast]
  exact map_intCast (iterateFrobenius K p m) _

omit [Fact p.Prime] [CharP K p] in
theorem separated_one [Fintype α] (x : α → σ → K) (v : σ → ℝ) (q : σ)
    (hv : 0 ≤ v q) (h : Function.Injective (fun a => x a q)) :
    Decode.Separated x v (Fintype.card α * v q) := by
  classical
  let D := Finset.univ.image (fun a => x a q)
  have hc : D.card = Fintype.card α :=
    (Finset.card_image_of_injective _ h).trans (Finset.card_univ)
  have ht := Decode.separated_grid (x:=x) (v:=v)
    (fun _ : Unit => X q) (fun _ => D) (fun _ => v q)
    (fun _ => hv) (fun _ => Deg.X le_rfl)
    (fun _ a => by rw [eval_X]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
    (by intro a b hab; exact h (by simpa using congrFun hab ()))
  simpa [hc] using ht

theorem separated_target [Fintype α] (m : ℕ) (wx ω : ℝ) (hwx : 0 ≤ wx) (hP : Admissible P)
    {δ : α → ℤ} {T : α → Slot len → ℤ}
    (hT : ∀ a, Target P (δ a) (T a))
    (hd : ∀ a, |δ a| ≤ (P.k : ℤ)) (hi : Function.Injective δ) (hp : P.x+P.k < p) :
    Decode.Separated (fun a => OAI.NumberTheory.ABC.Split.center (castLabel p m K (T a)))
      (slotWeight len wx ω) (Fintype.card α * wx) := by
  refine separated_one (fun a => OAI.NumberTheory.ABC.Split.center (castLabel p m K (T a)))
    (slotWeight len wx ω) .x hwx ?_
  intro a b hab
  change point (castLabel p m K (T a)) .x = point (castLabel p m K (T b)) .x at hab
  rw [castLabel_point,castLabel_point] at hab
  have hX (j : α) : T j .x ∈ Set.Ico (0 : ℤ) p := by
    rw [(hT j).x]
    have ha := (hP.offset_bounds (hd j)).1
    exact ⟨by omega,by omega⟩
  have h := CharP.intCast_injOn_Ico K p (hX a) (hX b) hab
  rw [(hT a).x_eq hP (hd a), (hT b).x_eq hP (hd b)] at h
  exact hi (add_left_cancel h)

end Consecutive.Detect
end
end
end FileDetectTargets
