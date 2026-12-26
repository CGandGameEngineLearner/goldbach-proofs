import Conjectures.Erdos.P388.Part060
import Conjectures.Erdos.P388.Part062
import Conjectures.Erdos.P388.Part078
import Conjectures.Erdos.P388.Part079
import Conjectures.Erdos.P388.Part080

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

-- Runs.HighLabelsData
section FileHighLabelsData
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

structure Data (ι : Type) where
  k : Bool → ℕ
  b : ℕ
  e : ι → Bool → ℕ
  t : MvPolynomial Bool ℤ

abbrev Entry (ι : Type) := Option (Bool ⊕ Bool × ι)
abbrev divSlot : Entry ι := none
abbrev auxSlot (j : Bool) : Entry ι := some (.inl j)
abbrev remSlot (i : ι) : Entry ι := some (.inr (false,i))
abbrev quoSlot (i : ι) : Entry ι := some (.inr (true,i))

abbrev Col (len : Entry ι → ℕ) := Bool ⊕ Option ((e : Entry ι) × Fin (len e))
abbrev axis {len : Entry ι → ℕ} (j : Bool) : Col len := .inl j
abbrev radix {len : Entry ι → ℕ} : Col len := .inr none
abbrev digit {len : Entry ι → ℕ} (e : Entry ι) (i : Fin (len e)) : Col len :=
  .inr (some ⟨e,i⟩)

def pack {len : Entry ι → ℕ} (z : Bool → ℤ) (θ : ℤ)
    (u : (e : Entry ι) → Fin (len e) → ℤ) : Col len → ℤ
  | .inl j => z j
  | .inr none => θ
  | .inr (some ⟨e,i⟩) => u e i

def readPoly (len : Entry ι → ℕ) (e : Entry ι) : MvPolynomial (Col len) ℤ :=
  Detect.digits radix (digit e)

def fivePoly (len : Entry ι → ℕ) : Five → MvPolynomial (Col len) ℤ
  | coord i => X (axis i)
  | common => readPoly len divSlot
  | aux i => readPoly len (auxSlot i)

variable {len : Entry ι → ℕ}

@[simp] theorem eval_readPoly (z : Col len → ℤ) (e : Entry ι) :
    eval z (readPoly len e) = Realize.read (z radix) (fun i => z (digit e i)) := by
  simp [readPoly, Detect.digits, Realize.read]

@[simp] theorem eval_axis (z : Col len → ℤ) (i : Bool) :
    eval z (fivePoly len (coord i)) = z (axis i) := by
  simp [fivePoly]

theorem eval_liftPoly {R : Type} [CommRing R] {σ : Type}
    (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (z i : R)) (Detect.liftPoly R P) = (eval z P : R) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Detect.liftPoly]
  | add f g hf hg => simp only [Detect.liftPoly, map_add, Int.cast_add] at *; rw [hf,hg]
  | mul_X f i hf => simp only [Detect.liftPoly, map_mul, map_X, eval_X, Int.cast_mul] at *; rw [hf]

theorem map_block {R : Type} [CommRing R] (I : Finset ℤ) (x : ℤ) :
    block I (x : R) = (block I x : ℤ) := by
  simp [WittGrid.block]

namespace Data

def left (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) : ℤ :=
  D ^ a.b * z false ^ a.e i false * z true ^ a.e i true

def fill (a : Data ι) (z : Bool → ℤ) (D : ℤ) (q : ι → ℤ) : Entry ι → ℤ
  | none => D
  | some (.inl j) => block (inner (a.k j)) (z j) / D
  | some (.inr (false,i)) => a.left z D i - eval z a.t * q i
  | some (.inr (true,i)) => q i

def quot (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) : ℤ :=
  a.left z D i / eval z a.t

def target (a : Data ι) (z : Bool → ℤ) (D : ℤ) : Entry ι → ℤ :=
  a.fill z D (a.quot z D)

structure Valid (a : Data ι) (z : Bool → ℤ) (v : Entry ι → ℤ) : Prop where
  centers : ∀ i, block (inner (a.k i)) (z i) = v divSlot * v (auxSlot i)
  table : ∀ i, a.left z (v divSlot) i = v (remSlot i) + eval z a.t * v (quoSlot i)

variable (a : Data ι) (z : Bool → ℤ) (D : ℤ)

theorem fill_valid (q : ι → ℤ) (h : ∀ i, D ∣ block (inner (a.k i)) (z i)) :
    a.Valid z (a.fill z D q) := by
  constructor
  · intro i
    exact (Int.mul_ediv_cancel' (h i)).symm
  · intro i
    exact (sub_add_cancel _ _).symm

theorem target_valid (h : ∀ i, D ∣ block (inner (a.k i)) (z i)) :
    a.Valid z (a.target z D) := a.fill_valid z D _ h

@[simp] theorem target_divSlot : a.target z D divSlot = D := rfl

@[simp] theorem target_quoSlot (i : ι) :
    a.target z D (quoSlot i) = a.left z D i / eval z a.t := rfl

@[simp] theorem target_remSlot (i : ι) :
    a.target z D (remSlot i) = a.left z D i % eval z a.t := by
  change a.left z D i - eval z a.t * (a.left z D i / eval z a.t) = _
  exact sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv _ _).symm

theorem target_rem_bound (i : ι) (ht : eval z a.t ≠ 0) :
    (a.target z D (remSlot i)).natAbs < (eval z a.t).natAbs := by
  rw [target_remSlot]
  have hp := Int.emod_nonneg (a.left z D i) ht
  have hb := Int.emod_lt (a.left z D i) ht
  omega

theorem target_quo_bound (i : ι) :
    (a.target z D (quoSlot i)).natAbs ≤ (a.left z D i).natAbs :=
  Int.natAbs_ediv_le_natAbs _ _

theorem target_aux_bound (i : Bool) :
    (a.target z D (auxSlot i)).natAbs ≤ (block (inner (a.k i)) (z i)).natAbs :=
  Int.natAbs_ediv_le_natAbs _ _

end Data

theorem block_dvd_of_shift {x k D : ℕ} (hd : D ∣ Ratio.P x k)
    {u : ℤ} (hu : |u| ≤ k) :
    (D : ℤ) ∣ block (inner k) ((x:ℤ) + u) := by
  have hc : positive k ⊆ (inner k).image (u + ·) := by
    intro t ht
    simp only [positive, Finset.mem_Icc] at ht
    rw [abs_le] at hu
    exact Finset.mem_image.mpr ⟨t-u, Finset.mem_Icc.mpr (by omega), by omega⟩
  have ht := block_translate (x:ℤ) hc
  rw [Int.cast_id, positive_cast] at ht
  rw [ht]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

theorem block_dvd_of_multiple {z D : ℤ} (k : ℕ) (hd : D ∣ z) :
    D ∣ block (inner k) z := by
  unfold WittGrid.block
  refine dvd_trans (show D ∣ z + (0 : ℤ) by simpa using hd)
    (Finset.dvd_prod_of_mem (fun i : ℤ => z + (i : ℤ))
      (show (0 : ℤ) ∈ inner k from Finset.mem_Icc.mpr (by omega)))

end Consecutive.HighLabels
end
end
end FileHighLabelsData

-- Runs.HighLabelsLift
section FileHighLabelsLift
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

def small (N : ℕ) (z : ℤ) : ℤ := ((z : ZMod N).val : ℤ)

variable {N : ℕ}

@[simp] theorem small_cast [NeZero N] (z : ℤ) :
    (small N z : ZMod N) = z := by
  rw [small, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem small_lt [NeZero N] (z : ℤ) : (small N z).natAbs < N := by
  rw [small, Int.natAbs_natCast]
  exact ZMod.val_lt _

def multiple (N : ℕ) (D z : ℤ) : ℤ :=
  small N D * (((z : ZMod N) * (D : ZMod N)⁻¹).val : ℤ)

theorem multiple_dvd (D z : ℤ) : small N D ∣ multiple N D z := dvd_mul_right ..

theorem multiple_cast [NeZero N] {D : ℤ} (hD : IsUnit (D : ZMod N)) (z : ℤ) :
    (multiple N D z : ZMod N) = z := by
  rw [multiple, Int.cast_mul, Int.cast_natCast, small_cast, ZMod.natCast_zmod_val,
    mul_left_comm, ZMod.mul_inv_of_unit _ hD, mul_one]

theorem multiple_lt [NeZero N] (D z : ℤ) : (multiple N D z).natAbs < N^2 := by
  rw [multiple, Int.natAbs_mul, Int.natAbs_natCast, pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt (small_lt D) (ZMod.val_lt _)

theorem eval_cast_eq {σ : Type} {z z' : σ → ℤ}
    (h : ∀ i, (z' i : ZMod N) = (z i : ZMod N)) (t : MvPolynomial σ ℤ) :
    (eval z' t : ZMod N) = eval z t := by
  rw [← eval_liftPoly, ← eval_liftPoly]
  exact congrArg (fun g => eval g (Detect.liftPoly (ZMod N) t)) (funext h)

namespace Data

variable {a : Data ι} {z z' : Bool → ℤ} {v v' : Entry ι → ℤ}

theorem Valid.cast_eq (h : a.Valid z v) (h' : a.Valid z' v')
    (hD : IsUnit (v divSlot : ZMod N))
    (hc : (v' divSlot : ZMod N) = v divSlot)
    (hz : ∀ i, (z' i : ZMod N) = z i)
    (hq : ∀ i, (v' (quoSlot i) : ZMod N) = v (quoSlot i)) :
    ∀ i, (v' i : ZMod N) = v i := by
  rintro (_ | i | ⟨i,j⟩)
  · exact hc
  · apply hD.mul_left_cancel
    rw [← hc, ← Int.cast_mul, ← h'.centers, hc, ← Int.cast_mul, ← h.centers,
      ← map_block, ← map_block, hz]
  · cases i
    · have hl : (a.left z' (v' divSlot) j : ZMod N) = a.left z (v divSlot) j := by
        simp only [left, Int.cast_mul, Int.cast_pow, hz, hc]
      rw [h'.table, h.table, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
        hq, eval_cast_eq hz] at hl
      exact add_right_cancel hl
    · exact hq j

def helper (a : Data ι) (N : ℕ) (z : Bool → ℤ) (D : ℤ) : Entry ι → ℤ :=
  a.fill (fun j => multiple N D (z j)) (small N D) (fun i => small N (a.quot z D i))

@[simp] theorem helper_divSlot (a : Data ι) (z : Bool → ℤ) (D : ℤ) :
    a.helper N z D divSlot = small N D := rfl

@[simp] theorem helper_quoSlot (a : Data ι) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    a.helper N z D (quoSlot i) = small N (a.quot z D i) := rfl

theorem helper_valid (a : Data ι) (N : ℕ) (z : Bool → ℤ) (D : ℤ) :
    a.Valid (fun j => multiple N D (z j)) (a.helper N z D) :=
  a.fill_valid _ _ _ (fun _ => block_dvd_of_multiple _ (multiple_dvd _ _))

theorem helper_cast [NeZero N] {D : ℤ} (hD : IsUnit (D : ZMod N))
    (h : a.Valid z (a.target z D)) (e : Entry ι) :
    (a.helper N z D e : ZMod N) = a.target z D e :=
  h.cast_eq (a.helper_valid N z D) hD (small_cast _) (fun _ => multiple_cast hD _)
    (fun _ => small_cast _) e

theorem valid_shift {X : Bool → ℕ} {u : Bool → ℤ} {D : ℕ}
    (h : ∀ i, D ∣ Ratio.P (X i) (a.k i))
    (hu : ∀ i, |u i| ≤ (a.k i : ℤ)) :
    let z := fun i => (X i : ℤ) + u i
    a.Valid z (a.target z D) :=
  a.target_valid _ _ (fun i => block_dvd_of_shift (h i) (hu i))

theorem helper_shift {X : Bool → ℕ} {u : Bool → ℤ} {D ℓ s : ℕ}
    (h : ∀ i, D ∣ Ratio.P (X i) (a.k i)) (hu : ∀ i, |u i| ≤ (a.k i : ℤ))
    (hp : ℓ.Prime) (hd : ¬ ℓ ∣ D) (e : Entry ι) :
    let z := fun i => (X i : ℤ) + u i
    (a.helper (ℓ^s) z D e : ZMod (ℓ^s)) = a.target z D e := by
  have : NeZero (ℓ^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply helper_cast _ (valid_shift h hu)
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hd).symm

end Data

end Consecutive.HighLabels
end
end
end FileHighLabelsLift

-- Runs.HighLabelsDigits
section FileHighLabelsDigits
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {len : Entry ι → ℕ} {N : ℕ}

def raw (x : Col len → ℤ) (j : Bool) : ℤ := x (axis j)
def readAll (x : Col len → ℤ) (e : Entry ι) : ℤ := eval x (readPoly len e)

theorem card_col [Fintype ι] (len : Entry ι → ℕ) :
    Fintype.card (Col len) = 3 + ∑ e, len e := by
  simp only [Col, Fintype.card_sum, Fintype.card_option, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool]
  omega

theorem exists_target (len : Entry ι → ℕ) {θ : ℕ} (hθ : 0 < θ)
    (z : Bool → ℤ) (v : Entry ι → ℤ)
    (h : ∀ e, (v e).natAbs < θ ^ len e) :
    ∃ x : Col len → ℤ, raw x = z ∧ x radix = (θ:ℤ) ∧ readAll x = v ∧
      ∀ e i, (x (digit e i)).natAbs < θ := by
  choose u hu hb using fun e => Realize.exists_digits hθ (h e)
  refine ⟨pack z θ u,rfl,rfl,?_,hb⟩
  ext e
  rw [readAll, eval_readPoly]
  exact hu e

def update (N : ℕ) (x : Col len → ℤ) (z' : Bool → ℤ) (v' : Entry ι → ℤ) :
    Col len → ℤ :=
  pack z' (small N (x radix)) (fun e => Realize.correct (small N (x radix))
    (v' e) (fun i => small N (x (digit e i))))

variable {x : Col len → ℤ} {z' : Bool → ℤ} {v' : Entry ι → ℤ}

@[simp] theorem update_raw : raw (update N x z' v') = z' := rfl

@[simp] theorem update_read (hn : ∀ e, 0 < len e) :
    readAll (update N x z' v') = v' := by
  ext e
  rw [readAll, eval_readPoly]
  exact Realize.read_correct (hn e) _ _ _

theorem update_cast [NeZero N]
    (hz : ∀ i, (z' i : ZMod N) = raw x i)
    (hv : ∀ e, (v' e : ZMod N) = readAll x e) :
    ∀ j, (update N x z' v' j : ZMod N) = x j := by
  rintro (j | _ | ⟨e,i⟩)
  · exact hz j
  · exact small_cast _
  · refine (Realize.map_correct (f:=Int.castRingHom (ZMod N)) (θ:=small N (x radix))
      (u:=fun i => small N (x (digit e i))) (v:=v' e) ?_ i).trans (small_cast _)
    simp only [Int.coe_castRingHom, small_cast, hv, readAll, eval_readPoly]
    exact Realize.map_read (Int.castRingHom (ZMod N)) _ _

theorem read_natAbs {n N : ℕ} {θ : ℤ} (hN : 0 < N) (hθ : θ.natAbs ≤ N)
    (v : Fin n → ℤ) (hv : ∀ i, (v i).natAbs ≤ N) :
    (Realize.read θ v).natAbs ≤ n * N^n := by
  unfold Realize.read
  apply (Int.natAbs_sum_le ..).trans
  apply (Finset.sum_le_card_nsmul _ _ (N^n) ?_).trans
  · simp
  · intro i _
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (hv i) (Nat.pow_le_pow_left hθ _)).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right hN i.isLt)

theorem update_digit_le [NeZero N] (e : Entry ι) (i : Fin (len e)) :
    (update N x z' v' (digit e i)).natAbs ≤
      N + ((v' e).natAbs + len e * N^len e) := by
  let u := fun j => small N (x (digit e j))
  let θ := small N (x radix)
  change (Realize.correct θ (v' e) u i).natAbs ≤ _
  unfold Realize.correct
  apply (Int.natAbs_add_le ..).trans
  refine Nat.add_le_add (small_lt _).le ?_
  split
  · exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add_left
      (read_natAbs (NeZero.pos N) (small_lt _).le u (fun _ => (small_lt _).le)) _)
  · exact Nat.zero_le _

namespace Data

def lift (a : Data ι) (N : ℕ) (x : Col len → ℤ) : Col len → ℤ :=
  let D := readAll x divSlot
  update N x (fun i => multiple N D (raw x i)) (a.helper N (raw x) D)

variable (a : Data ι)

theorem lift_valid (hn : ∀ e, 0 < len e) (N : ℕ) (x : Col len → ℤ) :
    a.Valid (raw (a.lift N x)) (readAll (a.lift N x)) := by
  simp only [lift, update_read hn, update_raw]
  exact a.helper_valid ..

theorem lift_cast [NeZero N] (x : Col len → ℤ) {D : ℤ}
    (h : a.Valid (raw x) (readAll x)) (he : readAll x = a.target (raw x) D)
    (hD : IsUnit (D : ZMod N)) :
    ∀ j, (a.lift N x j : ZMod N) = x j := by
  unfold lift
  rw [he] at h ⊢
  apply update_cast (fun _ => multiple_cast hD _)
  intro e
  rw [he]
  exact helper_cast hD h e

theorem lift_cast_prime {ℓ s D : ℕ} (x : Col len → ℤ)
    (h : a.Valid (raw x) (readAll x)) (he : readAll x = a.target (raw x) D)
    (hp : ℓ.Prime) (hd : ¬ ℓ ∣ D) (j : Col len) :
    a.lift (ℓ^s) x j ≡ x j [ZMOD (ℓ^s : ℕ)] := by
  have : NeZero (ℓ^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  refine a.lift_cast x h he ?_ j
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hd).symm

end Data

end Consecutive.HighLabels
end
end
end FileHighLabelsDigits

-- Runs.HighLabelsWeights
section FileHighLabelsWeights
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.ABC.Witt

instance instDecidableEqCol [DecidableEq ι] (len : Entry ι → ℕ) :
    DecidableEq (Col len) :=
  @instDecidableEqSum Bool (Option ((e : Entry ι) × Fin (len e))) _ inferInstance

def weights (len : Entry ι → ℕ) (c : Bool → ℝ) (ω : ℝ) : Col len → ℝ
  | .inl i => c i
  | .inr _ => ω

variable {len : Entry ι → ℕ} {c : Bool → ℝ} {ω : ℝ}

@[simp] theorem weights_axis (i : Bool) : weights len c ω (axis i) = c i := rfl

@[simp] theorem weights_radix : weights len c ω radix = ω := rfl

@[simp] theorem weights_digit (e : Entry ι) (i : Fin (len e)) :
    weights len c ω (digit e i) = ω := rfl

theorem weights_pos (hc : ∀ i, 0 < c i) (hω : 0 < ω) :
    ∀ i, 0 < weights len c ω i := by rintro (i|_); exact hc i; exact hω

theorem weights_le (hc : ∀ i, c i ≤ 1) (hω : ω ≤ 1) :
    ∀ i, weights len c ω i ≤ 1 := by rintro (i|_); exact hc i; exact hω

theorem readPoly_degree (hω : 0 ≤ ω) (e : Entry ι) :
    Deg (weights len c ω) (len e * ω) (readPoly len e) := by
  by_cases h : len e = 0
  · have : IsEmpty (Fin (len e)) := by rw [h]; infer_instance
    simpa only [readPoly, Detect.digits, Fintype.sum_empty] using
      (Deg.zero (w:=weights len c ω) (d:=len e*ω) (R:=ℤ))
  · refine (Detect.digits_weight (θ:=radix) (z:=digit e) (w:=weights len c ω)
      (a:=ω) (fun _ => le_rfl) le_rfl hω).mono ?_
    rw [Nat.cast_sub (by omega : 1 ≤ len e), Nat.cast_one, weights_radix]
    exact le_of_eq (by ring)

def fiveCosts (c : Bool → ℝ) (v : Entry ι → ℝ) : Five → ℝ
  | coord i => c i
  | common => v divSlot
  | aux i => v (auxSlot i)

theorem fivePoly_degree (v : Entry ι → ℝ) (hω : 0 ≤ ω)
    (hv : ∀ e, len e * ω ≤ v e) (i : Five) :
    Deg (weights len c ω) (fiveCosts c v i) (fivePoly len i) := by
  cases i
  · exact Deg.X le_rfl
  · exact (readPoly_degree hω divSlot).mono (hv _)
  · exact (readPoly_degree hω _).mono (hv _)

def length (ω R : ℝ) := ⌈R / ω⌉₊ + 2

theorem length_pos (ω R : ℝ) : 0 < length ω R := by unfold length; omega

theorem length_cost (hω : 0 < ω) {R : ℝ} (hR : 0 ≤ R) :
    R + 2 * ω ≤ length ω R * ω ∧ length ω R * ω < R + 3 * ω := by
  have ha := (div_le_iff₀ hω).mp (Nat.le_ceil (R / ω))
  have hb := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hR hω.le)) hω
  rw [add_mul, div_mul_cancel₀ _ hω.ne'] at hb
  simp only [length, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> linarith

abbrev Index (L J : ℕ) := Fin (L+1) × Fin (J+1)

def exponent (L J B B' : ℕ) (i : Index L J) (j : Bool) : ℕ :=
  if j then i.2.val * B' else i.1.val * B

def grid (L J k l b B B' : ℕ) (t : MvPolynomial Bool ℤ) : Data (Index L J) where
  k i := if i then l else k
  b := b
  e := exponent L J B B'
  t := t

def remPoly (K : Type) [Field K] (len : Entry ι → ℕ) (i : ι) :=
  Detect.liftPoly K (readPoly len (remSlot i))

def quoPoly (K : Type) [Field K] (len : Entry ι → ℕ) (i : ι) :=
  Detect.liftPoly K (readPoly len (quoSlot i))

theorem movingWeights (K : Type) [Field K] {L J nx ny : ℕ}
    {l : Entry (Index L J) → ℕ} {rx ry cr cq : ℝ} (v : Entry (Index L J) → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hω : 0 ≤ ω)
    (hv : ∀ e, l e * ω ≤ v e) (hr : ∀ i, v (remSlot i) ≤ cr)
    (hq : ∀ i, v (quoSlot i) ≤ cq) (hx : rx ≤ nx) (hy : ry ≤ ny) :
    Detect.MovingWeights (axis false) (axis true) (fivePoly l)
      (remPoly K l) (quoPoly K l) (weights l c ω) (fiveCosts c v) rx ry cr cq nx ny := by
  have hd : (axis false : Col l) ≠ axis true := by simp [axis]
  have hve (e : Entry (Index L J)) : 0 ≤ v e := (mul_nonneg (Nat.cast_nonneg _) hω).trans (hv e)
  refine ⟨hd, ?_, ?_, fivePoly_degree _ hω hv,
    Detect.AxisCosts.standard hd rfl rfl hx hy, ?_, ?_⟩
  · rintro (i|_); exact hc i; exact hω
  · rintro (i|_|i)
    · exact hc i
    · exact hve divSlot
    · exact hve (auxSlot i)
  · intro i
    exact ((readPoly_degree hω (remSlot i)).mono ((hv _).trans (hr i))).map (Int.castRingHom K)
  · intro i
    exact ((readPoly_degree hω (quoSlot i)).mono ((hv _).trans (hq i))).map (Int.castRingHom K)

end Consecutive.HighLabels
end
end
end FileHighLabelsWeights

-- Runs.HighLabelsMoving
section FileHighLabelsMoving
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
variable {len : Entry ι → ℕ}

def witt (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (x : Col len → ℤ) :
    Col len → W p (m+1) K := fun i => x i

theorem read_witt (x : Col len → ℤ) (i : Five) :
    Detect.readAt (fivePoly len) (witt p m K x) i = (eval x (fivePoly len i) : W p (m+1) K) :=
  eval_liftPoly x _

theorem base_witt [CharP K p] (x : Col len → ℤ) :
    Detect.point (witt p m K x) = (fun i => (x i : K)) := by
  ext i
  unfold Detect.point witt
  rw [← W.base_apply, map_intCast, ← iterateFrobenius_def, map_intCast]

theorem witt_centers (x : Col len → ℤ) {a : Data ι} (h : a.Valid (raw x) (readAll x))
    (i : Bool) :
    block (inner (a.k i)) (Detect.readAt (fivePoly len) (witt p m K x) (coord i)) =
      Detect.readAt (fivePoly len) (witt p m K x) common *
      Detect.readAt (fivePoly len) (witt p m K x) (aux i) := by
  simp only [read_witt, eval_axis, map_block, ← Int.cast_mul]
  exact congrArg (Int.cast : ℤ → W p (m+1) K) (h.centers i)

theorem substitute_axes :
    (Detect.substitute (fivePoly len) : MvPolynomial Bool K →ₐ[K] _) =
      rename (axis (len := len)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [Detect.substitute, aeval_X, rename_X]
  simp [Detect.liftPoly, Detect.coords, fivePoly]

def mZero (len : Entry ι → ℕ) (b : ℕ) (t : MvPolynomial Bool ℤ) :
    MvPolynomial (Col len) ℤ :=
  readPoly len divSlot ^ b * rename axis t

theorem eval_mZero (x : Col len → ℤ) (b : ℕ) (t : MvPolynomial Bool ℤ) :
    eval x (mZero len b t) = readAll x divSlot ^ b * eval (raw x) t := by
  rw [mZero, map_mul, map_pow, eval_rename]
  rfl

theorem lift_mZero (b : ℕ) (t : MvPolynomial Bool ℤ) :
    Detect.liftPoly K (mZero len b t) =
      (Detect.liftPoly K (fivePoly len common))^b *
        Detect.substitute (fivePoly len) (Detect.liftPoly K t) := by
  rw [substitute_axes]
  simp only [mZero, fivePoly, Detect.liftPoly, map_mul, map_pow, map_rename]

omit [Fact p.Prime] in
theorem cast_ne_zero [CharP K p] {x : ℤ} (hx : x ≠ 0) (hp : x.natAbs < p) : (x:K) ≠ 0 := by
  intro h
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K p x).mp h)
  rw [Int.natAbs_natCast] at hdiv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv)

variable {L J k l b B B' : ℕ} {t : MvPolynomial Bool ℤ}
  {d : Entry (Index L J) → ℕ}

theorem witt_table [CharP K p] (x : Col d → ℤ)
    (h : (grid L J k l b B B' t).Valid (raw x) (readAll x)) (i : Index L J) :
    let y := Detect.point (witt p m K x)
    eval y (Detect.liftPoly K (fivePoly d common) ^ b) *
      eval y (Detect.monomialTable B B' (axis false) (axis true) i) =
    eval y (remPoly K d i) + eval y (Detect.substitute (fivePoly d) (Detect.liftPoly K t)) *
      eval y (quoPoly K d i) := by
  rw [base_witt]
  simp only [Detect.monomialTable, substitute_axes, remPoly, quoPoly, map_pow, map_mul,
    eval_X, eval_rename, eval_liftPoly]
  rw [show eval ((fun i => (x i : K)) ∘ axis) (Detect.liftPoly K t) =
    (eval (raw x) t : K) from eval_liftPoly (raw x) t]
  have hu := congrArg (Int.cast : ℤ → K) (h.table i)
  simp only [Data.left, Int.cast_add, Int.cast_mul, Int.cast_pow, grid, exponent, Bool.false_eq_true,
    ↓reduceIte] at hu
  rw [mul_assoc] at hu
  exact hu

theorem movingLabels [CharP K p] {Λ : Type} {S : Set (Col d → ℤ)} {T : Λ → Col d → ℤ}
    (hm : ∀ a, T a ∈ S) (hv : ∀ x ∈ S, (grid L J k l b B B' t).Valid (raw x) (readAll x))
    (hn : ∀ a, eval (T a) (mZero d b t) ≠ 0)
    (hp : ∀ a, (eval (T a) (mZero d b t)).natAbs < p)
    (δ : Λ → Bool → ℤ) (z : Bool → ℤ)
    (hd : ∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ))
    (hs : ∀ a i, raw (T a) i = z i + δ a i) :
    Detect.MovingLabels k l b B B' (axis false) (axis true) (fivePoly d)
      (Detect.liftPoly K t) (remPoly K d) (quoPoly K d)
      (witt p m K '' S) (fun a => witt p m K (T a)) := by
  refine ⟨fun a => Set.mem_image_of_mem _ (hm a), ?_, ?_, ?_, ?_, ⟨δ,fun i => z i,hd,?_⟩⟩
  · intro a
    rw [base_witt, ← lift_mZero, eval_liftPoly]
    exact cast_ne_zero (hn a) (hp a)
  · rintro _ ⟨x,hx,rfl⟩
    exact witt_centers x (hv x hx) false
  · rintro _ ⟨x,hx,rfl⟩
    exact witt_centers x (hv x hx) true
  · rintro _ ⟨x,hx,rfl⟩ i
    exact witt_table x (hv x hx) i
  · intro a i
    rw [read_witt, eval_axis, ← Int.cast_add, ← hs]
    rfl

end Consecutive.HighLabels
end
end
end FileHighLabelsMoving

-- Runs.HighLabelsFamily
section FileHighLabelsFamily
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open IntegerProbe

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
variable {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ}
  {h : Bool → ℕ} {θ : ℕ}

def node (X : Bool → ℕ) (u : Λ → Bool → ℤ) (l : Λ) (i : Bool) : ℤ :=
  (X i : ℤ) + u l i

def boxes (X : Bool → ℕ) (h : Bool → ℕ) (i : Bool) : Finset ℤ :=
  Finset.Icc ((X i:ℤ) - h i) ((X i:ℤ) + h i)

@[simp] theorem boxes_card (i : Bool) : (boxes X h i).card = 2*h i+1 := by
  rw [boxes,Int.card_Icc]
  omega

theorem boxes_small {ℓ : ℕ} (hℓ : ∀ i, 2*h i < ℓ) : Small (boxes X h) ℓ := by
  intro i v hv w hw
  rw [boxes,Finset.mem_Icc] at hv hw
  have := hℓ i
  omega

theorem spanCost_boxes (c : Bool → ℝ) (ω : ℝ) :
    spanCost (weights len c ω) axis (boxes X h) =
    (2*(h false:ℝ)+1)*c false + (2*(h true:ℝ)+1)*c true := by
  simp [spanCost]

structure Family (a : Data ι) (len : Entry ι → ℕ) (d : ℕ)
    (X : Bool → ℕ) (u : Λ → Bool → ℤ) (θ : ℕ) (x : Λ → Col len → ℤ) : Prop where
  length_pos : ∀ e, 0 < len e
  common : ∀ i, d ∣ Ratio.P (X i) (a.k i)
  shift : ∀ l i, |u l i| ≤ (a.k i : ℤ)
  coords : ∀ l, raw (x l) = node X u l
  entries : ∀ l, readAll (x l) = a.target (node X u l) d
  base : ∀ l, x l radix = (θ : ℤ)
  size : ∀ l e i, (x l (digit e i)).natAbs < θ

variable {x : Λ → Col len → ℤ}

theorem exists_family (hn : ∀ e, 0 < len e) (hθ : 0 < θ)
    (hD : ∀ i, d ∣ Ratio.P (X i) (a.k i))
    (hu : ∀ l i, |u l i| ≤ (a.k i : ℤ))
    (hv : ∀ l e, (a.target (node X u l) d e).natAbs < θ ^ len e) :
    ∃ x, Family a len d X u θ x := by
  choose x hx hbase hx' hb using fun l =>
    exists_target len hθ (node X u l) (a.target (node X u l) d) (hv l)
  exact ⟨x,hn,hD,hu,hx,hx',hbase,hb⟩

namespace Family

variable (F : Family a len d X u θ x)
include F

theorem valid (l : Λ) : a.Valid (raw (x l)) (readAll (x l)) := by
  rw [F.coords,F.entries]
  exact Data.valid_shift F.common (F.shift l)

theorem divisor (l : Λ) : readAll (x l) divSlot = d := by rw [F.entries,Data.target_divSlot]

theorem axes (hi : Function.Injective u) (hb : ∀ l i, |u l i| ≤ (h i : ℤ)) :
    Axes x axis (boxes X h) := by
  constructor
  · intro l i
    change raw (x l) i ∈ _
    rw [F.coords, node, boxes, Finset.mem_Icc]
    have := abs_le.mp (hb l i)
    omega
  · intro l l' he
    apply hi
    funext i
    have ha : raw (x l) i = raw (x l') i := congrFun he i
    rw [F.coords,F.coords,node,node] at ha
    exact add_left_cancel ha

theorem mZero_eq (l : Λ) :
    eval (x l) (mZero len a.b a.t) = (d : ℤ)^a.b * eval (node X u l) a.t := by
  rw [eval_mZero,F.divisor,F.coords]

theorem hit (hd : 0 < d) (ht : ∀ l, eval (node X u l) a.t ≠ 0) (l : Λ) :
    eval (x l) (mZero len a.b a.t) ≠ 0 := by
  rw [F.mZero_eq]
  exact mul_ne_zero (pow_ne_zero _ (by omega)) (ht l)

theorem lift_congr {ℓ : ℕ} (hp : ℓ.Prime) (hd : ¬ ℓ ∣ d) (s : ℕ) (l : Λ) (j : Col len) :
    x l j ≡ a.lift (ℓ^s) (x l) j [ZMOD (ℓ^s : ℕ)] :=
  (a.lift_cast_prime _ (F.valid l) (by rw [F.coords,F.entries]) hp hd j).symm

theorem lift_congr_one {ℓ s : ℕ} (hp : ℓ.Prime) (hd : ¬ ℓ ∣ d)
    (hs : 0 < s) (l : Λ) (j : Col len) :
    x l j ≡ a.lift (ℓ^s) (x l) j [ZMOD ℓ] :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ hs.ne')) (F.lift_congr hp hd s l j)

end Family

def group (a : Data ι) (x : Λ → Col len → ℤ) (S : Finset ℕ) (s : ℕ) :
    Set (Col len → ℤ) :=
  Set.range x ∪ {z | ∃ ℓ ∈ S, ∃ l, z = a.lift (ℓ^s) (x l)}

theorem Family.group_valid (F : Family a len d X u θ x) (S : Finset ℕ) (s : ℕ)
    (z : Col len → ℤ) (hz : z ∈ group a x S s) :
    a.Valid (raw z) (readAll z) := by
  rcases hz with ⟨l,rfl⟩ | ⟨ℓ,_,l,rfl⟩
  · exact F.valid _
  · exact a.lift_valid F.length_pos _ _

end Consecutive.HighLabels
end
end
end FileHighLabelsFamily

-- Runs.HighLabelsRank
section FileHighLabelsRank
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.Transcendence.PolyAction
open IntegerProbe Decode OAI.NumberTheory.ABC.Split

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {h : Bool → ℕ} {θ : ℕ}
  {w : Col len → ℝ} {j T J p ℓ s m : ℕ} {b Γ g C ρ : ℝ}

namespace Family

variable (F : Family a len d X u θ x)
  (hu : Function.Injective u) (hb : ∀ l i, |u l i| ≤ (h i : ℤ))
  (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1) (hs : spanCost w axis (boxes X h) ≤ b)
  (pl : Plan Γ g C b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
include F hu hb hw hs

theorem separated [Fact p.Prime] (hp : ∀ i, 2*h i < p) (m : ℕ) :
    Separated (fun l => center (witt p m (ZMod p) (x l))) w b := by
  have hh := ((F.axes hu hb).residue (fun i => (hw i).le) (boxes_small hp)).mono hs
  convert hh using 1
  ext l i
  exact congrFun (base_witt (m:=m) (p:=p) (K:=ZMod p) (x l)) i

include hw' pl hT hJ hj

theorem target_rank [DecidableEq ι] [DecidableEq Λ] [Fintype ι]
    (hd : 0 < d) (ht : ∀ l, eval (node X u l) a.t ≠ 0) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Bool × Λ × Mon (Col len) j) (Row (sets hw Γ g C T)) K,
      W * (full j (sets hw Γ g C T) (factor (mZero len a.b a.t) T J) x).map
        (Int.castRingHom K) = 1 :=
  (F.axes hu hb).full_rank hw hw' hs pl hT hJ hj (F.hit hd ht) K

theorem helper_rank [DecidableEq ι] [DecidableEq Λ] [Fintype Λ] [Fintype ι] [Fact ℓ.Prime]
    (hl : ∀ i, 2*h i < ℓ) (hd : ¬ ℓ ∣ d) (hs' : 0 < s)
    (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon (Col len) j) (Row (sets hw Γ g C T)) K,
      W * (difference j (sets hw Γ g C T) (factor (mZero len a.b a.t) T J)
        (fun l => a.lift (ℓ^s) (x l))).map (Int.castRingHom K) = 1 :=
  (F.axes hu hb).difference_rank hw hw' hs pl hT hJ hj (boxes_small hl)
    (F.lift_congr_one Fact.out hd hs') _ K

end Family

end Consecutive.HighLabels
end
end
end FileHighLabelsRank

-- Runs.HighLabelsPoints
section FileHighLabelsPoints
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {h : Bool → ℕ} {θ : ℕ} {S : Finset ℕ} {s : ℕ}

def points (a : Data ι) (x : Λ → Col len → ℤ) (S : Finset ℕ) (s : ℕ) :
    Option (↥S) × Λ → Col len → ℤ
  | (none,l) => x l
  | (some ℓ,l) => a.lift (ℓ.val ^ s) (x l)

@[simp] theorem points_target (l : Λ) : points a x S s (none,l) = x l := rfl
@[simp] theorem points_helper (ℓ : ↥S) (l : Λ) :
    points a x S s (some ℓ,l) = a.lift (ℓ.val ^ s) (x l) := rfl

theorem points_mem (r : Option (↥S) × Λ) :
    points a x S s r ∈ group a x S s := by
  rcases r with ⟨_|ℓ,l⟩
  · exact Or.inl ⟨l,rfl⟩
  · exact Or.inr ⟨ℓ.val,ℓ.property,l,rfl⟩

theorem points_range :
    Set.range (points a x S s) = group a x S s := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    exact points_mem _
  · rintro (⟨l,rfl⟩|⟨ℓ,hℓ,l,rfl⟩)
    · exact ⟨(none,l),rfl⟩
    · exact ⟨(some ⟨ℓ,hℓ⟩,l),rfl⟩

def prime (S : Finset ℕ) : Option (↥S) → ℕ
  | none => 1
  | some ℓ => ℓ.val

theorem prime_mem (i : Option (↥S)) (hi : i ≠ none) : prime S i ∈ S := by
  cases i with
  | none => exact (hi rfl).elim
  | some ℓ => exact ℓ.property

theorem Family.point_congr (F : Family a len d X u θ x)
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d)
    (i : Option (↥S)) (hi : i ≠ none) (l : Λ) (j : Col len) :
    (prime S i : ℤ)^s ∣ points a x S s (none,l) j - points a x S s (i,l) j := by
  cases i with
  | none => exact (hi rfl).elim
  | some ℓ =>
    obtain ⟨hp,hd⟩ := hP ℓ.val ℓ.property
    rw [← Int.natCast_pow]
    exact Int.modEq_iff_dvd.mp (F.lift_congr hp hd s l j).symm

end Consecutive.HighLabels
end
end
end FileHighLabelsPoints

-- Runs.HighLabelsScale
section FileHighLabelsScale
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

abbrev Rectangle (h : Bool → ℕ) := Fin (2*h false+1) × Fin (2*h true+1)

def offset (h : Bool → ℕ) (j : Rectangle h) (i : Bool) : ℤ :=
  ((if i then j.2.val else j.1.val : ℕ) : ℤ) - h i

theorem offset_bound (h : Bool → ℕ) (j : Rectangle h) (i : Bool) :
    |offset h j i| ≤ (h i : ℤ) := by
  have hx := j.1.isLt
  have hy := j.2.isLt
  cases i <;> simp only [offset, Bool.false_eq_true, ↓reduceIte, abs_le] <;> omega

theorem offset_injective (h : Bool → ℕ) : Function.Injective (offset h) := by
  intro a b e
  have hx := congrFun e false
  have hy := congrFun e true
  apply Prod.ext <;> apply Fin.ext
  · simpa [offset] using hx
  · simpa [offset] using hy

def base (ω M : ℝ) := ⌈exp (ω * M)⌉₊

theorem base_pos (ω M : ℝ) : 0 < base ω M := Nat.ceil_pos.mpr (exp_pos _)

variable {ω M E R : ℝ}

theorem base_cost (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E) :
    (base ω M : ℝ) + 1 ≤ exp (ω*(M+E)) := by
  have ha := Nat.ceil_lt_add_one (exp_pos (ω*M)).le
  have hb : (1:ℝ) ≤ exp (ω*M) := Real.one_le_exp (mul_nonneg hw hM)
  have hc := (log_le_iff_le_exp (by norm_num : (0:ℝ)<3)).mp hE
  rw [mul_add,exp_add]
  change (⌈exp (ω*M)⌉₊:ℝ)+1 ≤ _
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (exp_pos (ω*M)).le]

theorem digit_room (hw : 0 < ω) (hM : 0 < M) {n : ℕ}
    (hn : R + 2 * ω ≤ n * ω) {z : ℤ} (hz : |(z:ℝ)| ≤ exp ((R+ω)*M)) :
    z.natAbs < base ω M ^ n := by
  have hu : exp ((R+ω)*M) < exp ((n * ω)*M) := by
    exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hM)
  rw [mul_assoc,exp_nat_mul] at hu
  have hv : exp (ω*M) ≤ (base ω M : ℝ) := Nat.le_ceil _
  have ht : |(z:ℝ)| < (base ω M : ℝ)^n :=
    hz.trans_lt (hu.trans_le (pow_le_pow_left₀ (exp_pos _).le hv _))
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at ht
  exact_mod_cast ht

theorem room (hw : 0 < ω) (hM : 0 < M) (hR : 0 ≤ R) {z : ℤ}
    (hz : |(z:ℝ)| ≤ exp ((R+ω)*M)) :
    z.natAbs < base ω M ^ length ω R :=
  digit_room hw hM (length_cost hw hR).1 hz

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {w : Bool → ℝ}

theorem Family.target_height (F : Family a len d X u (HighLabels.base ω M) x)
    (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E)
    (hx : ∀ l i, |(node X u l i : ℝ)|+1 ≤ exp (w i*(M+E)))
    (l : Λ) (i : Col len) :
    |(x l i:ℝ)|+1 ≤ exp (weights len w ω i * (M+E)) := by
  rcases i with i | _ | ⟨e,i⟩
  · change |(raw (x l) i:ℝ)|+1 ≤ exp (w i*(M+E))
    rw [F.coords]
    exact hx l i
  · change |(x l radix:ℝ)|+1 ≤ exp (ω*(M+E))
    rw [F.base,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact base_cost hw hM hE
  · refine le_trans ?_ (base_cost hw hM hE)
    apply add_le_add_left
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (F.size l e i).le

theorem Family.target_small {H K : ℝ} (F : Family a len d X u (HighLabels.base ω M) x)
    (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E)
    (hx : ∀ l i, |(node X u l i : ℝ)|+1 ≤ exp (w i*(M+E)))
    (h₁ : ∀ i, w i * (M+E) ≤ 2*H/K) (h₂ : ω*(M+E) ≤ 2*H/K)
    (l : Λ) (i : Col len) : |(x l i:ℝ)| ≤ exp (2*H/K) := by
  refine le_trans (le_add_of_nonneg_right zero_le_one)
    ((F.target_height hw hM hE hx l i).trans (exp_le_exp.mpr ?_))
  rcases i with i|_
  · exact h₁ i
  · exact h₂

end Consecutive.HighLabels
end
end
end FileHighLabelsScale

-- Runs.HighLabelsEntries
section FileHighLabelsEntries
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

theorem natAbs_real (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem natAbs_mono {x y : ℤ} (h : x.natAbs ≤ y.natAbs) : |(x:ℝ)| ≤ |(y:ℝ)| := by
  rw [← natAbs_real, ← natAbs_real]
  exact Nat.cast_le.mpr h

theorem block_natAbs_le {k : ℕ} (z : ℤ) :
    (block (WittGrid.inner k) z).natAbs ≤ (z.natAbs+2*k)^(4*k+1) := by
  have hc : (WittGrid.inner k).card = 4*k+1 := by rw [WittGrid.inner,Int.card_Icc]; omega
  change Int.natAbsHom (∏ i ∈ WittGrid.inner k, (z+i)) ≤ _
  rw [map_prod,← hc]
  apply Finset.prod_le_pow_card
  intro i hi
  rw [WittGrid.inner, Finset.mem_Icc] at hi
  apply (Int.natAbs_add_le ..).trans
  omega

theorem block_bound {k : ℕ} (z : ℤ) {H : ℝ}
    (h : |(z:ℝ)| + 2*k ≤ exp H) :
    |((block (WittGrid.inner k) z:ℤ):ℝ)| ≤ exp ((4*k+1)*H) := by
  rw [← natAbs_real]
  apply (Nat.cast_le.mpr (block_natAbs_le z (k:=k))).trans
  have he : ((↑(4*k+1:ℕ)):ℝ) = 4*k+1 := by push_cast; rfl
  rw [← he, exp_nat_mul, Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  push_cast
  rw [natAbs_real]
  exact h

theorem node_bound {k X : ℕ} {u : ℤ} (hk : 0 < k) (h : 3*k+1 ≤ X) (hu : |u| ≤ k) :
    |(((X:ℤ)+u:ℤ):ℝ)| + 2*k ≤ exp (2*log X) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have h3 : |(X:ℤ)+u|+2*k ≤ 2*X := by
    rw [abs_le] at hu
    have ha : (0:ℤ) ≤ X + u := by omega
    rw [abs_of_nonneg ha]
    omega
  have h4 := (Int.cast_le (R:=ℝ)).mpr h3
  push_cast at h4
  rw [two_mul (log (X:ℝ)),exp_add,exp_log hx]
  push_cast
  exact h4.trans (mul_le_mul_of_nonneg_right h2 hx.le)

theorem aux_amount {k X : ℕ} {u : ℤ} {U M : ℝ}
    (hk : 0 < k) (h : 3*k+1 ≤ X) (hu : |u| ≤ k)
    (hU : (k:ℝ)*log X ≤ U*M) :
    |((block (WittGrid.inner k) ((X:ℤ)+u):ℤ):ℝ)| ≤ exp (10*U*M) := by
  apply (block_bound _ (node_bound hk h hu)).trans (exp_le_exp.mpr ?_)
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hx := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ k by exact_mod_cast hk) hl
  linarith

variable {a : Data ι} {z : Bool → ℤ} {D : ℕ} {R M : ℝ}

theorem left_bound {H : Bool → ℝ} (hd : (D : ℝ) ≤ exp R)
    (hz : ∀ i, |(z i:ℝ)| ≤ exp (H i)) (a : Data ι) (i : ι) :
    |(a.left z D i:ℝ)| ≤ exp (a.b*R+a.e i false*H false+a.e i true*H true) := by
  simp only [Data.left,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ _), exp_add,exp_nat_mul]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _)
      (pow_le_pow_left₀ (abs_nonneg _) (hz false) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (hz true) _) (by positivity) (by positivity)

theorem raw_target_bound {X : Bool → ℕ} {u : Bool → ℤ} {U : ℝ} {R : Entry ι → ℝ}
    (hm : 0 ≤ M) (hd : log D ≤ R divSlot * M)
    (hk : ∀ i, 0 < a.k i)
    (hx : ∀ i, 3*a.k i+1 ≤ X i)
    (hu : ∀ i, |u i| ≤ a.k i)
    (hU : ∀ i, (a.k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hq : ∀ i, a.b * (R divSlot * M) +
      a.e i false * (2*log (X false)) + a.e i true * (2*log (X true)) ≤ R (quoSlot i)*M)
    (ht : eval (fun i => (X i:ℤ)+u i) a.t ≠ 0)
    (hr : ∀ i, |(eval (fun j => (X j:ℤ)+u j) a.t:ℝ)| ≤ exp (R (remSlot i)*M)) :
    ∀ e, |(a.target (fun i => (X i:ℤ)+u i) D e:ℝ)| ≤ exp (R e*M) := by
  have hdiv : (D : ℝ) ≤ exp (R divSlot*M) := by
    by_cases hD : D = 0
    · rw [hD,Nat.cast_zero]; exact (exp_pos _).le
    · exact (log_le_iff_le_exp (by positivity)).mp hd
  rintro (_|i|⟨i,j⟩)
  · change |((D:ℤ):ℝ)| ≤ _
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hdiv
  · apply (natAbs_mono (a.target_aux_bound _ D i)).trans
    exact (aux_amount (hk i) (hx i) (hu i) (hU i)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ha i) hm))
  · cases i
    · exact (natAbs_mono (a.target_rem_bound _ D j ht).le).trans (hr j)
    · apply (natAbs_mono (a.target_quo_bound _ D j)).trans
      refine (left_bound (H:=fun i => 2*log (X i)) hdiv ?_ a j).trans (exp_le_exp.mpr (hq j))
      intro i
      exact le_trans (le_add_of_nonneg_right (by positivity)) (node_bound (hk i) (hx i) (hu i))

end Consecutive.HighLabels
end
end
end FileHighLabelsEntries

-- Runs.HighLabelsTarget
section FileHighLabelsTarget
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

variable {Λ : Type} {a : Data ι} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {D : ℕ}
  {ω M U g : ℝ} {R : Entry ι → ℝ}

theorem exists_family_at_scale (hω : 0 < ω) (hM : 0 < M) (hR : ∀ e, 0 ≤ R e)
    (hD : ∀ i, D ∣ Ratio.P (X i) (a.k i)) (hd : log D ≤ R divSlot * M)
    (hk : ∀ i, 0 < a.k i)
    (hx : ∀ i, 3*a.k i+1 ≤ X i)
    (hu : ∀ l i, |u l i| ≤ a.k i)
    (hU : ∀ i, (a.k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hq : ∀ i, a.b * (R divSlot * M) +
      a.e i false * (2*log (X false)) + a.e i true * (2*log (X true)) ≤ R (quoSlot i)*M)
    (ht : ∀ l, eval (node X u l) a.t ≠ 0)
    (hr : ∀ l i, |(eval (node X u l) a.t:ℝ)| ≤ exp ((R (remSlot i)+ω)*M)) :
    ∃ x, Family a (fun e => length ω (R e)) D X u (base ω M) x := by
  refine exists_family (fun _ => length_pos ..) (base_pos ..) hD hu (fun l e => ?_)
  apply room hω hM (hR e)
  let R' : Entry ι → ℝ
    | some (.inr (false,i)) => R (remSlot i)+ω
    | e => R e
  have hb : ∀ e, R' e ≤ R e+ω := by
    rintro (_|i|⟨i,j⟩)
    · exact le_add_of_nonneg_right hω.le
    · exact le_add_of_nonneg_right hω.le
    cases i
    · exact le_rfl
    · exact le_add_of_nonneg_right hω.le
  refine (raw_target_bound (X:=X) (R:=R') (a:=a) hM.le hd hk hx (hu l) hU ha hq (ht l)
    (hr l) e).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hb e) hM.le))

variable {L J k l b B B' : ℕ} {t : MvPolynomial Bool ℤ}

theorem powers_budget {d c : ℝ} (hm : 0 ≤ M) (hg : 0 ≤ g)
    (hx : B * log (X false) ≤ g*M) (hy : B' * log (X true) ≤ g*M)
    (h : b*d + 2*((L:ℝ)+J)*g ≤ c) (i : Index L J) :
    b * (d*M) + (exponent L J B B' i false:ℝ) * (2*log (X false)) +
      (exponent L J B B' i true:ℝ) * (2*log (X true)) ≤ c*M := by
  have hi : (i.1.val:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ i.1.isLt)
  have hj : (i.2.val:ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
  have ha := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg i.1.val)).trans
    (mul_le_mul_of_nonneg_right hi (mul_nonneg hg hm))
  have hb := (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg i.2.val)).trans
    (mul_le_mul_of_nonneg_right hj (mul_nonneg hg hm))
  simp only [exponent, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right h hm]

theorem exists_grid_family {R : Entry (Index L J) → ℝ}
    (hω : 0 < ω) (hM : 0 < M) (hR : ∀ e, 0 ≤ R e)
    (hD : ∀ i, D ∣ Ratio.P (X i) ((grid L J k l b B B' t).k i))
    (hd : log D ≤ R divSlot*M)
    (hk : ∀ i, 0 < (grid L J k l b B B' t).k i)
    (hx : ∀ i, 3*(grid L J k l b B B' t).k i+1 ≤ X i)
    (hu : ∀ r i, |u r i| ≤ (grid L J k l b B B' t).k i)
    (hU : ∀ i, ((grid L J k l b B B' t).k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hg : 0 ≤ g) (hx' : B * log (X false) ≤ g*M) (hy' : B' * log (X true) ≤ g*M)
    (hq : ∀ i, b*R divSlot + 2*((L:ℝ)+J)*g ≤ R (quoSlot i))
    (ht : ∀ r, eval (node X u r) t ≠ 0)
    (hr : ∀ r i, |(eval (node X u r) t:ℝ)| ≤ exp ((R (remSlot i)+ω)*M)) :
    ∃ x, Family (grid L J k l b B B' t) (fun e => length ω (R e)) D X u (base ω M) x :=
  exists_family_at_scale hω hM hR hD hd hk hx hu hU ha
    (fun i => powers_budget hM.le hg hx' hy' (hq i) i) ht hr

end Consecutive.HighLabels
end
end
end FileHighLabelsTarget

-- Runs.HighLabelsSmall
section FileHighLabelsSmall
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real IntegerProbe OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

structure Bound (a : Data ι) (len : Entry ι → ℕ) (c : Bool → ℝ) (C : ℝ) : Prop where
  one : 1 ≤ C
  pos : ∀ i, 0 < a.k i
  axes : ∀ i, 0 < c i
  sides : ∀ i, (a.k i:ℝ)*c i ≤ C
  left : ∀ i, a.b + a.e i false*c false + a.e i true*c true ≤ C
  deg : Deg c C a.t
  digits : ∀ e, (len e:ℝ) ≤ C

structure SmallLift (a : Data ι) (c : Bool → ℝ) (N : ℕ) (r : ℝ) : Prop where
  large : 2 ≤ N
  widths : ∀ i, 2*a.k i ≤ N
  positive : 1 ≤ r
  log : Real.log N ≤ r
  small : ∀ i, 3*Real.log N ≤ c i * r
  coeff : ‖a.t‖ ≤ exp r

variable {a : Data ι} {len : Entry ι → ℕ} {c : Bool → ℝ}
  {C r E ω : ℝ} {N : ℕ}

theorem small_abs (N : ℕ) [NeZero N] (z : ℤ) : |(small N z:ℝ)| ≤ N := by
  rw [← natAbs_real]
  exact Nat.cast_le.mpr (small_lt _).le

theorem multiple_abs (N : ℕ) [NeZero N] (z D : ℤ) : |(multiple N D z:ℝ)| ≤ (N:ℝ)^2 := by
  rw [← natAbs_real,← Nat.cast_pow]
  exact Nat.cast_le.mpr (multiple_lt ..).le

namespace SmallLift

variable (s : SmallLift a c N r)
include s

theorem r_nonneg : 0 ≤ r := zero_le_one.trans s.positive

theorem n_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.large)

theorem n_le : (N : ℝ) ≤ exp r := (log_le_iff_le_exp s.n_pos).mp s.log

theorem axis_bound (D z : ℤ) (i : Bool) :
    |(multiple N D z:ℝ)| + 2*a.k i ≤ exp (c i*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast s.large
  have hw : 2*(a.k i:ℝ) ≤ N := by exact_mod_cast s.widths i
  refine le_trans (add_le_add (multiple_abs N z D) hw) (le_trans ?_ (exp_le_exp.mpr (s.small i)))
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul, exp_log s.n_pos]
  nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right hn s.n_pos.le, s.n_pos]

theorem axis_height (h : Bound a len c C) (D z : ℤ) (i : Bool) :
    |(multiple N D z:ℝ)| + 1 ≤ exp (c i*r) := by
  apply le_trans _ (s.axis_bound D z i)
  gcongr
  have := h.pos i
  exact_mod_cast (show 1 ≤ 2*a.k i by omega)

theorem t_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) :
    |(eval (fun j => multiple N D (z j)) a.t:ℝ)| ≤ exp (r + C*r) := by
  have hm := translate_coeff_bound
    (translate_bound h.deg s.r_nonneg (fun i => s.axis_height h D (z i) i) s.coeff) 0
  rw [← constantCoeff_translate]
  exact hm

theorem left_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    |(a.left (fun j => multiple N D (z j)) (HighLabels.small N D) i:ℝ)| ≤ exp (C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hz (j) : |(multiple N D (z j):ℝ)| ≤ exp (c j*r) :=
    (le_add_of_nonneg_right zero_le_one).trans (s.axis_height h _ _ _)
  have hd : ((D : ZMod N).val : ℝ) ≤ exp r :=
    (Nat.cast_le.mpr (ZMod.val_lt _).le).trans s.n_le
  refine (left_bound hd hz a i).trans (exp_le_exp.mpr ?_)
  convert mul_le_mul_of_nonneg_right (h.left i) s.r_nonneg using 1
  ring

theorem aux_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : Bool) :
    |(a.helper N z D (auxSlot i):ℝ)| ≤ exp (5*C*r) := by
  apply (natAbs_mono (Int.natAbs_ediv_le_natAbs
    (block (WittGrid.inner (a.k i)) (multiple N D (z i))) (HighLabels.small N D))).trans
  apply (block_bound _ (s.axis_bound _ _ _)).trans (exp_le_exp.mpr ?_)
  have h1 := mul_le_mul_of_nonneg_left (h.sides i) (by norm_num : (0:ℝ) ≤ 5)
  have h2 := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ a.k i by exact_mod_cast h.pos i) (h.axes i).le
  linarith only [mul_le_mul_of_nonneg_right h1 s.r_nonneg,
    mul_le_mul_of_nonneg_right h2 s.r_nonneg]

theorem rem_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    |(a.helper N z D (remSlot i):ℝ)| ≤ exp (5*C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hc := mul_le_mul_of_nonneg_right h.one s.r_nonneg
  have hl := s.left_height h z D i
  have ht := mul_le_mul (s.t_height h z D)
    ((small_abs N (a.quot z D i)).trans s.n_le) (abs_nonneg _) (exp_pos _).le
  rw [← exp_add, ← abs_mul] at ht
  unfold Data.helper Data.fill
  rw [Int.cast_sub,Int.cast_mul]
  apply (abs_sub ..).trans
  refine (add_le_add hl ht).trans ?_
  have ha : exp (C*r) ≤ exp (r+C*r+r) :=
    exp_le_exp.mpr (by linarith only [s.r_nonneg])
  apply le_trans (add_le_add_left ha _)
  rw [← two_mul]
  have hb := (show (2:ℝ) ≤ exp r by linarith only [Real.add_one_le_exp r, s.positive])
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hc,s.r_nonneg]

theorem entry_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (e : Entry ι) :
    |(a.helper N z D e:ℝ)| ≤ exp (5*C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hb : (N:ℝ) ≤ exp (5*C*r) :=
    s.n_le.trans (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg,
      s.r_nonneg]))
  rcases e with _|i|⟨i,j⟩
  · exact (small_abs N D).trans hb
  · exact s.aux_height h _ _ _
  · cases i
    · exact s.rem_height h _ _ _
    · exact (small_abs N _).trans hb

end SmallLift

end Consecutive.HighLabels
end
end
end FileHighLabelsSmall

-- Runs.HighLabelsHeight
section FileHighLabelsHeight
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

variable {a : Data ι} {len : Entry ι → ℕ} {c : Bool → ℝ}
  {C r E ω : ℝ} {N : ℕ}

theorem digit_term (hN : (N:ℝ) ≤ exp r) (hr : 1 ≤ r)
    (hC : 1 ≤ C) {n : ℕ} (hn : (n:ℝ) ≤ C) :
    (n:ℝ) * (N:ℝ)^n ≤ exp (5*C*r) := by
  have h1 : (n:ℝ) ≤ exp n := by linarith only [add_one_le_exp (n:ℝ)]
  have h2 : 0 ≤ r := zero_le_one.trans hr
  have h3 : C ≤ C*r := by simpa using mul_le_mul_of_nonneg_left hr (zero_le_one.trans hC)
  refine (mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hN n) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [hn,h3,mul_le_mul_of_nonneg_right hn h2,hC]

namespace SmallLift

variable (s : SmallLift a c N r)
include s

theorem digit_cost (h : Bound a len c C) (x : Col len → ℤ) (e : Entry ι)
    (i : Fin (len e)) :
    |(a.lift N x (digit e i):ℝ)| + 1 ≤ exp ((5*C+3)*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  let D := readAll x divSlot
  let z' := fun j => multiple N D (raw x j)
  let v' := a.helper N (raw x) D
  have ht := (Nat.cast_le (α:=ℝ)).mpr
    (update_digit_le (N:=N) (x:=x) (z':=z') (v':=v') e i)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,natAbs_real] at ht
  have hu : (N:ℝ) ≤ exp (5*C*r) :=
    s.n_le.trans (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg, s.r_nonneg]))
  have hv : |(v' e:ℝ)| ≤ exp (5*C*r) := s.entry_height h _ _ _
  have hn := digit_term s.n_le s.positive h.one (h.digits e)
  have he : 1 ≤ exp (5*C*r) := le_trans (by exact_mod_cast (show 1 ≤ N by
    have := s.large; omega)) hu
  have h4 : (4:ℝ) ≤ exp (3*r) := by linarith only [add_one_le_exp (3*r),s.positive]
  change |(update N x z' v' (digit e i):ℝ)| + 1 ≤ _
  rw [add_mul,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (exp_pos _).le)
  linarith only [ht,hu,hv,hn,he]

theorem height (h : Bound a len c C) (hE : r ≤ E) (hω : (5*C+3)*r ≤ ω*E)
    (x : Col len → ℤ) (i : Col len) :
    |(a.lift N x i:ℝ)| + 1 ≤ exp (weights len c ω i * E) := by
  rcases i with i | _ | ⟨e,i⟩
  · exact (s.axis_height h _ _ i).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hE (h.axes i).le))
  · have : NeZero N := ⟨by have := s.large; omega⟩
    have h₁ : |(a.lift N x radix:ℝ)| ≤ exp r := (small_abs N (x radix)).trans s.n_le
    have h₂ := Real.one_le_exp s.r_nonneg
    have h₃ : (2:ℝ) ≤ exp r := by linarith only [Real.add_one_le_exp r,s.positive]
    have h₄ : exp r * exp r ≤ exp (ω*E) := by
      rw [← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg,s.r_nonneg,hω]
    rw [weights_radix]
    exact le_trans (by linarith only [h₁,h₂]) ((mul_le_mul_of_nonneg_right h₃
      (exp_pos _).le).trans h₄)
  · exact (s.digit_cost h _ _ _).trans (exp_le_exp.mpr hω)

theorem tiny (h : Bound a len c C) (hE : r ≤ E) (hω : (5*C+3)*r ≤ ω*E)
    (hc : ∀ i, c i ≤ 1) (hw : ω ≤ 1)
    (x : Col len → ℤ) (i : Col len) : |(a.lift N x i:ℝ)| ≤ exp E := by
  apply le_trans (le_add_of_nonneg_right zero_le_one)
  apply (s.height h hE hω x i).trans (exp_le_exp.mpr ?_)
  exact mul_le_of_le_one_left (s.r_nonneg.trans hE) (weights_le hc hw _)

end SmallLift

end Consecutive.HighLabels
end
end
end FileHighLabelsHeight
