import Conjectures.Bsd.ShaAvJetsComplete.M02cGreen
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
Divisor calculus, height, and adelicCost for ShaAvJetsComplete.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/Place/Divisor.lean
  OAI/NumberTheory/RankCircuits/Place/API.lean (adelicCost)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- Radius data: allowed log-norms indexed by places. -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, letI : Fact v.1.val.Prime := ⟨v.1.property⟩; ∃ x : K, ‖v.2 x‖ = exp (val (.fin v))

namespace Divisor

section
omit [NumberField K]

instance : CoeFun (Divisor K) fun _ => Place K → ℝ := ⟨val⟩

lemma injective : Function.Injective (α := Divisor K) val := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {a b : Divisor K} (h : ∀ v, a v = b v) : a = b :=
  injective (funext h)

instance : Zero (Divisor K) := ⟨{
  val := fun _ => 0
  cofinite := by simp
  consistent := by simp
  realized := fun _ => ⟨1, by simp⟩
}⟩

instance : Add (Divisor K) := ⟨fun a b => {
  val := fun v => a v + b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    obtain ⟨x, hx⟩ := a.realized v
    obtain ⟨y, hy⟩ := b.realized v
    exact ⟨x * y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    obtain ⟨x, hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

variable (a b : Divisor K) (v : Place K)
@[simp] lemma zero_apply : (0 : Divisor K) v = 0 := rfl
@[simp] lemma add_apply : (a + b) v = a v + b v := rfl
@[simp] lemma neg_apply : (-a) v = -a v := rfl

instance : AddCommGroup (Divisor K) :=
  { nsmul := nsmulRec, zsmul := zsmulRec, zero_add := by intro a; apply ext; intro v; simp, add_zero := by intro a; apply ext; intro v; simp, add_assoc := by intro a b c; apply ext; intro v; simp [add_assoc], add_comm := by intro a b; apply ext; intro v; simp [add_comm], neg_add_cancel := by intro a; apply ext; intro v; simp }

def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply : eval v a = a v := rfl
@[simp] lemma sub_apply : (a - b) v = a v - b v := map_sub (eval v) a b
@[simp] lemma nsmul_apply (n : ℕ) : (n • a) v = n • a v := map_nsmul (eval v) n a
@[simp] lemma zsmul_apply (n : ℤ) : (n • a) v = n • a v := map_zsmul (eval v) n a
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) f s

instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩

instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h | h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h | h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ => rfl) .rfl

lemma le_iff : a ≤ b ↔ ∀ v, a v ≤ b v := .rfl
@[simp] lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl
@[simp] lemma inf_apply : (a ⊓ b) v = min (a v) (b v) := rfl

lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  have hv : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    have he := congrArg (fun f : AbsoluteValue K ℝ => f (w.1.val : K)) h
    change ‖σ (w.1.val : K)‖ = (letI : Fact w.1.val.Prime := ⟨w.1.property⟩; ‖w.2 (w.1.val : K)‖) at he
    rw [map_natCast, Complex.norm_natCast] at he
    refine he.trans ?_
    letI : Fact w.1.val.Prime := ⟨w.1.property⟩
    rw [map_natCast, Pl.cp_norm_p]
  have hgt : (1 : ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' hv

/-- The predicate that the divisor covers an element. -/
def Cost (a : Divisor K) (x : K) : Prop := ∀ v : Place K, v.abs x ≤ exp (a v)

@[simp] lemma cost_zero : a.Cost 0 := fun v => by rw [map_zero]; positivity
@[simp] lemma cost_neg {x : K} : a.Cost (-x) ↔ a.Cost x := by simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : a.Cost x) (hle : a ≤ b) :
    b.Cost x := fun v => (h v).trans (exp_le_exp.mpr (hle v))

lemma Cost.mul {a b : Divisor K} {x y : K} (hx : a.Cost x) (hy : b.Cost y) :
    (a + b).Cost (x * y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le

end

def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by simp [psum]
  map_add' a b := Pl.psum_add a.cofinite b.cofinite

/-- Degree, divided by [K:Q]. -/
def deg (a : Divisor K) : ℝ := degree a

lemma deg_def (a : Divisor K) : a.deg = psum a := rfl
@[simp] lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl
@[simp] lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree
@[simp] lemma deg_add (a b : Divisor K) : (a + b).deg = a.deg + b.deg := map_add degree a b
@[simp] lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a
@[simp] lemma deg_sub (a b : Divisor K) : (a - b).deg = a.deg - b.deg := map_sub degree a b
@[simp] lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (deg (K := K)) :=
  fun a b h => Pl.psum_mono a.cofinite b.cofinite h

/-- Log absolute value. Sends zero to zero. -/
def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := Pl.cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl
@[simp] lemma prin_zero : prin (0 : K) = 0 := by apply ext; intro v; simp [prin_apply]
@[simp] lemma prin_one : prin (1 : K) = 0 := by apply ext; intro v; simp [prin_apply]
@[simp] lemma prin_neg (x : K) : prin (-x) = prin x := by apply ext; intro v; simp [prin_apply]
@[simp] lemma prin_inv (x : K) : prin (x⁻¹) = -prin x := by apply ext; intro v; simp [prin_apply]
@[simp] lemma prin_pow (x : K) (n : ℕ) : prin (x ^ n) = n • prin x := by
  apply ext; intro v; simp [prin_apply, log_pow]

lemma prin_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : prin (x * y) = prin x + prin y := by
  apply ext; intro v
  rw [prin_apply, map_mul, log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : a.Cost x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp (v.abs.pos hx)).symm

lemma cost_prin (x : K) : (prin x).Cost x := by
  classical
  exact if hx : x = 0 then by simp [hx] else (cost_iff hx).mpr le_rfl

@[simp] lemma deg_prin (x : K) : (prin x).deg = 0 := Pl.psum_log x

lemma Cost.deg_nonneg {a : Divisor K} {x : K} (h : a.Cost x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  simpa using deg_mono ((cost_iff hx).mp h)

def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (Pl.cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ | v) (τ | w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩

/-- Archimedean twist. -/
def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := by apply ext; intro v; cases v <;> rfl
  map_add' x y := by apply ext; intro v; cases v <;> simp [arch']

@[simp] lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl
@[simp] lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v; cases v <;> simp [h]

@[simp] lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, Pl.psum_finite ∅ (by simp)]
  simp only [Finset.sum_empty, add_zero, arch_arch, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hc : (Fintype.card (Arch K) : ℝ) = (Module.finrank ℚ K : ℝ) := by
    change (Fintype.card (K →+* ℂ) : ℝ) = _
    exact_mod_cast (NumberField.Embeddings.card K ℂ)
  rw [hc, mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne')]

lemma cost_arch {r : ℝ} {x : K} :
    (arch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨Pl.integral_of_fin fun p v => by
      letI : Fact p.val.Prime := ⟨p.property⟩
      have := h (.fin ⟨p, v⟩)
      simpa [Pl.place_fin_abs] using this, fun σ => h (.arch σ)⟩
  · rintro ⟨hx, h⟩ (σ | v)
    · exact h σ
    · letI : Fact v.1.val.Prime := ⟨v.1.property⟩
      rw [arch_fin, exp_zero]
      exact Pl.finEmb_norm_le_one v.2 ⟨x, hx⟩

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, a.Cost (x i)) :
    (a + arch (log s.card)).Cost (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl | hne
  · simp
  rintro (σ | v)
  · rw [add_apply, arch_arch, Pl.place_arch_abs, map_sum, exp_add,
      exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    rw [add_apply, arch_fin, add_zero, Pl.place_fin_abs, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (Pl.place_fin_abs v _).ge.trans (hx i hi (.fin v))

lemma Cost.add {a : Divisor K} {x y : K} (hx : a.Cost x) (hy : a.Cost y) :
    (a + arch (log 2)).Cost (x + y) := by
  simpa using cost_sum Finset.univ ![x, y] (by intro i _; fin_cases i <;> assumption)

/-- Smallest nonnegative divisor covering x. -/
def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right
lemma cost_bill (x : K) : (bill x).Cost x := (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · simpa [hx] using ha
  exact (cost_iff hx).mp h

@[simp] lemma bill_zero : bill (0 : K) = 0 := by simp [bill]
@[simp] lemma bill_one : bill (1 : K) = 0 := by simp [bill]
@[simp] lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill]

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply ext; intro v
  simp [bill]
  rcases le_total (prin x v) 0 with h | h <;> simp [h]

@[simp] lemma bill_pow (x : K) (n : ℕ) : bill (x ^ n) = n • bill x := by
  apply ext; intro v
  simp [bill, nsmul_eq_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma bill_mul_le (x y : K) : bill (x * y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (v.abs x) := by
  simp [bill, prin_apply, posLog, max_comm]

lemma log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _ | n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)

lemma bill_natCast (n : ℕ) : bill (n : K) = arch (log n) := by
  apply ext; intro v
  cases v with
  | arch σ => simp [bill, prin_apply, Pl.place_arch_abs, log_nat_nonneg]
  | fin v =>
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    rw [bill_apply, Pl.place_fin_abs, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using Pl.finEmb_norm_le_one v.2 n)

end Divisor

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (Module.finrank ℚ K)) ^ 2 + rdLog K

end Conjectures.Bsd.ShaAvJetsComplete
