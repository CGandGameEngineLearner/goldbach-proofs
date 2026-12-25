import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M03S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Divisor ====
section
section

noncomputable section



namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

/-- Radius data: allowed log-norms indexed by places. -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, Place.abs v = Place.abs w → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (val (.fin v))

namespace Divisor

section
omit [NumberField K]

instance : CoeFun (Divisor K) fun _ => Place K → ℝ := ⟨val⟩

lemma injective : Function.Injective (α := Divisor K) val := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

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
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x*y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

variable (a b : Divisor K) (v : Place K)
lemma zero_apply : (0 : Divisor K) v = 0 := rfl
lemma add_apply : (a+b) v = a v + b v := rfl
lemma neg_apply : (-a) v = -a v := rfl

instance : AddCommGroup (Divisor K) :=
  { nsmul := nsmulRec, zsmul := zsmulRec,
    zero_add := fun a => Divisor.ext fun v => (by change 0 + a v = a v; ring), add_zero := fun a => Divisor.ext fun v => (by change a v + 0 = a v; ring), add_assoc := fun a b c => Divisor.ext fun v => (by change a v + b v + c v = a v + (b v + c v); ring), add_comm := fun a b => Divisor.ext fun v => (by change a v + b v = b v + a v; ring),
    neg_add_cancel := fun a => Divisor.ext fun v => (by change -a v + a v = 0; ring) }

def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_apply : eval v a = a v := rfl

lemma sub_apply : (a-b) v = a v - b v := map_sub (eval v) a b
lemma nsmul_apply (n : ℕ) : (n • a) v = n • a v := map_nsmul (eval v) n a
lemma zsmul_apply (n : ℤ) : (n • a) v = n • a v := map_zsmul (eval v) n a
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) f s

instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩

instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ => rfl) .rfl

lemma le_iff : a ≤ b ↔ ∀ v, a v ≤ b v := .rfl

lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl
lemma inf_apply : (a ⊓ b) v = min (a v) (b v) := rfl

lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  have : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    simpa [Place.arch_abs, Place.fin_abs, cp_norm_p] using congrArg (fun a : AbsoluteValue K ℝ => a (w.1.val : K)) h
  have hgt : (1:ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' this

/-- The predicate that the divisor covers an element. -/
def Cost (a : Divisor K) (x : K) := ∀ v : Place K, Place.abs v x ≤ exp (a v)

lemma cost_zero : a.Cost 0 := fun v => by rw [map_zero]; positivity
lemma cost_neg {x : K} : a.Cost (-x) ↔ a.Cost x := by simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : a.Cost x) (hle : a ≤ b) :
    b.Cost x := fun v => (h v).trans (exp_le_exp.mpr (hle v))


lemma Cost.mul {a b : Divisor K} {x y : K} (hx : a.Cost x) (hy : b.Cost y) :
    (a+b).Cost (x*y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) ((Place.abs v).nonneg _) (exp_pos _).le

end

def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by change psum (fun _ => 0) = 0; simp [psum, Conjectures.Bsd.ShaAvCoarseV1.psum]
  map_add' a b := psum_add a.cofinite b.cofinite

/-- Degree, divided by [K:ℚ]. -/
def deg (a : Divisor K) : ℝ := degree a

lemma deg_def (a : Divisor K) : a.deg = psum a := rfl

lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl
lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree
lemma deg_add (a b : Divisor K) : (a+b).deg = a.deg + b.deg := map_add degree a b
lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a
lemma deg_sub (a b : Divisor K) : (a-b).deg = a.deg - b.deg := map_sub degree a b
lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (deg (K := K)) :=
  fun a b h => psum_mono a.cofinite b.cofinite h


/-- Log absolute value. Sends zero to zero. -/
def prin (x : K) : Divisor K where
  val v := log (Place.abs v x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h, zero_apply]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

lemma prin_apply (x : K) (v : Place K) : prin x v = log (Place.abs v x) := rfl
lemma prin_zero : prin (0:K) = 0 := by apply Divisor.ext; intro v; simp [prin_apply, zero_apply, neg_apply, zsmul_apply, nsmul_apply]
lemma prin_one : prin (1:K) = 0 := by apply Divisor.ext; intro v; simp [prin_apply, zero_apply, neg_apply, zsmul_apply, nsmul_apply]
lemma prin_neg (x : K) : prin (-x) = prin x := by apply Divisor.ext; intro v; simp [prin_apply, zero_apply, neg_apply, zsmul_apply, nsmul_apply]
lemma prin_inv (x : K) : prin (x⁻¹) = -prin x := by apply Divisor.ext; intro v; simp [prin_apply, zero_apply, neg_apply, zsmul_apply, nsmul_apply]
lemma prin_pow (x : K) (n : ℕ) : prin (x^n) = n • prin x := by
  apply Divisor.ext; intro v; simp [prin_apply, log_pow, nsmul_apply]

lemma prin_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : prin (x*y) = prin x + prin y := by
  apply Divisor.ext; intro v
  rw [prin_apply, map_mul, log_mul ((Place.abs v).pos hx).ne' ((Place.abs v).pos hy).ne']
  rfl

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : a.Cost x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp ((Place.abs v).pos hx)).symm

lemma cost_prin (x : K) : (prin x).Cost x := by
  classical
  exact if hx : x = 0 then by simp [hx, cost_zero, prin_zero] else (cost_iff hx).mpr le_rfl


lemma deg_prin (x : K) : (prin x).deg = 0 := psum_log x

lemma Cost.deg_nonneg {a : Divisor K} {x : K} (h : a.Cost x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  simpa [deg_prin] using deg_mono ((cost_iff hx).mp h)

def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩

/-- Archimedean twist. -/
def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := by apply Divisor.ext; intro v; cases v <;> rfl
  map_add' x y := by apply Divisor.ext; intro v; cases v with | arch σ => exact (rfl : x + y = x + y) | fin e => exact (add_zero (0 : ℝ)).symm

lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl
lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v
  cases v <;> simp [arch_arch, arch_fin, h]

lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, psum_finite ∅ (by simp [arch_fin])]
  simp [arch_arch, Arch, Embeddings.card, Module.finrank_pos.ne']


lemma cost_arch {r : ℝ} {x : K} :
    (arch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨integral_of_fin fun p v => by simpa [Place.fin_abs, arch_fin] using h (.fin ⟨p,v⟩), fun σ => h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · exact h σ
    · rw [Place.fin_abs, arch_fin, exp_zero]; exact finEmb_norm_le_one v.2 ⟨x,hx⟩

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, a.Cost (x i)) :
    (a + arch (log s.card)).Cost (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · simp [cost_zero]
  rintro (σ|v)
  · rw [add_apply, arch_arch, Place.arch_abs, map_sum, exp_add, exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · rw [add_apply, arch_fin, add_zero, Place.fin_abs, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (Place.fin_abs v _).ge.trans (hx i hi (.fin v))

lemma Cost.add {a : Divisor K} {x y : K} (hx : a.Cost x) (hy : a.Cost y) :
    (a + arch (log 2)).Cost (x+y) := by
  simpa [Fin.sum_univ_two] using cost_sum Finset.univ ![x,y] (by intro i _; fin_cases i <;> assumption)


/-- Smallest nonnegative divisor covering x. -/
def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right

lemma cost_bill (x : K) : (bill x).Cost x := (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · simpa [hx, prin_zero] using ha
  exact (cost_iff hx).mp h

lemma bill_zero : bill (0:K) = 0 := by simp [bill, prin_zero, prin_one, prin_neg]
lemma bill_one : bill (1:K) = 0 := by simp [bill, prin_zero, prin_one, prin_neg]
lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill, prin_zero, prin_one, prin_neg]

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply Divisor.ext; intro v
  simp [bill, prin_inv, sup_apply, sub_apply, zero_apply, neg_apply]
  rcases le_total (prin x v) 0 with h|h <;> simp [h]

lemma bill_pow (x : K) (n : ℕ) : bill (x^n) = n • bill x := by
  apply Divisor.ext; intro v
  simp [bill, prin_pow, sup_apply, nsmul_apply, zero_apply, nsmul_eq_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma bill_mul_le (x y : K) : bill (x*y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (Place.abs v x) := by
  simp [bill, sup_apply, zero_apply, prin_apply, posLog, max_comm]


lemma ht_eq (x : K) : ht x = (bill x).deg := by simp only [ht, ← bill_apply, deg_def]

lemma Cost.ht_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    ht x ≤ a.deg := by
  rw [ht_eq]; exact deg_mono (h.bill_le ha)

end Divisor
open Divisor

lemma ht_nonneg (x : K) : 0 ≤ ht x :=
  psum_nonneg fun _ => posLog_nonneg

lemma ht_zero : ht (0:K) = 0 := by simp [ht_eq, bill_zero, bill_one, bill_neg, deg_zero]
lemma ht_one : ht (1:K) = 0 := by simp [ht_eq, bill_zero, bill_one, bill_neg, deg_zero]
lemma ht_neg (x : K) : ht (-x) = ht x := by simp [ht_eq, bill_zero, bill_one, bill_neg, deg_zero]
lemma ht_inv (x : K) : ht x⁻¹ = ht x := by simp [ht_eq, bill_inv, deg_sub, deg_prin]
lemma ht_pow (x : K) (n : ℕ) : ht (x^n) = n * ht x := by
  rw [ht_eq, ht_eq, bill_pow, ← nsmul_eq_mul]
  exact map_nsmul degree _ _

lemma ht_mul_le (x y : K) : ht (x*y) ≤ ht x + ht y := by
  rw [ht_eq, ht_eq, ht_eq, ← deg_add]; exact deg_mono (bill_mul_le x y)

lemma ht_div_le (x y : K) : ht (x/y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]; exact (ht_mul_le x y⁻¹).trans_eq (by rw [ht_inv])

lemma Divisor.log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)


lemma ht_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    ht (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) + log s.card := by
  have h i (hi : i ∈ s) : (∑ j ∈ s, bill (x j)).Cost (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _ => bill_nonneg (x j)) hi)
  have h' := (cost_sum s x h).ht_le (add_nonneg (Finset.sum_nonneg fun _ _ => bill_nonneg _)
    (by simpa [map_zero] using arch_mono (K:=K) (log_nat_nonneg s.card)))
  simpa [ht_eq, deg_add, deg_sum, deg_arch] using h'

lemma ht_add_le (x y : K) : ht (x+y) ≤ ht x + ht y + log 2 := by
  simpa [Fin.sum_univ_two] using ht_sum_le Finset.univ ![x,y]

lemma ht_sub_le (x y : K) : ht (x-y) ≤ ht x + ht y + log 2 := by
  simpa [sub_eq_add_neg, ht_neg] using ht_add_le x (-y)

lemma Divisor.bill_natCast (n : ℕ) : bill (n:K) = arch (log n) := by
  apply Divisor.ext; intro v
  cases v with
  | arch σ => simp [bill, sup_apply, zero_apply, prin_apply, Place.arch_abs, arch_arch, log_nat_nonneg]
  | fin v =>
    rw [bill_apply, Place.fin_abs, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using finEmb_norm_le_one v.2 n)

lemma ht_natCast (n : ℕ) : ht (n:K) = log n := by simp [ht_eq, bill_natCast, deg_arch]

lemma ht_intCast (n : ℤ) : ht (n:K) = log n := by
  cases n with
  | ofNat => simpa [Int.cast_natCast] using ht_natCast _
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, ht_neg, Int.cast_neg, log_neg_eq_log]
    exact_mod_cast ht_natCast (K:=K) (n+1)

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Residue ====
section
/-! # Residue fields for finite embeddings -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open IsLocalRing

abbrev cpRes (p : Nat.Primes) := ResidueField (cpInt p)
abbrev cpRed (p : Nat.Primes) := residue (cpInt p)


lemma cpRed_zero (x : cpInt p) : cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u,rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1:ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1; rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) : cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

scoped instance cpResChar (p : Nat.Primes) : CharP (cpRes p) p.val := by
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p


def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

omit [NumberField K] in
section
lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

end

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]


scoped instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

omit [NumberField K] in
scoped instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) := ⟨by ext x; simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

scoped instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := weak_single w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)


lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e,hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y,hy,_⟩ := weak_single v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x,hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Trace ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Determinant of the pairing between integral basis and any test tuple. -/
lemma cross (y : Index K → K) :
    (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K * ((integralBasis K).toMatrix y).det := by
  rw [coe_discr, Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply, Basis.toMatrix_apply]
  conv => lhs; rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma coord_int_le (p : Nat.Primes) (x : 𝓞 K) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  change ‖((integralBasis K).repr (algebraMap _ _ x) i : Cp p)‖ ≤ 1
  rw [integralBasis_repr_apply, eq_intCast, Rat.cast_intCast]
  exact cp_norm_int_le_one ..


lemma coord_le {x : K} (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  obtain ⟨z,hz,h⟩ := clear_p _ hx
  have h' : ‖((integralBasis K).repr (z * x) i : Cp p)‖ ≤ 1 := coord_int_le p ⟨_,h⟩ i
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Rat.cast_mul,
    Rat.cast_intCast, norm_mul, hz, one_mul] at h'
  exact h'

lemma det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (h : ∀ i j, ‖(M i j : Cp p)‖ ≤ 1) : ‖(M.det : Cp p)‖ ≤ 1 := by
  let N := Matrix.of fun i j => (⟨_,h i j⟩ : cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop

def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1


lemma dual_norm {y : K} (h : IsDual p y) :
    ‖(discr K : Cp p)‖ * ‖(Algebra.norm ℚ y : Cp p)‖ ≤ 1 := by
  let b := integralBasis K
  let z i := y * b i
  have hm : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext; rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul, Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply, Algebra.traceForm_apply, show integralBasis K i * z j = b i * b j * y by
      dsimp [z,b]; ring]
  simp only [b, integralBasis_apply]
  exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)

lemma basis_dual (p : Nat.Primes) (i : Index K) :
    IsDual p ((integralBasis K).traceDual i) := by
  intro x
  rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual]
  exact coord_int_le ..

lemma discr_lb (p : Nat.Primes) (a : ℚ)
    (h : ∀ y : K, IsDual p y → ∀ v : FinEmb K p, ‖v (a • y)‖ ≤ 1) :
    ‖(a : Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K : Cp p)‖ := by
  let b := integralBasis K
  let y i := a • b.traceDual i
  have e := cross y
  have mat : (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)) = a • 1 := by
    ext
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    unfold y b
    rw [map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
  rw [mat, Matrix.det_smul, Matrix.det_one, mul_one, ← finrank_eq_card_basis b] at e
  rw [← norm_pow, ← Rat.cast_pow, e, Rat.cast_mul, Rat.cast_intCast, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact det_le _ fun i j => coord_le (h _ (basis_dual p j)) i

end PadTrace

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Air ====
section
/-! # Residue action and unramified quotient -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

instance : IsGalois (ZMod p) (kL p) := ⟨⟩

/-- Restriction of a ring map to integral codomain. -/
def OL.restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) : R →+* OL p where
  toFun x := OL.mk (f x) (hf x)
  map_zero' := by apply OL.ext; simp [OL.coe_mk]
  map_one' := by apply OL.ext; simp [OL.coe_mk]
  map_add' x y := by apply OL.ext; simp [OL.coe_mk]
  map_mul' x y := by apply OL.ext; simp [OL.coe_mk]

lemma OL.coe_restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) (x : R) :
    (OL.restrict p f hf x : QL p) = f x := OL.coe_mk _ _

def OL.act (g : GLoc p) : OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x => by change ‖g _‖ ≤ 1; rw [norm_gloc]; exact x.bound)

lemma OL.coe_act (g : GLoc p) (x : OL p) : (OL.act p g x : QL p) = g x := OL.coe_mk _ _

private def gust (g : GLoc p) : kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g), by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, red_zero_iff, ← OL.norm_coe, OL.coe_act,
      norm_gloc, OL.norm_coe, ← red_zero_iff]
    exact hx⟩

private lemma gust_red (g : GLoc p) (x : OL p) :
    gust p g (red p x) = red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma small_surjective : Surjective (small p) := by
  intro x
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact ⟨x, small_coe p x⟩

private lemma gust_small (g : GLoc p) (x : QL p) :
    gust p g (small p x) = small p (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, small_coe, gust_red, ← OL.coe_act, small_coe]
  rw [small_out p hx, small_out p (by rwa [norm_gloc]), map_zero]

private def galOf (e : kL p ≃+* kL p) : Gal(kL p/ZMod p) :=
  { e with
    commutes' := fun a => by
      change e _ = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast] }

def air : GLoc p →* Gal(kL p/ZMod p) where
  toFun g := galOf p
    { gust p g with
      invFun := gust p g⁻¹
      left_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small]
      right_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small] }
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    exact gust_small _ _ _
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    change gust _ _ _ = gust _ _ (gust _ _ _)
    simp [gust_small]

lemma air_red (g : GLoc p) (x : OL p) :
    air p g (red p x) = red p (OL.act p g x) := gust_red p g x

lemma air_small (g : GLoc p) (x : QL p) :
    air p g (small p x) = small p (g x) := gust_small p g x

lemma continuous_air : Continuous (air p) := by
  apply continuous_gal
  intro g x
  obtain ⟨x, rfl⟩ := small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small, air_small, hh]

def drift : Gal(kL p/ZMod p) := galOf p (frobeniusEquiv _ p)

lemma drift_apply (x : kL p) : drift p x = x ^ (p : ℕ) := by rfl

lemma air_eq_one {g : GLoc p} : air p g = 1 ↔ g ∈ inertia p := by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small, h]; rfl
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [air_red, AlgEquiv.one_apply, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act]
    exact h _ x.bound

lemma inertia_ker : inertia p = (air p).ker := Subgroup.ext fun _ => (air_eq_one p).symm

lemma air_eq_drift {g : GLoc p} : air p g = drift p ↔ Froben p g := by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx : ‖x ^ (p : ℕ)‖ ≤ 1)).mp
    rw [← air_small, h, drift_apply, small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := red_surjective p x
    rw [air_red, drift_apply, ← map_pow, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act, map_pow]
    exact h _ x.bound

lemma small_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : QL p) :
    small p (g x) = small p x := by
  rw [← air_small, (air_eq_one p).mpr hg]; rfl

lemma Froben.small_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (x : QL p) :
    small p (f x) = small p x ^ (p : ℕ) := by
  rw [← air_small, (air_eq_drift p).mpr hf, drift_apply]

section roots
variable {n : ℕ}

lemma norm_of_root (hn : n ≠ 0) {x : QL p} (hx : x ^ n = 1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow, hx, norm_one, one_pow])

lemma root_small_one {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = 1) : x = 1 := by
  let a := OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha : red p a = 1 := by rw [← small_coe, OL.coe_mk, h]
  have hm : a ^ n = 1 := OL.ext (by rw [map_pow]; change (a : QL p) ^ n = 1; exact hx)
  have he := geom_sum_mul a n
  rw [hm, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh : (n : kL p) = 0 := by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hh)).elim
  · simpa [a, OL.coe_mk] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)

lemma eq_root {x y : QL p} (hx : x ^ n = 1) (hy : y ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = small p y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have uy := norm_of_root p hn' hy
  have y0 : y ≠ 0 := by intro e; simp [e] at uy
  rw [← div_eq_one_iff_eq y0, div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow, hx, inv_pow, hy]; simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]), small_inv, h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]

lemma primitive_small {x : QL p} (hx : IsPrimitiveRoot x n) (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one := by rw [← small_pow, hx.pow_eq_one, small_one]
  dvd_of_pow_eq_one i hi := hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) hn (by rwa [small_pow]))

lemma inertia_root {g : GLoc p} (hg : g ∈ inertia p) {x : QL p}
    (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : g x = x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)

lemma Froben.root_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f)
    {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : f x = x ^ (p : ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])

lemma lift_root {a : kL p} (ha : a ^ n = 1) (hn : ¬(p : ℕ) ∣ n) :
    ∃ x, small p x = a ∧ x ^ n = 1 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  have hz := via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩ := (primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n) ^ i, small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩

end roots

section gal
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma finite_gal_range (x : L) : (Set.range fun g : Gal(L/K) => g x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete

lemma gal_period (g : Gal(L/K)) (x : L) : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x := by
  have := (finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization (fun g : Gal(L/K) => g x) (g^i))
  replace e : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
  wlog h : a < b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a, by omega, (g ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le h.le, e]

lemma whole_of_fixed (H : Subgroup Gal(L/K)) (hc : IsClosed (H : Set Gal(L/K)))
    (h : ∀ x : L, (∀ g ∈ H, g x = x) → ∃ k, algebraMap K L k = x) : H = ⊤ := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩ : ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  have hf : IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx => IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf, IntermediateField.fixingSubgroup_bot] at e
  exact e.symm

end gal

lemma drift_pow (n : ℕ) (x : kL p) : (drift p ^ n) x = x ^ (p : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, drift_apply, pow_succ (p : ℕ), pow_mul]

lemma tame_degree {d : ℕ} (hd : 0 < d) : ¬(p : ℕ) ∣ (p : ℕ)^d - 1 := by
  intro h
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  have := Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this

lemma residue_torsion {a : kL p} (ha : a ≠ 0) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ a ^ n = 1 := by
  obtain ⟨d,hd,e⟩ := gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_, tame_degree p hd, mul_right_cancel₀ ha ?_⟩
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ, Nat.sub_add_cancel hpos.le, e, one_mul]

lemma gloc_fixed {x : QL p} (h : ∀ g : GLoc p, g x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)

lemma gloc_fixed_int {x : QL p} (h : ∀ g : GLoc p, g x = x) (hx : ‖x‖ ≤ 1) :
    ∃ y, algebraMap ℤ_[p] (QL p) y = x := by
  obtain ⟨y,rfl⟩ := gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩, IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩

lemma surjective_air : Surjective (air p) := by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨n,hn,he⟩ := residue_torsion p ha
  obtain ⟨x,rfl,hx⟩ := lift_root p he hn
  have hx' : ‖x‖ = 1 := (small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩ := gloc_fixed_int p (fun g => eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small]; exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_, (small_int p y).symm⟩

lemma exists_froben : ∃ f, Froben p f := by
  obtain ⟨f,h⟩ := surjective_air p (drift p)
  exact ⟨f, (air_eq_drift p).mp h⟩

lemma drift_generates (H : Subgroup Gal(kL p/ZMod p))
    (hc : IsClosed (H : Set Gal(kL p/ZMod p))) (hf : drift p ∈ H) : H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha : a ∈ (⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p)) ≤ (algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha

theorem Froben.generates {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (H : Subgroup (GLoc p))
    (hc : IsClosed (H : Set (GLoc p))) (hi : inertia p ≤ H) (h : f ∈ H) : H = ⊤ := by
  have hall := drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩ := show air p g ∈ H.map (air p) by rw [hall]; trivial
  have hgv : g*v⁻¹ ∈ inertia p := (air_eq_one p).mp (by rw [map_mul, map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv

lemma Froben.fixed {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) {x : QL p}
    (hi : ∀ g ∈ inertia p, g x = x) (h : f x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x := by
  have he := hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg => hi g hg) h
  exact gloc_fixed p fun g => show g ∈ MulAction.stabilizer (GLoc p) x by rw [he]; trivial
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.API ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (finrank ℚ K))^2 + rdLog K

class PlaceAPI : Prop where
  /-- Nonzero simultaneous approximation at arbitrary targets. -/
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, Place.abs v = Place.abs w → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, Place.abs v (x - b v) ≤ exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹

  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val
  /-- Unboundedly many primes with a residue-degree-one prime. -/
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  dsimp only [diffLog, Conjectures.Bsd.ShaAvCoarseV1.diffLog]; rw [zero_sub, ← neg_div, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)

lemma Unram.diffLog_eq (h : Unram K p) : diffLog K p = 0 := by
  dsimp only [diffLog, Conjectures.Bsd.ShaAvCoarseV1.diffLog]; rw [zero_sub, cp_norm_int_unit.mpr h]; simp

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  dsimp only [Unram, Conjectures.Bsd.ShaAvCoarseV1.Unram]; rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · dsimp only [rdLog, Conjectures.Bsd.ShaAvCoarseV1.rdLog]; rw [eq_neg_of_add_eq_zero_left h]
    simp [diffLog, Conjectures.Bsd.ShaAvCoarseV1.diffLog, ← Finset.sum_div, neg_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce; rw [cp_norm_int_unit.mpr (hs p hn), log_one])


section
variable {F : Type} [Field F] [NumberField F] [PlaceAPI]

lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, a.Cost x := by
  simpa only [Cost, sub_zero] using PlaceAPI.approx a ha (fun _ => 0) (by simp) (by simp)

lemma exists_num_den (x : F) :
    ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = b * x ∧
      (∀ σ : Arch F, ‖σ a‖ ≤ exp (ht x + adelicCost F)) ∧
      (∀ σ : Arch F, ‖σ b‖ ≤ exp (ht x + adelicCost F)) := by
  let r := ht x + adelicCost F
  obtain ⟨b,hb,h⟩ := (Divisor.arch r - Divisor.bill x).small (by rw [Divisor.deg_sub, show r = ht x + adelicCost F from rfl, Divisor.deg_arch, Divisor.ht_eq]; linarith)
  have hbx := h.mul (Divisor.cost_bill x)
  rw [sub_add_cancel, Divisor.cost_arch] at hbx
  have hb' := Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
  refine ⟨⟨_,hbx.1⟩, ⟨_,hb'.1⟩, ?_, rfl, hbx.2, hb'.2⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end

end OAI.NumberTheory.RankCircuits
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
