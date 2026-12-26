import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Br01.Z12Grid

section PartDigits
noncomputable section
namespace Many
open Finset PrimeRows
variable {Q K : ℕ}

abbrev Pr (Q : ℕ) := ↥(P Q)
abbrev Digit (Q K : ℕ) := Pr Q → Fin (K+1)

def part (a : Digit Q K) : ℕ := ∏ p : Pr Q, p.val^((a p).val)

lemma prime (p : Pr Q) : Nat.Prime p.val := (PrimeRows.mem.mp p.property).1
lemma upto (p : Pr Q) : p.val ≤ Q := (PrimeRows.mem.mp p.property).2

lemma part_pos (a : Digit Q K) : 0 < part a :=
  prod_pos (fun p _ => pow_pos (prime p).pos _)

lemma part_fact (a : Digit Q K) (p : Pr Q) : (part a).factorization p = (a p).val := by
  unfold part
  rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (prime q).ne_zero),Finsupp.finsetSum_apply]
  rw [sum_eq_single_of_mem p (mem_univ p)]
  · simp [Nat.factorization_pow,(prime p).factorization]
  intro q _ hq
  have hp : p.val ≠ q.val := fun h => hq (Subtype.ext h.symm)
  simp [Nat.factorization_pow,(prime q).factorization,hp]

lemma part_inj : Function.Injective (part (Q := Q) (K := K)) := by
  intro a b h
  funext p
  apply Fin.ext
  rw [← part_fact,← part_fact,h]

lemma smooth_part (a : Digit Q K) : smooth Q (part a) = part a := by
  unfold smooth
  rw [← prod_attach]
  exact prod_congr rfl fun p _ => by rw [part_fact]
end Many
end
end PartDigits

section PartDecompose
noncomputable section
namespace Many
open Finset
open PrimeRows (free smooth rough P)
open scoped Classical
variable {Q K n r : ℕ}

def roughs (Q K : ℕ) := (Icc 1 K).filter (free Q)
def axes (Q K : ℕ) := (roughs Q K).erase 1
def powers (Q K r : ℕ) := univ.filter (fun a : Digit Q K => r*part a ≤ K)
def encode (Q K n : ℕ) : Digit Q K := fun p => Fin.ofNat (K+1) (n.factorization p)

lemma roughs_mem : r ∈ roughs Q K ↔ 1 ≤ r ∧ r ≤ K ∧ free Q r := by simp [roughs,and_assoc]
lemma axes_mem : r ∈ axes Q K ↔ 1 < r ∧ r ≤ K ∧ free Q r := by
  rw [axes,mem_erase,roughs_mem]
  exact ⟨fun h => ⟨by omega,h.2.2⟩, fun h => ⟨by omega,by omega,h.2⟩⟩
lemma powers_mem {a : Digit Q K} : a ∈ powers Q K r ↔ r*part a ≤ K := by simp [powers]
lemma axes_sub : axes Q K ⊆ roughs Q K := erase_subset _ _
lemma axes_ne (hr : r ∈ axes Q K) : r ≠ 1 := (mem_erase.mp hr).1

lemma encode_val (hn : n ≤ K) (p : Pr Q) : (encode Q K n p).val = n.factorization p := by
  have h₁ := Nat.mul_le_mul_right (n.factorization p) (show 1 ≤ p.val from (prime p).pos)
  rw [one_mul] at h₁
  exact Osc.num_eq ((h₁.trans Nat.mul_factorization_le).trans hn)

lemma encode_part (hn : n ≤ K) : part (encode Q K n) = smooth Q n := by
  rw [smooth,← prod_attach]
  exact prod_congr rfl fun p _ => by rw [encode_val hn]

lemma free_fact (h : free Q r) (p : Pr Q) : r.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun hp => not_lt.mpr (upto p) (h _ (prime p) hp))

lemma fact_part (hr : free Q r) (hr' : 0 < r) (a : Digit Q K) (p : Pr Q) :
    (r*part a).factorization p = (a p).val := by
  rw [Nat.factorization_mul hr'.ne' (part_pos a).ne',Finsupp.add_apply,free_fact hr,zero_add,part_fact]

lemma rough_part (hr : free Q r) (hr' : 0 < r) (a : Digit Q K) :
    rough Q (r*part a) = r := by
  have hh : smooth Q (r*part a) = part a := by
    rw [smooth,← prod_attach]
    exact prod_congr rfl fun p _ => by rw [fact_part hr hr']
  rw [rough,hh,Nat.mul_div_cancel _ (part_pos _)]

lemma rough_mul (Q : ℕ) (hn : 0 < n) : rough Q n * smooth Q n = n :=
  Nat.div_mul_cancel (PrimeRows.s_dvd Q hn)
end Many
end
end PartDecompose

section PartArrange
noncomputable section
namespace Many
open Finset
open PrimeRows (free smooth rough P X coord angle)
variable {K Q r n : ℕ}

lemma encoded (hn : n ∈ Icc 1 K) (Q : ℕ) : rough Q n * part (encode Q K n) = n := by
  rw [encode_part (mem_Icc.mp hn).2,rough_mul Q (mem_Icc.mp hn).1]

lemma code_unique (a : Digit Q K) (hr : free Q r) (hp : 0 < r) (hk : r*part a ≤ K) :
    encode Q K (r*part a) = a := by
  funext p
  apply Fin.ext
  rw [encode_val hk,fact_part hr hp]

lemma decompose {E : Type} [AddCommMonoid E] (Q K : ℕ) (f : ℕ → E) :
    (∑ n ∈ Icc 1 K, f n) = ∑ r ∈ roughs Q K, ∑ a ∈ powers Q K r, f (r*part a) := by
  let F := fun p : Σ _ : ℕ, Digit Q K => f (p.1*part p.2)
  refine Eq.trans ?_ (sum_sigma (roughs Q K) (powers Q K) F)
  refine sum_bij' (fun n _ => ⟨rough Q n,encode Q K n⟩) (fun p _ => p.1*part p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hp,hk⟩ := mem_Icc.mp hn
    exact mem_sigma.mpr ⟨roughs_mem.mpr ⟨PrimeRows.r_pos _ hp,(PrimeRows.r_le _ _).trans hk,
      PrimeRows.r_free _ hp⟩, powers_mem.mpr ((encoded hn Q).trans_le hk)⟩
  · intro p hp
    obtain ⟨hr,ha⟩ := mem_sigma.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (roughs_mem.mp hr).1 (part_pos _),powers_mem.mp ha⟩
  · intro n hn; exact encoded hn Q
  · rintro ⟨r,a⟩ hp
    obtain ⟨hu,_,hr⟩ := roughs_mem.mp (mem_sigma.mp hp).1
    have hk : r*part a ≤ K := powers_mem.mp (mem_sigma.mp hp).2
    simp [rough_part hr hu,code_unique a hr hu hk]
  intro n hn
  exact congrArg f (encoded hn Q).symm
end Many
end
end PartArrange

section PartPeriod
noncomputable section
namespace Many
open Finset
open PrimeRows (free)
variable {K Q i j r a : ℕ}

def step (Q : ℕ) := Q.factorial
def point (Q i : ℕ) := step Q*i+1
def block (Q : ℕ) := roughs Q (step Q)
lemma step_pos (Q : ℕ) : 0 < step Q := Nat.factorial_pos _
lemma step_real (Q : ℕ) : (1:ℝ) ≤ step Q := by exact_mod_cast (show 1 ≤ step Q from step_pos Q)
lemma step_pos' (Q : ℕ) : (0:ℝ) < step Q := Nat.cast_pos.mpr (step_pos _)
lemma point_pos (Q i : ℕ) : 0 < point Q i := Nat.succ_pos _
lemma point_strict (Q : ℕ) : StrictMono (point Q) :=
  fun _ _ hij => Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hij (step_pos Q))
lemma point_add (Q i : ℕ) : point Q (i+1) = point Q i + step Q := by unfold point;ring
lemma point_cast (Q i : ℕ) : (point Q (i+1):ℝ) = point Q i + (step Q:ℝ) := by
  rw [point_add,Nat.cast_add]

lemma free_one (Q : ℕ) : free Q 1 :=
  fun p hp he => False.elim (hp.not_dvd_one he)
lemma free_iff (Q i a : ℕ) : free Q (step Q*i+a) ↔ free Q a := by
  constructor
  · intro h p hp hd
    by_contra! hn
    exact (h _ hp (dvd_add (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hn) _) hd)).not_ge hn
  intro h p hp hd
  by_contra! hn
  exact (h _ hp ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hn) _)).mp hd)).not_ge hn

lemma block_one (Q : ℕ) : 1 ∈ block Q := roughs_mem.mpr ⟨by decide,step_pos _,free_one _⟩
lemma block_nonempty (Q : ℕ) : (block Q).Nonempty := ⟨1,block_one Q⟩
lemma block_pos (Q : ℕ) : (0:ℝ) < (block Q).card :=
  Nat.cast_pos.mpr (card_pos.mpr (block_nonempty _))
lemma block_mem (ha : a ∈ block Q) : 1 ≤ a ∧ a ≤ step Q ∧ free Q a := roughs_mem.mp ha

lemma locate {Q i a : ℕ} (ha : a ∈ block Q) :
    point Q i ≤ step Q*i+a ∧ step Q*i+a < point Q (i+1) := by
  rw [point_add]
  have := block_mem ha;unfold point;omega

lemma unique_locate (h : point Q i ≤ r) (h' : r < point Q (i+1)) :
    (r-1)/step Q = i := by
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm];unfold point at h;omega
  rw [mul_comm];have := point_pos Q i;unfold point at *;omega
end Many
end
end PartPeriod
