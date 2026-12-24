import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Analysis

namespace RepairFamily
open Finset Extra
open JRSeven (D)

variable {q i j k t r x : ℕ}

/- Final mask and measurement transfer.
Each new triple has a separate certificate among the first 169 prime
columns, with a freshly chosen orientation. -/
open OnePoint (positions parity parity_ok)
open PhaseRows (rowset)

def lost : Finset ℕ := {28,29,30,31,33,35,52,75,78}
def fixed := ((range 175) \ lost).image JRSeven.row
def marked (i : ℕ) := (if i = 28 then first else hub i).toFinset

def primes : ℕ → List ℕ
  | 28 => [2,5,7,13,19,23,29,43,61,67,71,89,109,127,139,149,167,179,
    181,197,227,239,241,251,257,269,277,281,307,313,317,331,337,349,367,383,
    389,397,419,421,433,439,443,457,461,467,487,523,541,563,571,577,601,613,
    617,641,643,659,701,719,739,743,751,757,773,787,809,811,853,863,883,907,
    919,947,967,971,1009]
  | 29 => [3,5,17,31,43,61,71,73,89,97,103,131,151,167,173,181,193,211,
    223,229,251,257,277,281,293,307,311,317,353,359,379,401,439,463,467,487,
    491,503,509,523,547,557,563,571,593,617,619,641,661,673,677,691,709,733,
    739,751,761,773,809,821,827,829,839,863,877,881,883,919,929,947,953,977,
    1009]
  | 30 => [2,5,13,17,19,29,41,61,71,79,83,89,101,107,109,113,127,139,
    151,157,173,179,197,211,223,227,233,239,257,263,271,277,311,317,337,347,
    349,353,367,373,379,383,421,439,457,461,463,467,479,503,509,521,523,557,
    563,577,587,593,599,601,607,613,619,641,647,653,659,673,683,691,701,719,
    733,743,769,773,797,821,823,839,853,859,877,881,887,919,941,953,1009]
  | 31 => [3,5,7,13,17,19,23,29,61,67,71,79,83,89,101,131,139,167,
    173,179,193,197,199,211,227,229,257,269,271,283,307,311,331,337,347,349,
    359,367,373,379,397,401,409,419,421,431,439,443,463,467,499,521,523,557,
    563,569,571,593,599,601,607,617,619,643,647,653,659,677,683,691,701,709,
    733,751,757,769,773,809,811,821,823,853,857,859,863,877,919,941,947,967,
    971,977,991,1009]
  | 33 => [7,11,13,23,29,31,37,47,59,61,71,79,89,103,109,131,137,139,
    151,163,179,193,211,227,233,251,257,263,269,271,277,281,283,307,347,349,
    359,367,379,397,421,439,443,461,467,487,509,521,569,571,577,593,599,607,
    643,659,673,691,739,751,757,761,823,829,839,853,857,859,907,919,929,941,
    947,953,967,1009]
  | 35 => [3,5,13,17,19,23,43,47,59,61,71,79,89,103,107,127,131,139,
    157,163,181,191,199,211,233,239,241,251,257,263,293,307,313,317,349,359,
    367,373,379,389,397,401,409,431,433,439,467,479,487,503,509,523,541,547,
    569,587,607,617,619,643,647,653,661,677,683,691,709,727,733,751,757,769,
    773,809,821,823,863,877,881,907,919,937,953,977,983,991]
  | 52 => [2,5,11,13,19,23,37,41,43,47,59,61,73,83,101,109,139,151,
    157,167,173,181,197,239,257,277,281,283,293,307,317,353,367,373,379,389,
    397,401,409,419,421,431,433,439,457,487,491,499,521,523,571,587,593,601,
    607,631,643,647,653,661,677,683,691,701,719,739,743,757,761,773,787,811,
    839,853,857,881,887,937,941,953,977,991]
  | 75 => [3,5,17,29,41,43,47,53,59,61,71,83,97,103,109,113,131,137,
    149,151,167,173,179,229,233,251,263,269,271,317,331,337,349,359,367,397,
    401,421,443,449,461,467,487,491,509,521,563,569,571,577,587,593,601,613,
    641,659,661,691,709,719,733,739,743,757,761,773,787,797,809,811,823,829,
    853,857,859,877,881,883,887,911,919,929,937,967,971,977,983,991,1009]
  | 78 => [7,17,29,31,53,71,89,97,101,103,107,109,113,131,149,163,167,173,
    179,193,197,199,211,223,227,229,239,241,269,281,307,311,317,359,373,379,
    383,389,409,419,421,431,439,443,449,457,463,479,487,491,499,523,547,557,
    563,593,599,601,607,619,631,641,643,647,673,677,701,709,733,751,757,769,
    773,809,811,823,857,863,877,883,887,941,967,971,983]
  | _ => []
def flip (i : ℕ) := decide (i ∈ ([30,33,35,52,75] : List ℕ))

def maskAt (i : ℕ) := ∀ x ∈ D, parity (primes i) (JRSeven.q x) = 1 ↔
  if flip i then x ∉ marked i else x ∈ marked i
def Masks := ∀ i ∈ lost, maskAt i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma valid : ∀ i ∈ lost, (primes i).Nodup ∧ (primes i).all (fun p =>
    2 ≤ p && p < 1010 && Nat.minFac p == p) = true ∧ marked i ⊆ D := by decide +kernel

lemma small_prime (hi : i ∈ lost) (p) (hp : p ∈ primes i) : p.Prime ∧ p < 1010 := by
  have a := List.all_eq_true.mp (valid i hi).2.1 p hp
  simp at a
  exact ⟨Nat.prime_def_minFac.mpr ⟨a.1.1,a.2⟩,a.1.2⟩

noncomputable section
def listed (x : ℕ) := (JRSeven.permute / 2^(15*x)) % 32768
lemma listed_eq : listed = JRSeven.q := by
  funext x
  rw [listed,JRSeven.q,Nat.shiftRight_eq_div_pow]

def realizes (U : Finset ℕ) := ∃ V ∈ (range 169).powerset, Extra.cut V = U.image listed ∨
    Extra.cut V = rowset \ U.image listed

lemma marked_ok (ok : Masks) (hi : i ∈ lost) : realizes (marked i) := by
  rw [realizes,listed_eq]
  have safe : positions (primes i) ⊆ range 169 := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have k := small_prime hi _ (List.mem_toFinset.mp hp)
    exact mem_range.mpr ((Nat.count_strict_mono k.1 k.2).trans_le JRSeven.indexBound)
  let T := (marked i).image JRSeven.q
  have cert : Extra.cut (positions (primes i)) = if flip i then rowset \ T else T := by
    ext r
    by_cases hr : r ∈ rowset
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp (JRSeven.imageQ ▸ hr : r ∈ D.image JRSeven.q)
      have hq := JRSeven.points x hx
      have a (p) (hp : p ∈ primes i) : p.Prime ∧ p < JRSeven.q x :=
        ⟨(small_prime hi _ hp).1,(small_prime hi _ hp).2.trans hq.1⟩
      have eq : JRSeven.q x ∈ T ↔ x ∈ marked i := by
        refine ⟨?_,fun m => mem_image_of_mem _ m⟩
        rintro h
        obtain ⟨y,hy,ey⟩ := mem_image.mp h
        exact JRSeven.separated y ((valid i hi).2.2 hy) x hx ey ▸ hy
      rw [Extra.cut,mem_filter,and_iff_right hr,
        parity_ok (valid i hi).1 (mem_filter.mp hr).2.2.1 a,ok i hi x hx]
      split <;> simp [hr,eq]
    have out : r ∉ T := by
      intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact hr (JRSeven.imageQ ▸ mem_image_of_mem JRSeven.q ((valid i hi).2.2 hy))
    split <;> simp [Extra.cut,hr,out]
  refine ⟨_,mem_powerset.mpr safe,?_⟩
  split at cert
  · exact .inr cert
  exact .inl cert
end

end RepairFamily
