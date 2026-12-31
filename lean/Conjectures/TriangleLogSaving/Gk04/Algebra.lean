import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker

/-!
# Algebraic Foundation for GK04 (`N = 1024`)

Proves:
- Exact correspondence between `UGK`, `AGK`, `BGK`, `UGK \ AGK` and the 121-bit masks
  `maskU`, `maskA`, `maskB`, `maskUA` (`x = 263 + 2 * hx`, `s = 2 * hs`).
- Unifying `AddSubgroup ℝ` equivalence: for ANY `S : AddSubgroup ℝ` (both `⊥` and `zSubgroup`),
  `(∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * w x ∈ S) ↔ (∀ hr : ℤ, halfH P s hs w hr ∈ S)`
  via a 10-line telescoping induction cancelling the shift `s ≠ 0` (no polynomials needed!).
- Symmetric-`P` exclusion (`sym_P_not_extra_not_loss`): every symmetric `P` satisfies
  `¬ isExtraGK P s ∧ ¬ isLossGK P s`.
- Outside-in peel, symmetric-initial, and first-asymmetry lemmas modulo arbitrary `S : AddSubgroup ℝ`.
-/

namespace Gk04

open Classical

noncomputable section

/-! ## Section 1: Exact Problem Definitions & Bitmask Correspondence -/

def nGK : ℕ := 1024
def IGK : Finset ℕ := Finset.Ico 256 512
def AGK : Finset ℕ := IGK.filter Nat.Prime
def BGK : Finset ℕ := IGK.filter fun x => (nGK - x).Prime
def UGK : Finset ℕ := IGK.filter fun x => 13 < (nGK - x).minFac

def QGK (P : Finset ℕ) (s : ℤ) : Finset ℕ :=
  P.image fun x => ((x : ℤ) + s).toNat

def TGK : Finset (Finset ℕ × ℤ) :=
  (UGK.powerset ×ˢ (Finset.Icc (-255 : ℤ) 255)).filter fun t =>
    let P := t.1
    let s := t.2
    let Q := QGK P s
    s ≠ 0 ∧ (P ∩ AGK).Nonempty ∧ Q ⊆ UGK ∧ Disjoint P Q ∧ Disjoint Q AGK

def EGK (P : Finset ℕ) (s : ℤ) : Finset ℕ :=
  UGK \ (AGK ∪ P ∪ QGK P s)

def MGK (P : Finset ℕ) (s : ℤ) (d x : ℕ) : ℝ :=
  ((P.filter fun p => Nat.dist p x = d).card : ℝ) -
  ((QGK P s |>.filter fun q => Nat.dist q x = d).card : ℝ)

def JGK : Finset ℕ := Finset.Icc 1 nGK

def ZReal (t : ℝ) : Prop := ∃ a : ℤ, t = (a : ℝ)

def zSubgroup : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)

lemma mem_zSubgroup_iff {t : ℝ} : t ∈ zSubgroup ↔ ZReal t := by
  unfold zSubgroup ZReal
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by simpa [zsmul_eq_mul] using ha.symm⟩
  · rintro ⟨a, ha⟩; exact ⟨a, by simpa [zsmul_eq_mul] using ha.symm⟩

lemma mem_bot_iff {t : ℝ} : t ∈ (⊥ : AddSubgroup ℝ) ↔ t = 0 :=
  AddSubgroup.mem_bot

def recoverGK (P : Finset ℕ) (s : ℤ) (F : Finset ℕ) : Prop :=
  ∀ w : ℕ → ℝ,
    (∀ x ∈ F, w x = 0) →
    (∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * w x = 0) →
    ∀ x ∈ EGK P s, w x = 0

def saturateGK (P : Finset ℕ) (s : ℤ) (F : Finset ℕ) : Prop :=
  ∀ w : ℕ → ℝ,
    (∀ x ∈ F, ZReal (w x)) →
    (∀ d ∈ JGK, ZReal (∑ x ∈ EGK P s, MGK P s d x * w x)) →
    ∀ x ∈ EGK P s, ZReal (w x)

def isExtraGK (t : Finset ℕ × ℤ) : Prop :=
  ∃ F ⊆ EGK t.1 t.2, recoverGK t.1 t.2 F ∧
    ∀ G ⊆ EGK t.1 t.2, G.card ≤ F.card → ¬ saturateGK t.1 t.2 G

def extraGK : Finset (Finset ℕ × ℤ) := TGK.filter isExtraGK

def validGK (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ EGK P s, 0 ≤ w x ∧ w x ≤ 1) ∧
  (∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * w x = 0)

def isLossGK (t : Finset ℕ × ℤ) : Prop :=
  ∃ w, validGK t.1 t.2 w ∧
    ∀ v, validGK t.1 t.2 v → (∀ x ∈ EGK t.1 t.2, v x = 0 ∨ v x = 1) →
      (∑ x ∈ EGK t.1 t.2 ∩ BGK, v x) < ∑ x ∈ EGK t.1 t.2 ∩ BGK, w x

def lossGK : Finset (Finset ℕ × ℤ) := TGK.filter isLossGK

/-- Half-coordinate map `hx ↦ 263 + 2 * hx`. -/
def fromHalf (hx : ℕ) : ℕ := 263 + 2 * hx

lemma fromHalf_injective : Function.Injective fromHalf := fun a b h => by
  unfold fromHalf at h; omega

lemma fromHalf_strictMono : StrictMono fromHalf := fun a b h => by
  unfold fromHalf; omega

private def noSmallPrimeFactor (m : ℕ) : Bool :=
  m > 1 && m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 && m % 13 != 0

private def isPrime256 (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
  x % 11 != 0 && x % 13 != 0 && x % 17 != 0 && x % 19 != 0

private def isPrime768 (x : ℕ) : Bool :=
  isPrime256 x && x % 23 != 0

private lemma lt_minFac_13_iff {m : ℕ} :
    13 < m.minFac ↔ noSmallPrimeFactor m = true := by
  unfold noSmallPrimeFactor
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hm1 : m ≠ 1 := by intro h1; subst h1; simp at h
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at h
    have hdvd : ∀ p : ℕ, p.Prime → p ≤ 13 → m % p ≠ 0 := fun p hp hple hmod => by
      have hdiv : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdiv
      omega
    exact ⟨⟨⟨⟨⟨⟨by omega, hdvd 2 (by norm_num) (by omega)⟩, hdvd 3 (by norm_num) (by omega)⟩,
      hdvd 5 (by norm_num) (by omega)⟩, hdvd 7 (by norm_num) (by omega)⟩,
      hdvd 11 (by norm_num) (by omega)⟩, hdvd 13 (by norm_num) (by omega)⟩
  · rintro ⟨⟨⟨⟨⟨⟨hmgt, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩
    by_contra hle; push Not at hle
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmod : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h2le : 2 ≤ m.minFac := hp.two_le
    interval_cases hmf : m.minFac
    · exact h2 hmod
    · exact h3 hmod
    · exact absurd hp (by norm_num)
    · exact h5 hmod
    · exact absurd hp (by norm_num)
    · exact h7 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h11 hmod
    · exact absurd hp (by norm_num)
    · exact h13 hmod

private lemma prime_iff_isPrime256 {x : ℕ} (hx1 : 256 ≤ x) (hx2 : x < 512) :
    Nat.Prime x ↔ isPrime256 x = true := by
  unfold isPrime256
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro hp
    have hnd : ∀ p : ℕ, p.Prime → p ≤ 19 → x % p ≠ 0 := fun p hpp hple hmod => by
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
      · exact absurd h1 hpp.ne_one
      · omega
    exact ⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) (by omega), hnd 3 (by norm_num) (by omega)⟩,
      hnd 5 (by norm_num) (by omega)⟩, hnd 7 (by norm_num) (by omega)⟩,
      hnd 11 (by norm_num) (by omega)⟩, hnd 13 (by norm_num) (by omega)⟩,
      hnd 17 (by norm_num) (by omega)⟩, hnd 19 (by norm_num) (by omega)⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩
    by_contra hnp
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hmod : x % x.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
    have hle : x.minFac ≤ 22 := by nlinarith
    have h2le : 2 ≤ x.minFac := hp.two_le
    interval_cases hmf : x.minFac
    · exact h2 hmod
    · exact h3 hmod
    · exact absurd hp (by norm_num)
    · exact h5 hmod
    · exact absurd hp (by norm_num)
    · exact h7 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h11 hmod
    · exact absurd hp (by norm_num)
    · exact h13 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h17 hmod
    · exact absurd hp (by norm_num)
    · exact h19 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)

private lemma prime_iff_isPrime768 {x : ℕ} (hx1 : 512 < x) (hx2 : x ≤ 768) :
    Nat.Prime x ↔ isPrime768 x = true := by
  unfold isPrime768 isPrime256
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro hp
    have hnd : ∀ p : ℕ, p.Prime → p ≤ 23 → x % p ≠ 0 := fun p hpp hple hmod => by
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
      · exact absurd h1 hpp.ne_one
      · omega
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) (by omega), hnd 3 (by norm_num) (by omega)⟩,
      hnd 5 (by norm_num) (by omega)⟩, hnd 7 (by norm_num) (by omega)⟩,
      hnd 11 (by norm_num) (by omega)⟩, hnd 13 (by norm_num) (by omega)⟩,
      hnd 17 (by norm_num) (by omega)⟩, hnd 19 (by norm_num) (by omega)⟩,
      hnd 23 (by norm_num) (by omega)⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩
    by_contra hnp
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hmod : x % x.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
    have hle : x.minFac ≤ 27 := by nlinarith
    have h2le : 2 ≤ x.minFac := hp.two_le
    interval_cases hmf : x.minFac
    · exact h2 hmod
    · exact h3 hmod
    · exact absurd hp (by norm_num)
    · exact h5 hmod
    · exact absurd hp (by norm_num)
    · exact h7 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h11 hmod
    · exact absurd hp (by norm_num)
    · exact h13 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h17 hmod
    · exact absurd hp (by norm_num)
    · exact h19 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact h23 hmod
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_eq_true {f : ℕ → Bool} {d lo : ℕ}
    (h : allPow2 f d lo = true) : ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true := by
  induction d generalizing lo with
  | zero =>
    intro k h1 h2
    have hk : k = lo := by omega
    subst hk; exact h
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hlt : k < lo + 2 ^ d
    · exact ih h.1 k h1 hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih h.2 k (by omega) (by omega)

private lemma check_UGK_bits :
    allPow2 (fun k =>
      let x := 256 + k
      noSmallPrimeFactor (1024 - x) ==
        (x >= 263 && x <= 503 && (x - 263) % 2 == 0 && testBit maskU ((x - 263) / 2))) 8 0 = true := rfl

private lemma check_AGK_bits :
    allPow2 (fun k =>
      let x := 256 + k
      (isPrime256 x && noSmallPrimeFactor (1024 - x)) ==
        (x >= 263 && x <= 503 && (x - 263) % 2 == 0 && testBit maskA ((x - 263) / 2))) 8 0 = true := rfl

private lemma check_BGK_bits :
    allPow2 (fun k =>
      let x := 256 + k
      (isPrime768 (1024 - x) && noSmallPrimeFactor (1024 - x)) ==
        (x >= 263 && x <= 503 && (x - 263) % 2 == 0 && testBit maskB ((x - 263) / 2))) 8 0 = true := rfl

private lemma check_UAGK_bits :
    allPow2 (fun k =>
      let x := 256 + k
      (noSmallPrimeFactor (1024 - x) && !isPrime256 x) ==
        (x >= 263 && x <= 503 && (x - 263) % 2 == 0 && testBit maskUA ((x - 263) / 2))) 8 0 = true := rfl

lemma mem_UGK_iff {x : ℕ} :
    x ∈ UGK ↔ ∃ hx ≤ 120, x = fromHalf hx ∧ testBit maskU hx = true := by
  constructor
  · intro hx
    have hI : 256 ≤ x ∧ x < 512 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hfac : noSmallPrimeFactor (1024 - x) = true :=
      lt_minFac_13_iff.mp (Finset.mem_filter.mp hx).2
    have hall := allPow2_eq_true check_UGK_bits (x - 256) (by omega) (by omega)
    have hx_eq : 256 + (x - 256) = x := by omega
    simp only [hx_eq, hfac, Bool.true_beq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hge, hle⟩, hmod⟩, hbit⟩
    refine ⟨(x - 263) / 2, by omega, ?_, hbit⟩
    unfold fromHalf; omega
  · rintro ⟨hx, hle, rfl, hbit⟩
    have hall := allPow2_eq_true check_UGK_bits (263 + 2 * hx - 256) (by omega) (by omega)
    have h1 : 256 + (263 + 2 * hx - 256) = fromHalf hx := by unfold fromHalf; omega
    have h2 : (fromHalf hx - 263) / 2 = hx := by unfold fromHalf; omega
    have h3 : (fromHalf hx - 263) % 2 = 0 := by unfold fromHalf; omega
    have h4 : fromHalf hx ≥ 263 ∧ fromHalf hx ≤ 503 := by unfold fromHalf; omega
    simp only [h1, h2, h3, h4.1, h4.2, hbit, decide_true, beq_self_eq_true, Bool.and_self,
      beq_iff_eq] at hall
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by unfold fromHalf; omega),
      lt_minFac_13_iff.mpr hall⟩

lemma mem_AGK_inter_UGK_iff {x : ℕ} :
    (x ∈ AGK ∧ x ∈ UGK) ↔ ∃ hx ≤ 120, x = fromHalf hx ∧ testBit maskA hx = true := by
  constructor
  · rintro ⟨hA, hU⟩
    have hI : 256 ≤ x ∧ x < 512 := Finset.mem_Ico.mp (Finset.mem_filter.mp hU).1
    have hP : isPrime256 x = true :=
      (prime_iff_isPrime256 hI.1 hI.2).mp (Finset.mem_filter.mp hA).2
    have hF : noSmallPrimeFactor (1024 - x) = true :=
      lt_minFac_13_iff.mp (Finset.mem_filter.mp hU).2
    have hall := allPow2_eq_true check_AGK_bits (x - 256) (by omega) (by omega)
    have hx_eq : 256 + (x - 256) = x := by omega
    simp only [hx_eq, hP, hF, Bool.and_self, Bool.true_beq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hge, hle⟩, hmod⟩, hbit⟩
    refine ⟨(x - 263) / 2, by omega, ?_, hbit⟩
    unfold fromHalf; omega
  · rintro ⟨hx, hle, rfl, hbit⟩
    have hall := allPow2_eq_true check_AGK_bits (263 + 2 * hx - 256) (by omega) (by omega)
    have h1 : 256 + (263 + 2 * hx - 256) = fromHalf hx := by unfold fromHalf; omega
    have h2 : (fromHalf hx - 263) / 2 = hx := by unfold fromHalf; omega
    have h3 : (fromHalf hx - 263) % 2 = 0 := by unfold fromHalf; omega
    have h4 : fromHalf hx ≥ 263 ∧ fromHalf hx ≤ 503 := by unfold fromHalf; omega
    simp only [h1, h2, h3, h4.1, h4.2, hbit, decide_true, beq_self_eq_true, Bool.and_self,
      beq_iff_eq, Bool.and_eq_true] at hall
    have hI : 256 ≤ fromHalf hx ∧ fromHalf hx < 512 := by unfold fromHalf; omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI, (prime_iff_isPrime256 hI.1 hI.2).mpr hall.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI, lt_minFac_13_iff.mpr hall.2⟩⟩

lemma mem_BGK_inter_UGK_iff {x : ℕ} :
    (x ∈ BGK ∧ x ∈ UGK) ↔ ∃ hx ≤ 120, x = fromHalf hx ∧ testBit maskB hx = true := by
  constructor
  · rintro ⟨hB, hU⟩
    have hI : 256 ≤ x ∧ x < 512 := Finset.mem_Ico.mp (Finset.mem_filter.mp hU).1
    have hP : isPrime768 (1024 - x) = true :=
      (prime_iff_isPrime768 (by omega) (by omega)).mp (Finset.mem_filter.mp hB).2
    have hF : noSmallPrimeFactor (1024 - x) = true :=
      lt_minFac_13_iff.mp (Finset.mem_filter.mp hU).2
    have hall := allPow2_eq_true check_BGK_bits (x - 256) (by omega) (by omega)
    have hx_eq : 256 + (x - 256) = x := by omega
    simp only [hx_eq, hP, hF, Bool.and_self, Bool.true_beq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hge, hle⟩, hmod⟩, hbit⟩
    refine ⟨(x - 263) / 2, by omega, ?_, hbit⟩
    unfold fromHalf; omega
  · rintro ⟨hx, hle, rfl, hbit⟩
    have hall := allPow2_eq_true check_BGK_bits (263 + 2 * hx - 256) (by omega) (by omega)
    have h1 : 256 + (263 + 2 * hx - 256) = fromHalf hx := by unfold fromHalf; omega
    have h2 : (fromHalf hx - 263) / 2 = hx := by unfold fromHalf; omega
    have h3 : (fromHalf hx - 263) % 2 = 0 := by unfold fromHalf; omega
    have h4 : fromHalf hx ≥ 263 ∧ fromHalf hx ≤ 503 := by unfold fromHalf; omega
    simp only [h1, h2, h3, h4.1, h4.2, hbit, decide_true, beq_self_eq_true, Bool.and_self,
      beq_iff_eq, Bool.and_eq_true] at hall
    have hI : 256 ≤ fromHalf hx ∧ fromHalf hx < 512 := by unfold fromHalf; omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI,
            (prime_iff_isPrime768 (by unfold nGK; omega) (by unfold nGK; omega)).mpr hall.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI, lt_minFac_13_iff.mpr hall.2⟩⟩

lemma mem_UGK_sdiff_AGK_iff {x : ℕ} :
    (x ∈ UGK ∧ x ∉ AGK) ↔ ∃ hx ≤ 120, x = fromHalf hx ∧ testBit maskUA hx = true := by
  constructor
  · rintro ⟨hU, hA⟩
    have hI : 256 ≤ x ∧ x < 512 := Finset.mem_Ico.mp (Finset.mem_filter.mp hU).1
    have hF : noSmallPrimeFactor (1024 - x) = true :=
      lt_minFac_13_iff.mp (Finset.mem_filter.mp hU).2
    have hNP : isPrime256 x = false := by
      cases hp : isPrime256 x
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI,
          (prime_iff_isPrime256 hI.1 hI.2).mpr hp⟩) hA
    have hall := allPow2_eq_true check_UAGK_bits (x - 256) (by omega) (by omega)
    have hx_eq : 256 + (x - 256) = x := by omega
    simp only [hx_eq, hF, hNP, Bool.not_false, Bool.and_self, Bool.true_beq, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hge, hle⟩, hmod⟩, hbit⟩
    refine ⟨(x - 263) / 2, by omega, ?_, hbit⟩
    unfold fromHalf; omega
  · rintro ⟨hx, hle, rfl, hbit⟩
    have hall := allPow2_eq_true check_UAGK_bits (263 + 2 * hx - 256) (by omega) (by omega)
    have h1 : 256 + (263 + 2 * hx - 256) = fromHalf hx := by unfold fromHalf; omega
    have h2 : (fromHalf hx - 263) / 2 = hx := by unfold fromHalf; omega
    have h3 : (fromHalf hx - 263) % 2 = 0 := by unfold fromHalf; omega
    have h4 : fromHalf hx ≥ 263 ∧ fromHalf hx ≤ 503 := by unfold fromHalf; omega
    simp only [h1, h2, h3, h4.1, h4.2, hbit, decide_true, beq_self_eq_true, Bool.and_self,
      beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hall
    have hI : 256 ≤ fromHalf hx ∧ fromHalf hx < 512 := by unfold fromHalf; omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hI, lt_minFac_13_iff.mpr hall.1⟩, fun hA => ?_⟩
    have hp := (prime_iff_isPrime256 hI.1 hI.2).mp (Finset.mem_filter.mp hA).2
    rw [hall.2] at hp; exact Bool.false_ne_true hp

lemma QGK_eq_image (P : Finset ℕ) (s : ℤ) :
    QGK P s = P.image (fun x : ℕ => ((x : ℤ) + s).toNat) := by
  ext y; simp [QGK]

lemma mem_UGK_bounds {x : ℕ} (hx : x ∈ UGK) : 263 ≤ x ∧ x ≤ 503 := by
  obtain ⟨hx', _, rfl, _⟩ := mem_UGK_iff.mp hx
  unfold fromHalf; omega

lemma toNat_add_s_eq {x : ℕ} {s : ℤ} (hx : x ∈ UGK) (hs : s ∈ Finset.Icc (-255 : ℤ) 255) :
    ((((x : ℤ) + s).toNat : ℕ) : ℤ) = (x : ℤ) + s := by
  have hb := mem_UGK_bounds hx
  have hs1 := (Finset.mem_Icc.mp hs).1
  omega

lemma s_even_of_mem_TGK {P : Finset ℕ} {s : ℤ} (ht : (P, s) ∈ TGK) :
    ∃ hs : ℤ, s = 2 * hs ∧ -120 ≤ hs ∧ hs ≤ 120 ∧ hs ≠ 0 := by
  obtain ⟨hmem, hs_ne, hPA, hQU, _, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  obtain ⟨p, hp⟩ := hPA
  have hpP : p ∈ P := (Finset.mem_inter.mp hp).1
  have hpU : p ∈ UGK := hPU' hpP
  have hqU : ((p : ℤ) + s).toNat ∈ UGK := hQU (by rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hpP)
  obtain ⟨hp', _, rfl, _⟩ := mem_UGK_iff.mp hpU
  obtain ⟨hq', _, hqeq, _⟩ := mem_UGK_iff.mp hqU
  have hcast := toNat_add_s_eq hpU hsI
  rw [hqeq] at hcast
  unfold fromHalf at hcast
  refine ⟨(hq' : ℤ) - (hp' : ℤ), by omega, by omega, by omega, by omega⟩

/-! ## Section 2: Unifying `AddSubgroup ℝ` Telescoping Equivalence (`M w ∈ S ↔ H w ∈ S`) -/

/-- Extended weight `wExt` on `ℤ`: equals `w x` for `x ∈ EGK P s` and `0` otherwise. -/
def wExt (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k.toNat ∈ EGK P s then w k.toNat else 0

lemma wExt_nat (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (x : ℕ) :
    wExt P s w (x : ℤ) = if x ∈ EGK P s then w x else 0 := by
  unfold wExt; simp

lemma wExt_eq_zero_of_notMem {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ} {k : ℤ}
    (hk : ¬ (0 ≤ k ∧ k.toNat ∈ EGK P s)) : wExt P s w k = 0 := by
  unfold wExt; simp [hk]

/-- Full-coordinate palindromic row `fullH P s w r`. -/
def fullH (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (r : ℤ) : ℝ :=
  (∑ p ∈ P, wExt P s w ((p : ℤ) + r)) - (∑ p ∈ P, wExt P s w ((p : ℤ) + s - r))

private lemma sum_filter_dist_eq {P S : Finset ℕ} {s : ℤ} (hSU : S ⊆ UGK)
    (w : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ x ∈ EGK P s, ((S.filter fun p => Nat.dist p x = d).card : ℝ) * w x =
      ∑ p ∈ S, (wExt P s w ((p : ℤ) + (d : ℤ)) + wExt P s w ((p : ℤ) - (d : ℤ))) := by
  have h1 : ∀ x ∈ EGK P s, ((S.filter fun p => Nat.dist p x = d).card : ℝ) * w x =
      ∑ p ∈ S, if Nat.dist p x = d then w x else 0 := fun x _ => by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have _hpB := mem_UGK_bounds (hSU hp)
  have hadd_sum : ∑ x ∈ EGK P s, (if Nat.dist p x = d then w x else 0) =
      (∑ x ∈ EGK P s, if (x : ℤ) = (p : ℤ) + (d : ℤ) then w x else 0) +
      (∑ x ∈ EGK P s, if (x : ℤ) = (p : ℤ) - (d : ℤ) then w x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : Nat.dist p x = d ↔ (x : ℤ) = (p : ℤ) + (d : ℤ) ∨ (x : ℤ) = (p : ℤ) - (d : ℤ) := by
      unfold Nat.dist; omega
    by_cases h1' : (x : ℤ) = (p : ℤ) + (d : ℤ)
    · have hne1 : (p : ℤ) + (d : ℤ) ≠ (p : ℤ) - (d : ℤ) := by omega
      have hd' : Nat.dist p x = d := hiff.mpr (Or.inl h1')
      simp only [hd', h1', hne1, ↓reduceIte, add_zero]
    · by_cases h2' : (x : ℤ) = (p : ℤ) - (d : ℤ)
      · have hne2 : (p : ℤ) - (d : ℤ) ≠ (p : ℤ) + (d : ℤ) := by omega
        have hd' : Nat.dist p x = d := hiff.mpr (Or.inr h2')
        simp only [hd', h2', hne2, ↓reduceIte, zero_add]
      · have hd' : Nat.dist p x ≠ d := fun h => (hiff.mp h).elim h1' h2'
        simp only [hd', h1', h2', ↓reduceIte, add_zero]
  rw [hadd_sum]
  have hterm : ∀ k : ℤ, (∑ x ∈ EGK P s, if (x : ℤ) = k then w x else 0) = wExt P s w k := fun k => by
    unfold wExt
    by_cases hk : 0 ≤ k ∧ k.toNat ∈ EGK P s
    · simp only [hk, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single k.toNat]
      · simp [Int.toNat_of_nonneg hk.1]
      · intro x _ hxne; simp only [ite_eq_right_iff]; intro heq; exfalso; apply hxne; omega
      · intro hnot; exact absurd hk.2 hnot
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro x hx; simp only [ite_eq_right_iff]; intro heq
      exfalso; apply hk; refine ⟨by omega, ?_⟩
      have : k.toNat = x := by omega
      rwa [this]
  rw [hterm, hterm]

/-- Key algebraic identity: for `d ≥ 1`, `M w d = fullH w d + fullH w (-d)`. -/
lemma M_sum_eq_fullH_add {P : Finset ℕ} {s : ℤ} (ht : (P, s) ∈ TGK) (w : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ x ∈ EGK P s, MGK P s d x * w x = fullH P s w (d : ℤ) + fullH P s w (-(d : ℤ)) := by
  obtain ⟨hmem, _, _, hQU, _, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have hsub : ∑ x ∈ EGK P s, MGK P s d x * w x =
      (∑ x ∈ EGK P s, ((P.filter fun p => Nat.dist p x = d).card : ℝ) * w x) -
      (∑ x ∈ EGK P s, ((QGK P s |>.filter fun q => Nat.dist q x = d).card : ℝ) * w x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold MGK; ring
  rw [hsub, sum_filter_dist_eq hPU' w hd, sum_filter_dist_eq hQU w hd]
  have hinjQ : Set.InjOn (fun x : ℕ => ((x : ℤ) + s).toNat) (P : Set ℕ) := fun x hx y hy hxy => by
    dsimp only at hxy
    have hx' := toNat_add_s_eq (hPU' hx) hsI
    have hy' := toNat_add_s_eq (hPU' hy) hsI
    omega
  have hsumQ : ∑ q ∈ QGK P s, (wExt P s w ((q : ℤ) + (d : ℤ)) + wExt P s w ((q : ℤ) - (d : ℤ))) =
      ∑ p ∈ P, (wExt P s w ((p : ℤ) + s + (d : ℤ)) + wExt P s w ((p : ℤ) + s - (d : ℤ))) := by
    rw [QGK_eq_image, Finset.sum_image hinjQ]
    exact Finset.sum_congr rfl fun p hp => by rw [toNat_add_s_eq (hPU' hp) hsI]
  rw [hsumQ, Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold fullH
  have h1 : ∑ p ∈ P, wExt P s w ((p : ℤ) + -(d : ℤ)) = ∑ p ∈ P, wExt P s w ((p : ℤ) - (d : ℤ)) :=
    Finset.sum_congr rfl fun p _ => by rw [← sub_eq_add_neg]
  have h2 : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - -(d : ℤ)) = ∑ p ∈ P, wExt P s w ((p : ℤ) + s + (d : ℤ)) :=
    Finset.sum_congr rfl fun p _ => by congr 1; ring
  rw [h1, h2]; ring

/-- Unifying `AddSubgroup ℝ` equivalence via telescoping `fullH k - fullH (k + s)`:
for ANY `S : AddSubgroup ℝ`, `M w ∈ S ↔ ∀ r : ℤ, fullH w r ∈ S`! -/
theorem M_mem_subgrp_iff_fullH {P : Finset ℕ} {s : ℤ} (ht : (P, s) ∈ TGK)
    (S : AddSubgroup ℝ) (w : ℕ → ℝ) :
    (∀ d ∈ JGK, (∑ x ∈ EGK P s, MGK P s d x * w x) ∈ S) ↔ (∀ r : ℤ, fullH P s w r ∈ S) := by
  constructor
  · intro hM
    obtain ⟨hmem, hs_ne, _, hQU, _, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
    have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
    have hdisjP : Disjoint P (EGK P s) := Finset.disjoint_left.mpr fun x hxP hxE =>
      (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
    have hdisjQ : Disjoint (QGK P s) (EGK P s) := Finset.disjoint_left.mpr fun x hxQ hxE =>
      (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_right _ hxQ)
    -- Step 1: For all `k : ℤ`, `fullH k - fullH (k + s) ∈ S`!
    have hdiff : ∀ k : ℤ, fullH P s w k - fullH P s w (k + s) ∈ S := by
      intro k
      have hrewrite : fullH P s w k - fullH P s w (k + s) =
          fullH P s w (k.natAbs : ℤ) + fullH P s w (-(k.natAbs : ℤ)) := by
        unfold fullH
        have h1 : ∀ z : ℤ, ∑ p ∈ P, wExt P s w ((p : ℤ) + s - (z + s)) =
            ∑ p ∈ P, wExt P s w ((p : ℤ) + (-z)) := fun z =>
          Finset.sum_congr rfl fun p _ => by congr 1; ring
        have h2 : ∀ z : ℤ, ∑ p ∈ P, wExt P s w ((p : ℤ) + (z + s)) =
            ∑ p ∈ P, wExt P s w ((p : ℤ) + s - (-z)) := fun z =>
          Finset.sum_congr rfl fun p _ => by congr 1; ring
        rw [h1 k, h2 k]
        by_cases hk : 0 ≤ k
        · have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
          rw [hkn]; ring
        · have hkn : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
          rw [hkn, neg_neg]; ring
      rw [hrewrite]
      by_cases hk0 : k.natAbs = 0
      · rw [hk0, Nat.cast_zero, neg_zero]
        have h0 : fullH P s w 0 = 0 := by
          unfold fullH
          have hL : ∑ p ∈ P, wExt P s w ((p : ℤ) + 0) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              rw [add_zero, wExt_nat]; simp [Finset.disjoint_left.mp hdisjP hp]
          have hR : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - 0) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have hq : ((p : ℤ) + s).toNat ∈ QGK P s := by
                rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp
              have hcast := toNat_add_s_eq (hPU' hp) hsI
              rw [sub_zero, ← hcast, wExt_nat]; simp [Finset.disjoint_left.mp hdisjQ hq]
          rw [hL, hR, sub_self]
        rw [h0, add_zero]; exact S.zero_mem
      · by_cases hk1024 : k.natAbs ≤ 1024
        · rw [← M_sum_eq_fullH_add ht w (Nat.pos_of_ne_zero hk0)]
          exact hM k.natAbs (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk1024⟩)
        · have h0 : ∀ r : ℤ, (r < -510 ∨ 510 < r) → fullH P s w r = 0 := fun r hr => by
            unfold fullH
            have hL : ∑ p ∈ P, wExt P s w ((p : ℤ) + r) = 0 :=
              Finset.sum_eq_zero fun p hp => by
                apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
                have := mem_UGK_bounds (hPU' hp)
                have := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1; omega
            have hR : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) = 0 :=
              Finset.sum_eq_zero fun p hp => by
                apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
                have := mem_UGK_bounds (hPU' hp)
                have := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1
                have := Finset.mem_Icc.mp hsI; omega
            rw [hL, hR, sub_self]
          rw [h0 _ (Or.inr (by omega)), h0 _ (Or.inl (by omega)), add_zero]
          exact S.zero_mem
    -- Step 2: `fullH r = 0` for `|r| > 510`
    have hzero : ∀ r : ℤ, (r < -510 ∨ 510 < r) → fullH P s w r = 0 := fun r hr => by
      unfold fullH
      have hL : ∑ p ∈ P, wExt P s w ((p : ℤ) + r) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
          have := mem_UGK_bounds (hPU' hp)
          have := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1; omega
      have hR : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
          have := mem_UGK_bounds (hPU' hp)
          have := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1
          have := Finset.mem_Icc.mp hsI; omega
      rw [hL, hR, sub_self]
    -- Step 3: Telescope!
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hind : ∀ n : ℕ, ∀ r : ℤ, r ≤ -511 + (n : ℤ) → fullH P s w r ∈ S := by
        intro n
        induction n with
        | zero => intro r hr; rw [hzero r (Or.inl (by omega))]; exact S.zero_mem
        | succ n ih =>
          intro r hr
          have hnext : fullH P s w (r + s) ∈ S := ih (r + s) (by omega)
          have hcur := S.add_mem (hdiff r) hnext
          simpa only [sub_add_cancel] using hcur
      intro r
      exact hind (max (r + 511) 0).toNat r (by omega)
    · have hind : ∀ n : ℕ, ∀ r : ℤ, 511 - (n : ℤ) ≤ r → fullH P s w r ∈ S := by
        intro n
        induction n with
        | zero => intro r hr; rw [hzero r (Or.inr (by omega))]; exact S.zero_mem
        | succ n ih =>
          intro r hr
          have hnext : fullH P s w (r + s) ∈ S := ih (r + s) (by omega)
          have hcur := S.add_mem (hdiff r) hnext
          simpa only [sub_add_cancel] using hcur
      intro r
      exact hind (max (511 - r) 0).toNat r (by omega)
  · intro hH d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [M_sum_eq_fullH_add ht w hd1]
    exact S.add_mem (hH (d : ℤ)) (hH (-(d : ℤ)))

/-! ## Section 3: Half-Coordinate Representation & `halfH` -/

/-- Half-coordinate weight `hwFn hx = w (263 + 2 * hx)` if `fromHalf hx ∈ E`, else `0`. -/
def hwFn (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (hx : ℤ) : ℝ :=
  wExt P s w (263 + 2 * hx)

lemma hwFn_eq_wExt {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ} (hx : ℕ) :
    hwFn P s w (hx : ℤ) = if fromHalf hx ∈ EGK P s then w (fromHalf hx) else 0 := by
  unfold hwFn fromHalf
  have : (263 : ℤ) + 2 * (hx : ℤ) = ((263 + 2 * hx : ℕ) : ℤ) := by push_cast; ring
  rw [this, wExt_nat]

lemma hwFn_zero_of_outside {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ} {hx : ℤ}
    (h : hx < 0 ∨ 120 < hx) : hwFn P s w hx = 0 := by
  unfold hwFn
  apply wExt_eq_zero_of_notMem
  rintro ⟨h0, hE⟩
  have hb := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1
  omega

/-- Half-coordinate image of `S ⊆ UGK` inside `Finset ℕ` (elements in `0..120`). -/
def halfSet (S : Finset ℕ) : Finset ℕ :=
  S.image fun x => (x - 263) / 2

lemma mem_halfSet_iff {S : Finset ℕ} (hSU : S ⊆ UGK) {hx : ℕ} :
    hx ∈ halfSet S ↔ fromHalf hx ∈ S := by
  unfold halfSet
  constructor
  · intro h
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx', _, rfl, _⟩ := mem_UGK_iff.mp (hSU hxS)
    have : (fromHalf hx' - 263) / 2 = hx' := by unfold fromHalf; omega
    rwa [this]
  · intro h
    refine Finset.mem_image.mpr ⟨fromHalf hx, h, ?_⟩
    unfold fromHalf; omega

lemma halfSet_le_120 {S : Finset ℕ} (hSU : S ⊆ UGK) {hx : ℕ} (h : hx ∈ halfSet S) : hx ≤ 120 := by
  have hxS := (mem_halfSet_iff hSU).mp h
  obtain ⟨hx', hle, heq, _⟩ := mem_UGK_iff.mp (hSU hxS)
  have : hx = hx' := fromHalf_injective heq
  omega

/-- Half-coordinate palindromic row `halfH P s hs w hr`. -/
def halfH (P : Finset ℕ) (s hs : ℤ) (w : ℕ → ℝ) (hr : ℤ) : ℝ :=
  (∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hr)) -
  (∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr))

lemma fullH_two_mul_eq_halfH {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (w : ℕ → ℝ) (hr : ℤ) :
    fullH P s w (2 * hr) = halfH P s hs w hr := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hinj : Set.InjOn (fun x : ℕ => (x - 263) / 2) (P : Set ℕ) := fun x hx y hy hxy => by
    dsimp only at hxy
    obtain ⟨x', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hx)
    obtain ⟨y', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hy)
    unfold fromHalf at hxy ⊢; omega
  unfold fullH halfH halfSet
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => by
      obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
      unfold hwFn fromHalf; congr 1; omega
  · exact Finset.sum_congr rfl fun p hp => by
      obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
      unfold hwFn fromHalf; congr 1; omega

/-- Half-coordinate equivalence modulo ANY `S : AddSubgroup ℝ`:
`(∀ d ∈ JGK, M w d ∈ S) ↔ (∀ hr : ℤ, halfH P s hs w hr ∈ S)`! -/
theorem M_mem_subgrp_iff_halfH {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (S : AddSubgroup ℝ) (w : ℕ → ℝ) :
    (∀ d ∈ JGK, (∑ x ∈ EGK P s, MGK P s d x * w x) ∈ S) ↔ (∀ hr : ℤ, halfH P s hs w hr ∈ S) := by
  rw [M_mem_subgrp_iff_fullH ht S w]
  constructor
  · intro h hr; rw [← fullH_two_mul_eq_halfH ht hs_eq w hr]; exact h (2 * hr)
  · intro h r
    by_cases hev : r % 2 = 0
    · have hr : r = 2 * (r / 2) := by omega
      rw [hr, fullH_two_mul_eq_halfH ht hs_eq w (r / 2)]
      exact h (r / 2)
    · have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
      have hodd : ∀ k : ℤ, k % 2 = 0 → wExt P s w k = 0 := fun k hk => by
        apply wExt_eq_zero_of_notMem; rintro ⟨_, hE⟩
        obtain ⟨x', _, hx', _⟩ := mem_UGK_iff.mp (Finset.mem_sdiff.mp hE).1
        unfold fromHalf at hx'; omega
      unfold fullH
      have hL : ∑ p ∈ P, wExt P s w ((p : ℤ) + r) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
          apply hodd; unfold fromHalf; omega
      have hR : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
          apply hodd; unfold fromHalf; omega
      rw [hL, hR, sub_self]; exact S.zero_mem

lemma validGK_iff_halfH {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (w : ℕ → ℝ) :
    validGK P s w ↔
      (∀ x ∈ EGK P s, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ hr : ℤ, halfH P s hs w hr = 0) := by
  unfold validGK
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hr => mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mp (fun d hd => mem_bot_iff.mpr (h2 d hd)) hr)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mpr (fun hr => mem_bot_iff.mpr (h2 hr)) d hd)⟩

lemma halfH_sym {P : Finset ℕ} {s hs : ℤ} (w : ℕ → ℝ) (hr : ℤ) :
    halfH P s hs w (hs - hr) = -halfH P s hs w hr := by
  unfold halfH
  have h1 : ∀ hp : ℕ, (hp : ℤ) + (hs - hr) = (hp : ℤ) + hs - hr := fun hp => by ring
  have h2 : ∀ hp : ℕ, (hp : ℤ) + hs - (hs - hr) = (hp : ℤ) + hr := fun hp => by ring
  simp only [h1, h2]; ring

lemma halfH_add {P : Finset ℕ} {s hs : ℤ} (w1 w2 : ℕ → ℝ) (hr : ℤ) :
    halfH P s hs (fun x => w1 x + w2 x) hr = halfH P s hs w1 hr + halfH P s hs w2 hr := by
  unfold halfH hwFn wExt
  have hsplit : ∀ k : ℤ,
      (if 0 ≤ k ∧ k.toNat ∈ EGK P s then w1 k.toNat + w2 k.toNat else 0) =
      (if 0 ≤ k ∧ k.toNat ∈ EGK P s then w1 k.toNat else 0) +
      (if 0 ≤ k ∧ k.toNat ∈ EGK P s then w2 k.toNat else 0) := fun k => by split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]; ring

lemma halfH_smul {P : Finset ℕ} {s hs : ℤ} (c : ℝ) (w : ℕ → ℝ) (hr : ℤ) :
    halfH P s hs (fun x => c * w x) hr = c * halfH P s hs w hr := by
  unfold halfH hwFn wExt
  have hsplit : ∀ k : ℤ,
      (if 0 ≤ k ∧ k.toNat ∈ EGK P s then c * w k.toNat else 0) =
      c * (if 0 ≤ k ∧ k.toNat ∈ EGK P s then w k.toNat else 0) := fun k => by split_ifs <;> ring
  simp only [hsplit, ← Finset.mul_sum]; ring

/-! ## Section 4: Symmetric-`P` Exclusion (`¬ isExtraGK ∧ ¬ isLossGK`) -/

/-- If `P` is symmetric (`hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P`), then for ANY `S : AddSubgroup ℝ`,
`halfH w ∈ S` forces `hwFn z - hwFn (mSum - z) ∈ S` for all `z : ℤ`! -/
theorem sym_P_mirror_diff_mem {P : Finset ℕ} {s hs : ℤ} (S : AddSubgroup ℝ)
    {w : ℕ → ℝ} (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S) (hPne : (halfSet P).Nonempty)
    (hsym : let hp0 := (halfSet P).min' hPne
            let hp1 := (halfSet P).max' hPne
            ∀ k ≤ hp1 - hp0, (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P)) :
    let hp0 := (halfSet P).min' hPne
    let hp1 := (halfSet P).max' hPne
    ∀ z : ℤ, hwFn P s w z - hwFn P s w ((hp0 : ℤ) + (hp1 : ℤ) + hs - z) ∈ S := by
  intro hp0 hp1
  set mSum : ℤ := (hp0 : ℤ) + (hp1 : ℤ) + hs
  have hbij : ∀ hp ∈ halfSet P, hp0 + hp1 - hp ∈ halfSet P := fun hp hpm => by
    have hge := Finset.min'_le _ hp hpm; have hle := Finset.le_max' _ hp hpm
    have h1' : hp0 + (hp - hp0) ∈ halfSet P := by rwa [Nat.add_sub_cancel' hge]
    have h2' := (hsym (hp - hp0) (by omega)).mp h1'
    have h3' : hp1 - (hp - hp0) = hp0 + hp1 - hp := by omega
    rwa [← h3']
  -- For any `hr`, `halfH hr = ∑ hp ∈ halfSet P, (hwFn (hp + hr) - hwFn (mSum - (hp + hr)))`
  have hH_rew : ∀ hr : ℤ, halfH P s hs w hr =
      ∑ hp ∈ halfSet P, (hwFn P s w ((hp : ℤ) + hr) - hwFn P s w (mSum - ((hp : ℤ) + hr))) := by
    intro hr
    unfold halfH
    have hR : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr) =
        ∑ hp ∈ halfSet P, hwFn P s w (mSum - ((hp : ℤ) + hr)) := by
      refine Finset.sum_bij (fun hp _ => hp0 + hp1 - hp) hbij ?_ ?_ ?_
      · intro a ha b hb hab
        have := Finset.le_max' _ a ha; have := Finset.le_max' _ b hb; omega
      · intro b hb
        refine ⟨hp0 + hp1 - b, hbij b hb, ?_⟩
        have := Finset.min'_le _ b hb; have := Finset.le_max' _ b hb; omega
      · intro hp hpm
        have := Finset.min'_le _ hp hpm; have := Finset.le_max' _ hp hpm
        congr 1; omega
    rw [hR, Finset.sum_sub_distrib]
  -- Strong induction on `n : ℕ` starting from `z0 = min 0 (mSum - 120) - 1`:
  -- for all `z ≤ z0`, both `z < 0` and `mSum - z > 120`, so `δ z = 0`!
  let z0 : ℤ := min 0 (mSum - 120) - 1
  let δ : ℤ → ℝ := fun z => hwFn P s w z - hwFn P s w (mSum - z)
  have hδ_le : ∀ z : ℤ, z ≤ z0 → δ z = 0 := fun z hz => by
    dsimp only [δ]
    have h1 : z < 0 := by omega
    have h2 : 120 < mSum - z := by omega
    rw [hwFn_zero_of_outside (Or.inl h1), hwFn_zero_of_outside (Or.inr h2), sub_self]
  have hind : ∀ n : ℕ, δ (z0 + (n : ℤ)) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hHr := hH ((z0 + (n : ℤ)) - (hp1 : ℤ))
      rw [hH_rew] at hHr
      have hp1_mem : hp1 ∈ halfSet P := Finset.max'_mem _ _
      rw [← Finset.add_sum_erase _ _ hp1_mem] at hHr
      have hhead : hwFn P s w ((hp1 : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ))) -
          hwFn P s w (mSum - ((hp1 : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ)))) = δ (z0 + (n : ℤ)) := by
        dsimp only [δ]; congr 2 <;> ring
      rw [hhead] at hHr
      have htail : ∑ hp ∈ (halfSet P).erase hp1,
          (hwFn P s w ((hp : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ))) -
           hwFn P s w (mSum - ((hp : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ))))) ∈ S := by
        refine S.sum_mem fun hp hpm => ?_
        have hne : hp ≠ hp1 := (Finset.mem_erase.mp hpm).1
        have hle : hp ≤ hp1 := Finset.le_max' _ hp (Finset.mem_erase.mp hpm).2
        have hlt : hp < hp1 := lt_of_le_of_ne hle hne
        by_cases hbig : hp1 - hp ≤ n
        · have hsub := ih (n - (hp1 - hp)) (by omega)
          have heq : (hp : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ)) = z0 + ((n - (hp1 - hp) : ℕ) : ℤ) := by omega
          simpa only [δ, heq] using hsub
        · have hle0 : (hp : ℤ) + ((z0 + (n : ℤ)) - (hp1 : ℤ)) ≤ z0 := by omega
          have h0 := hδ_le _ hle0
          dsimp only [δ] at h0; rw [h0]; exact S.zero_mem
      have hres := S.sub_mem hHr htail
      simpa only [add_sub_cancel_right] using hres
  intro z
  by_cases hz : z ≤ z0
  · rw [show hwFn P s w z - hwFn P s w (mSum - z) = δ z from rfl, hδ_le z hz]
    exact S.zero_mem
  · have := hind (z - z0).toNat
    have heq : z0 + (((z - z0).toNat : ℕ) : ℤ) = z := by omega
    rwa [heq] at this

/-- Every symmetric `P` (with `(P, s) ∈ TGK`) is NEITHER `extra` NOR `loss`! -/
theorem sym_P_not_extra_not_loss {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hPne : (halfSet P).Nonempty)
    (hsym : let hp0 := (halfSet P).min' hPne
            let hp1 := (halfSet P).max' hPne
            ∀ k ≤ hp1 - hp0, (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P)) :
    ¬ isExtraGK (P, s) ∧ ¬ isLossGK (P, s) := by
  set hp0 := (halfSet P).min' hPne
  set hp1 := (halfSet P).max' hPne
  set mSum : ℤ := (hp0 : ℤ) + (hp1 : ℤ) + hs
  have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
  have hbij : ∀ hp ∈ halfSet P, hp0 + hp1 - hp ∈ halfSet P := fun hp hpm => by
    have hge := Finset.min'_le _ hp hpm; have hle := Finset.le_max' _ hp hpm
    have h1' : hp0 + (hp - hp0) ∈ halfSet P := by rwa [Nat.add_sub_cancel' hge]
    have h2' := (hsym (hp - hp0) (by omega)).mp h1'
    have h3' : hp1 - (hp - hp0) = hp0 + hp1 - hp := by omega
    rwa [← h3']
  -- Helper: any mirror-symmetric function `v` has `halfH P s hs v hr = 0` for all `hr`!
  have hsym_valid : ∀ v : ℕ → ℝ,
      (∀ z : ℤ, hwFn P s v z = hwFn P s v (mSum - z)) →
      ∀ hr : ℤ, halfH P s hs v hr = 0 := by
    intro v hvs hr
    unfold halfH
    have hR : ∑ hp ∈ halfSet P, hwFn P s v ((hp : ℤ) + hs - hr) =
        ∑ hp ∈ halfSet P, hwFn P s v (mSum - ((hp : ℤ) + hr)) := by
      refine Finset.sum_bij (fun hp _ => hp0 + hp1 - hp) hbij ?_ ?_ ?_
      · intro a ha b hb hab
        have := Finset.le_max' _ a ha; have := Finset.le_max' _ b hb; omega
      · intro b hb
        refine ⟨hp0 + hp1 - b, hbij b hb, ?_⟩
        have := Finset.min'_le _ b hb; have := Finset.le_max' _ b hb; omega
      · intro hp hpm
        have := Finset.min'_le _ hp hpm; have := Finset.le_max' _ hp hpm
        congr 1; omega
    rw [hR, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun hp _ => sub_eq_zero.mpr (hvs _)
  -- Mirror half-set `Ghalf`: lower representatives of mirror pairs `{hx, mSum - hx} ⊆ halfSet E`
  let Ehalf := halfSet (EGK P s)
  let Ghalf : Finset ℕ := Ehalf.filter fun hx =>
    (hx : ℤ) ≤ mSum - (hx : ℤ) ∧ 0 ≤ mSum - (hx : ℤ) ∧ (mSum - (hx : ℤ)).toNat ∈ Ehalf
  let G : Finset ℕ := Ghalf.image fromHalf
  have hGE : G ⊆ EGK P s := fun x hx => by
    obtain ⟨hx', hmem, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_halfSet_iff hEU).mp (Finset.mem_filter.mp hmem).1
  -- Show `saturateGK P s G`!
  have hsatG : saturateGK P s G := by
    intro w hwG hMw x hxE
    have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup :=
      (M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mp fun d hd => mem_zSubgroup_iff.mpr (hMw d hd)
    have hdiff := sym_P_mirror_diff_mem zSubgroup hH hPne hsym
    have hxH : (x - 263) / 2 ∈ Ehalf := Finset.mem_image_of_mem _ hxE
    obtain ⟨hx, _, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
    have hxH' : hx ∈ Ehalf := (mem_halfSet_iff hEU).mpr hxE
    rw [← mem_zSubgroup_iff]
    have hwx_eq : w (fromHalf hx) = hwFn P s w (hx : ℤ) := by
      rw [hwFn_eq_wExt]; simp [hxE]
    rw [hwx_eq]
    by_cases hmir : 0 ≤ mSum - (hx : ℤ) ∧ (mSum - (hx : ℤ)).toNat ∈ Ehalf
    · set hy : ℕ := (mSum - (hx : ℤ)).toNat
      have hy_eq : (hy : ℤ) = mSum - (hx : ℤ) := by omega
      have hyE : fromHalf hy ∈ EGK P s := (mem_halfSet_iff hEU).mp hmir.2
      by_cases hle : (hx : ℤ) ≤ mSum - (hx : ℤ)
      · have hxG : fromHalf hx ∈ G :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxH', hle, hmir⟩)
        rw [← hwx_eq]; exact mem_zSubgroup_iff.mpr (hwG _ hxG)
      · have hyG : fromHalf hy ∈ G := by
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hmir.2, by omega, by omega, ?_⟩)
          have : (mSum - (hy : ℤ)).toNat = hx := by omega
          rwa [this]
        have hwy : hwFn P s w (mSum - (hx : ℤ)) ∈ zSubgroup := by
          rw [← hy_eq, hwFn_eq_wExt]; simp only [hyE, ↓reduceIte]
          exact mem_zSubgroup_iff.mpr (hwG _ hyG)
        have hres := zSubgroup.add_mem (hdiff (hx : ℤ)) hwy
        have hEq : hwFn P s w (hx : ℤ) =
            hwFn P s w (hx : ℤ) - hwFn P s w ((hp0 : ℤ) + (hp1 : ℤ) + hs - (hx : ℤ)) +
            hwFn P s w (mSum - (hx : ℤ)) := by dsimp only [mSum]; ring
        rw [hEq]; exact hres
    · have hmir0 : hwFn P s w (mSum - (hx : ℤ)) = 0 := by
        unfold hwFn wExt
        split_ifs with h0
        · exfalso; apply hmir
          obtain ⟨hy, _, hy_eq, _⟩ := mem_UGK_iff.mp (hEU h0.2)
          have hmy : mSum - (hx : ℤ) = (hy : ℤ) := by unfold fromHalf at hy_eq; omega
          refine ⟨by omega, ?_⟩
          have : (mSum - (hx : ℤ)).toNat = hy := by omega
          rw [this]; exact (mem_halfSet_iff hEU).mpr (hy_eq ▸ h0.2)
        · rfl
      have h1 := hdiff (hx : ℤ)
      rw [hmir0, sub_zero] at h1
      exact h1
  constructor
  · -- Part 1: `¬ isExtraGK (P, s)` because any `recoverGK F` has `G.card ≤ F.card`!
    rintro ⟨F, hFE, hrecF, hnoSat⟩
    have hcard : G.card ≤ F.card := by
      -- For every `a ∈ Ghalf`, `F` must meet `{fromHalf a, fromHalf (mSum - a).toNat}`!
      let pairOf : ℕ → Finset ℕ := fun a => {fromHalf a, fromHalf (mSum - (a : ℤ)).toNat}
      have hmeet : ∀ a ∈ Ghalf, ∃ y ∈ F, y ∈ pairOf a := by
        intro a ha
        have haF := Finset.mem_filter.mp ha
        set b : ℕ := (mSum - (a : ℤ)).toNat
        have hb_eq : (b : ℤ) = mSum - (a : ℤ) := by omega
        have haE : fromHalf a ∈ EGK P s := (mem_halfSet_iff hEU).mp haF.1
        have hbE : fromHalf b ∈ EGK P s := (mem_halfSet_iff hEU).mp haF.2.2.2
        by_contra hnone; push Not at hnone
        let v : ℕ → ℝ := fun x => if x = fromHalf a ∨ x = fromHalf b then 1 else 0
        have hvF : ∀ x ∈ F, v x = 0 := fun x hxF => by
          dsimp only [v]; split_ifs with h1
          · exfalso; exact hnone x hxF (by simp only [pairOf, Finset.mem_insert, Finset.mem_singleton]; exact h1)
          · rfl
        have hvsym : ∀ z : ℤ, hwFn P s v z = hwFn P s v (mSum - z) := fun z => by
          have heval : ∀ z' : ℤ, hwFn P s v z' = if z' = (a : ℤ) ∨ z' = (b : ℤ) then 1 else 0 := fun z' => by
            by_cases h1 : z' = (a : ℤ) ∨ z' = (b : ℤ)
            · simp only [h1, ↓reduceIte]
              rcases h1 with rfl | rfl
              · rw [hwFn_eq_wExt]; simp only [haE, ↓reduceIte, v, true_or]
              · rw [hwFn_eq_wExt]; simp only [hbE, ↓reduceIte, v, or_true]
            · simp only [h1, ↓reduceIte]
              unfold hwFn wExt; split_ifs with h0
              · dsimp only [v]; split_ifs with h2
                · exfalso; apply h1
                  rcases h2 with h2 | h2 <;> unfold fromHalf at h2 <;> omega
                · rfl
              · rfl
          rw [heval z, heval (mSum - z)]
          have hiff : (z = (a : ℤ) ∨ z = (b : ℤ)) ↔ (mSum - z = (a : ℤ) ∨ mSum - z = (b : ℤ)) := by omega
          exact if_congr hiff rfl rfl
        have hMv : ∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * v x = 0 := fun d hd =>
          mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ v).mpr (fun hr => mem_bot_iff.mpr (hsym_valid v hvsym hr)) d hd)
        have hv0 := hrecF v hvF hMv (fromHalf a) haE
        dsimp only [v] at hv0
        simp only [true_or, ↓reduceIte] at hv0
        norm_num at hv0
      -- Pick a witness `f(a) ∈ F ∩ pairOf a` for each `a ∈ Ghalf`; `f` is injective on `Ghalf`!
      choose f hfF hfP using hmeet
      have hfinj : Set.InjOn (fun a => if h : a ∈ Ghalf then f a h else 0) (Ghalf : Set ℕ) := by
        intro a1 ha1 a2 ha2 hfeq
        have ha1' : a1 ∈ Ghalf := Finset.mem_coe.mp ha1
        have ha2' : a2 ∈ Ghalf := Finset.mem_coe.mp ha2
        dsimp only at hfeq
        simp only [ha1', ha2', ↓reduceDIte] at hfeq
        have hp1 := hfP a1 ha1'
        have hp2 := hfP a2 ha2'
        rw [hfeq] at hp1
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        have hle1 := (Finset.mem_filter.mp ha1').2.1
        have hle2 := (Finset.mem_filter.mp ha2').2.1
        have hnn1 := (Finset.mem_filter.mp ha1').2.2.1
        have hnn2 := (Finset.mem_filter.mp ha2').2.2.1
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · have : fromHalf a1 = fromHalf a2 := h1.symm.trans h2
          exact fromHalf_injective this
        · have : fromHalf a1 = fromHalf (mSum - (a2 : ℤ)).toNat := h1.symm.trans h2
          have h' := fromHalf_injective this; omega
        · have : fromHalf (mSum - (a1 : ℤ)).toNat = fromHalf a2 := h1.symm.trans h2
          have h' := fromHalf_injective this; omega
        · have : fromHalf (mSum - (a1 : ℤ)).toNat = fromHalf (mSum - (a2 : ℤ)).toNat := h1.symm.trans h2
          have h' := fromHalf_injective this; omega
      have hcard1 : G.card = Ghalf.card := Finset.card_image_of_injective _ fromHalf_injective
      have hcard2 : Ghalf.card ≤ F.card := by
        calc Ghalf.card = (Ghalf.image (fun a => if h : a ∈ Ghalf then f a h else 0)).card :=
              (Finset.card_image_of_injOn hfinj).symm
          _ ≤ F.card := Finset.card_le_card fun y hy => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
              simp only [ha, ↓reduceDIte]; exact hfF a ha
      omega
    exact hnoSat G hGE hcard hsatG
  · -- Part 2: `¬ isLossGK (P, s)`: binary vector `v(x) = 1` iff `mirror(x) ∈ E` dominates every valid `w`!
    rintro ⟨w, hval, hstrict⟩
    let v : ℕ → ℝ := fun x =>
      if x ∈ EGK P s ∧ 0 ≤ mSum - (((x - 263) / 2 : ℕ) : ℤ) ∧
         (mSum - (((x - 263) / 2 : ℕ) : ℤ)).toNat ∈ Ehalf then 1 else 0
    have hv_bin : ∀ x ∈ EGK P s, v x = 0 ∨ v x = 1 := fun x _ => by
      dsimp only [v]; split_ifs <;> simp
    have hv_sym : ∀ z : ℤ, hwFn P s v z = hwFn P s v (mSum - z) := fun z => by
      have heval : ∀ z' : ℤ, hwFn P s v z' =
          if 0 ≤ z' ∧ z'.toNat ∈ Ehalf ∧ 0 ≤ mSum - z' ∧ (mSum - z').toNat ∈ Ehalf then 1 else 0 := fun z' => by
        by_cases h1 : 0 ≤ z' ∧ z'.toNat ∈ Ehalf ∧ 0 ≤ mSum - z' ∧ (mSum - z').toNat ∈ Ehalf
        · simp only [h1, and_self, ↓reduceIte]
          have hE : fromHalf z'.toNat ∈ EGK P s := (mem_halfSet_iff hEU).mp h1.2.1
          have hzeq : z' = (z'.toNat : ℤ) := by omega
          rw [hzeq, hwFn_eq_wExt]; simp only [hE, ↓reduceIte, v]
          have hdiv : (fromHalf z'.toNat - 263) / 2 = z'.toNat := by unfold fromHalf; omega
          simp only [hdiv, ← hzeq, h1.2.2.1, h1.2.2.2, and_self, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
          unfold hwFn wExt; split_ifs with h0
          · dsimp only [v]; split_ifs with h2
            · exfalso; apply h1
              obtain ⟨hx, _, hx_eq, _⟩ := mem_UGK_iff.mp (hEU h0.2)
              have hzeq : z' = (hx : ℤ) := by unfold fromHalf at hx_eq; omega
              have hdiv : ((263 + 2 * z').toNat - 263) / 2 = hx := by rw [hx_eq]; unfold fromHalf; omega
              rw [hdiv, ← hzeq] at h2
              have hzto : z'.toNat = hx := by omega
              refine ⟨by omega, ?_, h2.2.1, h2.2.2⟩
              rw [hzto]; exact (mem_halfSet_iff hEU).mpr (hx_eq ▸ h0.2)
            · rfl
          · rfl
      rw [heval z, heval (mSum - z)]
      have hiff : (0 ≤ z ∧ z.toNat ∈ Ehalf ∧ 0 ≤ mSum - z ∧ (mSum - z).toNat ∈ Ehalf) ↔
          (0 ≤ mSum - z ∧ (mSum - z).toNat ∈ Ehalf ∧ 0 ≤ mSum - (mSum - z) ∧ (mSum - (mSum - z)).toNat ∈ Ehalf) := by
        have hsub : mSum - (mSum - z) = z := by ring
        rw [hsub]; tauto
      exact if_congr hiff rfl rfl
    have hv_val : validGK P s v :=
      (validGK_iff_halfH ht hs_eq v).mpr
        ⟨fun x _ => by dsimp only [v]; split_ifs <;> norm_num, hsym_valid v hv_sym⟩
    have hw_H : ∀ hr : ℤ, halfH P s hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
      mem_bot_iff.mpr (((validGK_iff_halfH ht hs_eq w).mp hval).2 hr)
    have hw_sym := sym_P_mirror_diff_mem ⊥ hw_H hPne hsym
    have hle_pt : ∀ x ∈ EGK P s ∩ BGK, w x ≤ v x := fun x hx => by
      have hxE : x ∈ EGK P s := (Finset.mem_inter.mp hx).1
      obtain ⟨hx', _, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
      have hdiv : (fromHalf hx' - 263) / 2 = hx' := by unfold fromHalf; omega
      dsimp only [v]; rw [hdiv]
      split_ifs with h1
      · exact (hval.1 _ hxE).2
      · have hmir0 : hwFn P s w (mSum - (hx' : ℤ)) = 0 := by
          unfold hwFn wExt; split_ifs with h0
          · exfalso; apply h1
            obtain ⟨hy, _, hy_eq, _⟩ := mem_UGK_iff.mp (hEU h0.2)
            have hmy : mSum - (hx' : ℤ) = (hy : ℤ) := by unfold fromHalf at hy_eq; omega
            refine ⟨hxE, by omega, ?_⟩
            have : (mSum - (hx' : ℤ)).toNat = hy := by omega
            rw [this]; exact (mem_halfSet_iff hEU).mpr (hy_eq ▸ h0.2)
          · rfl
        have hdiff := mem_bot_iff.mp (hw_sym (hx' : ℤ))
        rw [hmir0, sub_zero, hwFn_eq_wExt] at hdiff
        simp only [hxE, ↓reduceIte] at hdiff
        linarith
    have hsum_le : ∑ x ∈ EGK P s ∩ BGK, w x ≤ ∑ x ∈ EGK P s ∩ BGK, v x :=
      Finset.sum_le_sum hle_pt
    linarith [hstrict v hv_val hv_bin]

/-! ## Section 5: Outside-In Peel, Symmetric-Initial, & First-Asymmetry Modulo `S : AddSubgroup ℝ` -/

/-- Outside-in peel & symmetric-initial + first-asymmetry equations modulo ANY `S : AddSubgroup ℝ`!
Does NOT require `0 ≤ w` — works for arbitrary `w : ℕ → ℝ` with `∀ hr, halfH w hr ∈ S`! -/
theorem half_outside_and_sym_subgrp {P : Finset ℕ} {s hs : ℤ} (S : AddSubgroup ℝ)
    {w : ℕ → ℝ} (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S) (hPne : (halfSet P).Nonempty)
    {lo hi : ℕ} (_hlo_le : lo ≤ hi)
    (hout : ∀ z : ℤ, (z < (lo : ℤ) ∨ (hi : ℤ) < z) → hwFn P s w z ∈ S) :
    let hp0 := (halfSet P).min' hPne
    let hp1 := (halfSet P).max' hPne
    let mSum : ℤ := (hp0 : ℤ) + (hp1 : ℤ) + hs
    (mSum - (lo : ℤ) > (hi : ℤ) → hwFn P s w (lo : ℤ) ∈ S) ∧
    (mSum - (hi : ℤ) < (lo : ℤ) → hwFn P s w (hi : ℤ) ∈ S) ∧
    (mSum = (lo : ℤ) + (hi : ℤ) →
      ∀ k : ℕ, k ≤ hp1 - hp0 →
        (∀ j < k, (hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P)) →
        (∀ j < k, hwFn P s w ((lo : ℤ) + (j : ℤ)) - hwFn P s w ((hi : ℤ) - (j : ℤ)) ∈ S) ∧
        (hwFn P s w ((lo : ℤ) + (k : ℤ)) - hwFn P s w ((hi : ℤ) - (k : ℤ)) +
          (if hp1 - k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) -
          (if hp0 + k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) ∈ S)) := by
  intro hp0 hp1 mSum
  have hp0_mem : hp0 ∈ halfSet P := Finset.min'_mem _ _
  have hp1_mem : hp1 ∈ halfSet P := Finset.max'_mem _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Left outside peel: `mSum - lo > hi ⇒ hwFn lo ∈ S`
    intro hgt
    have hHr := hH ((lo : ℤ) - (hp1 : ℤ))
    unfold halfH at hHr
    rw [← Finset.add_sum_erase _ _ hp1_mem] at hHr
    have hL_rest : ∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hp : ℤ) + ((lo : ℤ) - (hp1 : ℤ))) ∈ S :=
      S.sum_mem fun hp hpm => by
        have hne := (Finset.mem_erase.mp hpm).1
        have hle := Finset.le_max' _ hp (Finset.mem_erase.mp hpm).2
        exact hout _ (Or.inl (by omega))
    have hR_all : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) - (hp1 : ℤ))) ∈ S :=
      S.sum_mem fun hp hpm => by
        have hge := Finset.min'_le _ hp hpm
        exact hout _ (Or.inr (by omega))
    have hhead : (hp1 : ℤ) + ((lo : ℤ) - (hp1 : ℤ)) = (lo : ℤ) := by ring
    rw [hhead] at hHr
    have h1 := S.add_mem hHr hR_all
    rw [sub_add_cancel] at h1
    have h2 := S.sub_mem h1 hL_rest
    simpa only [add_sub_cancel_right] using h2
  · -- Right outside peel: `mSum - hi < lo ⇒ hwFn hi ∈ S`
    intro hlt
    have hHr := hH ((hp0 : ℤ) + hs - (hi : ℤ))
    unfold halfH at hHr
    have hR_split : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ))) =
        hwFn P s w ((hp0 : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ))) +
        ∑ hp ∈ (halfSet P).erase hp0, hwFn P s w ((hp : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ))) :=
      (Finset.add_sum_erase _ _ hp0_mem).symm
    rw [hR_split] at hHr
    have hL_all : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + ((hp0 : ℤ) + hs - (hi : ℤ))) ∈ S :=
      S.sum_mem fun hp hpm => by
        have hle := Finset.le_max' _ hp hpm
        exact hout _ (Or.inl (by omega))
    have hR_rest : ∑ hp ∈ (halfSet P).erase hp0, hwFn P s w ((hp : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ))) ∈ S :=
      S.sum_mem fun hp hpm => by
        have hne := (Finset.mem_erase.mp hpm).1
        have hge := Finset.min'_le _ hp (Finset.mem_erase.mp hpm).2
        exact hout _ (Or.inr (by omega))
    have hhead : (hp0 : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ)) = (hi : ℤ) := by ring
    rw [hhead] at hHr
    have h1 := S.sub_mem hL_all hHr
    have h1' : hwFn P s w (hi : ℤ) + ∑ hp ∈ (halfSet P).erase hp0,
        hwFn P s w ((hp : ℤ) + hs - ((hp0 : ℤ) + hs - (hi : ℤ))) ∈ S := by
      simpa only [sub_sub_cancel] using h1
    have h2 := S.sub_mem h1' hR_rest
    simpa only [add_sub_cancel_right] using h2
  · -- Matched endpoints `mSum = lo + hi`!
    intro hmSum
    -- First show `hwFn lo - hwFn hi ∈ S` (j = 0)
    have h0_diff : hwFn P s w (lo : ℤ) - hwFn P s w (hi : ℤ) ∈ S := by
      have hHr := hH ((lo : ℤ) - (hp1 : ℤ))
      unfold halfH at hHr
      rw [← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hp0_mem] at hHr
      have hL_rest : ∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hp : ℤ) + ((lo : ℤ) - (hp1 : ℤ))) ∈ S :=
        S.sum_mem fun hp hpm => by
          have hne := (Finset.mem_erase.mp hpm).1
          have hle := Finset.le_max' _ hp (Finset.mem_erase.mp hpm).2
          exact hout _ (Or.inl (by omega))
      have hR_rest : ∑ hp ∈ (halfSet P).erase hp0, hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) - (hp1 : ℤ))) ∈ S :=
        S.sum_mem fun hp hpm => by
          have hne := (Finset.mem_erase.mp hpm).1
          have hge := Finset.min'_le _ hp (Finset.mem_erase.mp hpm).2
          exact hout _ (Or.inr (by omega))
      have he1 : (hp1 : ℤ) + ((lo : ℤ) - (hp1 : ℤ)) = (lo : ℤ) := by omega
      have he2 : (hp0 : ℤ) + hs - ((lo : ℤ) - (hp1 : ℤ)) = (hi : ℤ) := by omega
      rw [he1, he2] at hHr
      have hcomb := S.sub_mem (S.add_mem hHr hR_rest) hL_rest
      have hsimp : (hwFn P s w (lo : ℤ) + ∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hp : ℤ) + ((lo : ℤ) - (hp1 : ℤ)))) -
          (hwFn P s w (hi : ℤ) + ∑ hp ∈ (halfSet P).erase hp0, hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) - (hp1 : ℤ)))) +
          (∑ hp ∈ (halfSet P).erase hp0, hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) - (hp1 : ℤ)))) -
          (∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hp : ℤ) + ((lo : ℤ) - (hp1 : ℤ)))) =
          hwFn P s w (lo : ℤ) - hwFn P s w (hi : ℤ) := by ring
      rwa [hsimp] at hcomb
    -- Core step lemma at `k`: given `∀ j < k, hp0+j ∈ hP ↔ hp1-j ∈ hP` and `∀ j < k, hwFn(lo+j) - hwFn(hi-j) ∈ S`
    have hstep : ∀ k : ℕ, k ≤ hp1 - hp0 →
        (∀ j < k, (hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P)) →
        (∀ j < k, hwFn P s w ((lo : ℤ) + (j : ℤ)) - hwFn P s w ((hi : ℤ) - (j : ℤ)) ∈ S) →
        hwFn P s w ((lo : ℤ) + (k : ℤ)) - hwFn P s w ((hi : ℤ) - (k : ℤ)) +
          (if hp1 - k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) -
          (if hp0 + k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) ∈ S := by
      intro k hk hsymP hsymW
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero, hp0_mem, hp1_mem, ↓reduceIte]
        simpa only [add_sub_cancel_right] using h0_diff
      · have hHr := hH ((lo : ℤ) + (k : ℤ) - (hp1 : ℤ))
        unfold halfH at hHr
        -- Split LHS into `hp1 - k ≤ hp` (indexed by `j ∈ range (k+1)`) + `< hp1 - k` (in `S`)
        have hL_out : ∑ hp ∈ (halfSet P).filter (fun hp => ¬ hp1 - k ≤ hp),
            hwFn P s w ((hp : ℤ) + ((lo : ℤ) + (k : ℤ) - (hp1 : ℤ))) ∈ S :=
          S.sum_mem fun hp hpm => hout _ (Or.inl (by have := (Finset.mem_filter.mp hpm).2; omega))
        have hR_out : ∑ hp ∈ (halfSet P).filter (fun hp => ¬ hp ≤ hp0 + k),
            hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) + (k : ℤ) - (hp1 : ℤ))) ∈ S :=
          S.sum_mem fun hp hpm => hout _ (Or.inr (by have := (Finset.mem_filter.mp hpm).2; omega))
        have hL_in : ∑ hp ∈ (halfSet P).filter (fun hp => hp1 - k ≤ hp),
            hwFn P s w ((hp : ℤ) + ((lo : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
            ∑ j ∈ Finset.range (k + 1),
              if hp1 - j ∈ halfSet P then hwFn P s w ((lo : ℤ) + ((k - j : ℕ) : ℤ)) else 0 := by
          have hinj : Set.InjOn (fun j : ℕ => hp1 - j) (Finset.range (k + 1) : Set ℕ) := fun a ha b hb hab => by
            dsimp only at hab; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          have hfilt : ((Finset.range (k + 1)).filter (fun j => hp1 - j ∈ halfSet P)).image (fun j => hp1 - j) =
              (halfSet P).filter (fun hp => hp1 - k ≤ hp) := by
            ext hp; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩; exact ⟨hmem, by omega⟩
            · rintro ⟨hmem, hge⟩
              have hle := Finset.le_max' _ hp hmem
              exact ⟨hp1 - hp, ⟨by omega, by rwa [Nat.sub_sub_self hle]⟩, Nat.sub_sub_self hle⟩
          rw [← hfilt, Finset.sum_image (hinj.mono (Finset.filter_subset _ _)), Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          split_ifs with hm
          · congr 1; omega
          · rfl
        have hR_in : ∑ hp ∈ (halfSet P).filter (fun hp => hp ≤ hp0 + k),
            hwFn P s w ((hp : ℤ) + hs - ((lo : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
            ∑ j ∈ Finset.range (k + 1),
              if hp0 + j ∈ halfSet P then hwFn P s w ((hi : ℤ) - ((k - j : ℕ) : ℤ)) else 0 := by
          have hinj : Set.InjOn (fun j : ℕ => hp0 + j) (Finset.range (k + 1) : Set ℕ) := fun a _ b _ hab => by
            dsimp only at hab; omega
          have hfilt : ((Finset.range (k + 1)).filter (fun j => hp0 + j ∈ halfSet P)).image (fun j => hp0 + j) =
              (halfSet P).filter (fun hp => hp ≤ hp0 + k) := by
            ext hp; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩; exact ⟨hmem, by omega⟩
            · rintro ⟨hmem, hle⟩
              have hge := Finset.min'_le _ hp hmem
              exact ⟨hp - hp0, ⟨by omega, by rwa [Nat.add_sub_cancel' hge]⟩, Nat.add_sub_cancel' hge⟩
          rw [← hfilt, Finset.sum_image (hinj.mono (Finset.filter_subset _ _)), Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          split_ifs with hm
          · congr 1; omega
          · rfl
        rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp => hp1 - k ≤ hp),
            ← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp => hp ≤ hp0 + k),
            hL_in, hR_in] at hHr
        have hdiff_in :
            (∑ j ∈ Finset.range (k + 1), if hp1 - j ∈ halfSet P then hwFn P s w ((lo : ℤ) + ((k - j : ℕ) : ℤ)) else 0) -
            (∑ j ∈ Finset.range (k + 1), if hp0 + j ∈ halfSet P then hwFn P s w ((hi : ℤ) - ((k - j : ℕ) : ℤ)) else 0) ∈ S := by
          have h1 := S.sub_mem (S.add_mem hHr hR_out) hL_out
          have hring : ∀ a b c d : ℝ, (a + b) - (c + d) + d - b = a - c := fun _ _ _ _ => by ring
          rwa [hring] at h1
        -- Split `range (k + 1)` into `j = 0`, `1 ≤ j ≤ k - 1`, `j = k`!
        have hrange : k = (k - 1) + 1 := by omega
        have hmid : ∑ j ∈ Finset.range (k - 1),
            ((if hp1 - (j + 1) ∈ halfSet P then hwFn P s w ((lo : ℤ) + ((k - (j + 1) : ℕ) : ℤ)) else 0) -
             (if hp0 + (j + 1) ∈ halfSet P then hwFn P s w ((hi : ℤ) - ((k - (j + 1) : ℕ) : ℤ)) else 0)) ∈ S :=
          S.sum_mem fun j hj => by
            have hj' := Finset.mem_range.mp hj
            simp only [← hsymP (j + 1) (by omega)]
            split_ifs
            · exact hsymW (k - (j + 1)) (by omega)
            · rw [sub_self]; exact S.zero_mem
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, hrange, Finset.sum_range_succ'] at hdiff_in
        have hksub : k - k = 0 := Nat.sub_self k
        simp only [Nat.sub_zero, hp1_mem, hp0_mem, ↓reduceIte, hksub,
          Nat.cast_zero, add_zero, sub_zero, ← hrange] at hdiff_in
        have hcomb := S.sub_mem hdiff_in hmid
        -- Replace `hwFn hi` by `hwFn lo` in the `if hp0 + k ∈ halfSet P` term using `h0_diff`!
        have hrepl : (if hp0 + k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) -
            (if hp0 + k ∈ halfSet P then hwFn P s w (hi : ℤ) else 0) ∈ S := by
          split_ifs
          · exact h0_diff
          · rw [sub_self]; exact S.zero_mem
        have hfinal := S.sub_mem hcomb hrepl
        have halg : ∀ a b c d e f : ℝ,
            (c + e - d) + (a - b) - c - (f - d) = a - b + e - f := fun _ _ _ _ _ _ => by ring
        have hfinal' : (hwFn P s w ((lo : ℤ) + (k : ℤ)) - hwFn P s w ((hi : ℤ) - (k : ℤ)) +
            (if hp1 - k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0) -
            (if hp0 + k ∈ halfSet P then hwFn P s w (lo : ℤ) else 0)) ∈ S := by
          convert hfinal using 1; ring
        exact hfinal'
    -- Finish by strong induction on `j < k`!
    intro k hk hsymP
    have hinit : ∀ j ≤ k, j < k → hwFn P s w ((lo : ℤ) + (j : ℤ)) - hwFn P s w ((hi : ℤ) - (j : ℤ)) ∈ S := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro _ hjlt
        have hst := hstep j (by omega) (fun i hi => hsymP i (by omega))
          (fun i hi => ih i hi (by omega) (by omega))
        simp only [← hsymP j hjlt] at hst
        simpa only [add_sub_cancel_right] using hst
    have hW : ∀ j < k, hwFn P s w ((lo : ℤ) + (j : ℤ)) - hwFn P s w ((hi : ℤ) - (j : ℤ)) ∈ S :=
      fun j hj => hinit j hj.le hj
    exact ⟨hW, hstep k hk hsymP hW⟩

end

end Gk04
