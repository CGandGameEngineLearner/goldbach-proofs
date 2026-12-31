import Mathlib
import Conjectures.TriangleLogSaving.Gk05.Checker

/-!
# Algebraic Foundation for GK05 (`N = 1024`)

Proves:
- Exact correspondence between `UGK`, `AGK`, `UGK \ AGK` and the 121-bit half-coordinate masks `maskU`, `maskA`, `maskUA` (`x = 263 + 2 * hx`, `s = 2 * hs`).
- Exact equivalence between `M w = 0` and the palindromic translation identity
  `∀ r : ℤ, ∑ p ∈ P, wE (p + r) = ∑ p ∈ P, wE (p + s - r)` via cancellation of `X ^ s_pos - X ^ s_neg ≠ 0` in `Polynomial ℝ`.
- Midpoint & boundary equality `d0 + d1 = p0 + p1 + s` and `w d0 = w d1`.
- Impossibility of symmetric `P` under minimal fractional support.
- Symmetric-initial, first-asymmetry, and row-support propagation lemmas in half-coordinates.
-/

namespace Gk05

open Classical Polynomial

noncomputable section

/-! ## Section 1: Exact Problem Definitions & Bitmask Correspondence -/

def nGK : ℕ := 1024
def IGK : Finset ℕ := Finset.Ico 256 512
def AGK : Finset ℕ := IGK.filter Nat.Prime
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

def validGK (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ EGK P s, 0 ≤ w x ∧ w x ≤ 1) ∧
  (∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * w x = 0)

def suppGK (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) : Finset ℕ :=
  (EGK P s).filter fun x => 0 < w x

def Gk05Conclusion (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) : Prop :=
  let E := EGK P s
  ∃ C ⊆ P, ∃ d : ℕ, ∃ u v : ℤ,
    (d = 0 ∧ C = P ∨ 0 < d ∧ Disjoint C (C.image (fun x => x + d)) ∧
      P = C ∪ C.image (fun x => x + d)) ∧
    u < v ∧ u + v = s + (d : ℤ) ∧
    (∀ x ∈ C, ∀ j ∈ ({u, v} : Finset ℤ), ∃ y ∈ E, (y : ℤ) = (x : ℤ) + j) ∧
    ((E.filter fun x => w x = 1).card = 1) ∧
    ∀ x ∈ E, 2 * w x =
      (if ∃ a ∈ C, (x : ℤ) = (a : ℤ) + u then (1 : ℝ) else 0) +
      (if ∃ a ∈ C, (x : ℤ) = (a : ℤ) + v then (1 : ℝ) else 0)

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
  obtain ⟨hx', hle, rfl, _⟩ := mem_UGK_iff.mp hx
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
  obtain ⟨hp', hple, rfl, _⟩ := mem_UGK_iff.mp hpU
  obtain ⟨hq', hqle, hqeq, _⟩ := mem_UGK_iff.mp hqU
  have hcast := toNat_add_s_eq hpU hsI
  rw [hqeq] at hcast
  unfold fromHalf at hcast
  refine ⟨(hq' : ℤ) - (hp' : ℤ), by omega, by omega, by omega, by omega⟩

/-! ## Section 2: Exact Equivalence Between `M w = 0` and the Palindromic Translation Equation -/

/-- Extended weight `wE` on `ℤ`: equals `w x` for `x ∈ EGK P s` and `0` otherwise. -/
def wExt (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k.toNat ∈ EGK P s then w k.toNat else 0

lemma wExt_nat (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (x : ℕ) :
    wExt P s w (x : ℤ) = if x ∈ EGK P s then w x else 0 := by
  unfold wExt; simp

lemma wExt_nonneg {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ}
    (hw : ∀ x ∈ EGK P s, 0 ≤ w x) (k : ℤ) : 0 ≤ wExt P s w k := by
  unfold wExt; split_ifs with h
  · exact hw _ h.2
  · exact le_rfl

lemma wExt_eq_zero_of_notMem {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ} {k : ℤ}
    (hk : ¬ (0 ≤ k ∧ k.toNat ∈ EGK P s)) : wExt P s w k = 0 := by
  unfold wExt; simp [hk]

/-- Helper: `∑ x ∈ E, #{p ∈ P : Nat.dist p x = d} * w x = ∑ p ∈ P, (wExt (p + d) + wExt (p - d))` for `d ≥ 1`. -/
private lemma sum_filter_dist_eq {P S : Finset ℕ} {s : ℤ} (hSU : S ⊆ UGK) (_hdisj : Disjoint S (EGK P s))
    (w : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ x ∈ EGK P s, ((S.filter fun p => Nat.dist p x = d).card : ℝ) * w x =
      ∑ p ∈ S, (wExt P s w ((p : ℤ) + (d : ℤ)) + wExt P s w ((p : ℤ) - (d : ℤ))) := by
  have h1 : ∀ x ∈ EGK P s, ((S.filter fun p => Nat.dist p x = d).card : ℝ) * w x =
      ∑ p ∈ S, if Nat.dist p x = d then w x else 0 := fun x _ => by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpB := mem_UGK_bounds (hSU hp)
  have hadd_sum : ∑ x ∈ EGK P s, (if Nat.dist p x = d then w x else 0) =
      (∑ x ∈ EGK P s, if (x : ℤ) = (p : ℤ) + (d : ℤ) then w x else 0) +
      (∑ x ∈ EGK P s, if (x : ℤ) = (p : ℤ) - (d : ℤ) then w x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : Nat.dist p x = d ↔ (x : ℤ) = (p : ℤ) + (d : ℤ) ∨ (x : ℤ) = (p : ℤ) - (d : ℤ) := by
      unfold Nat.dist; omega
    have hne : ¬ ((x : ℤ) = (p : ℤ) + (d : ℤ) ∧ (x : ℤ) = (p : ℤ) - (d : ℤ)) := by omega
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

/-- Converse: the palindromic translation equation implies `validGK P s w`. -/
theorem valid_of_poly_eq {P : Finset ℕ} {s : ℤ} (ht : (P, s) ∈ TGK) {w : ℕ → ℝ}
    (hbounds : ∀ x ∈ EGK P s, 0 ≤ w x ∧ w x ≤ 1)
    (hpoly : ∀ r : ℤ, ∑ p ∈ P, wExt P s w ((p : ℤ) + r) = ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r)) :
    validGK P s w := by
  obtain ⟨hmem, _, _, hQU, _, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have hdisjP : Disjoint P (EGK P s) := Finset.disjoint_left.mpr fun x hxP hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
  have hdisjQ : Disjoint (QGK P s) (EGK P s) := Finset.disjoint_left.mpr fun x hxQ hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_right _ hxQ)
  refine ⟨hbounds, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hsub : ∑ x ∈ EGK P s, MGK P s d x * w x =
      (∑ x ∈ EGK P s, ((P.filter fun p => Nat.dist p x = d).card : ℝ) * w x) -
      (∑ x ∈ EGK P s, ((QGK P s |>.filter fun q => Nat.dist q x = d).card : ℝ) * w x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold MGK; ring
  rw [hsub, sum_filter_dist_eq hPU' hdisjP w hd1, sum_filter_dist_eq hQU hdisjQ w hd1]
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
  have h1 := hpoly (d : ℤ)
  have h2 := hpoly (-(d : ℤ))
  have h2' : ∑ p ∈ P, wExt P s w ((p : ℤ) - (d : ℤ)) = ∑ p ∈ P, wExt P s w ((p : ℤ) + s + (d : ℤ)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using h2
  linarith

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ _ => simp

private lemma exists_poly_coeff (a : ℤ → ℝ) :
    ∃ F : Polynomial ℝ, ∀ i : ℕ, F.coeff i = if i < 1025 then a ((i : ℤ) - 512) else 0 := by
  refine ⟨∑ i ∈ Finset.range 1025, C (a ((i : ℤ) - 512)) * X ^ i, fun i => ?_⟩
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hi : i < 1025
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj; have hlt := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [hne]

private lemma poly_cancel_shift (aF aG : ℤ → ℝ) (s : ℤ) (hs_ne : s ≠ 0) (hs_bd : -255 ≤ s ∧ s ≤ 255)
    (haF_zero : ∀ r : ℤ, (r < -250 ∨ 250 < r) → aF r = 0)
    (haG_zero : ∀ r : ℤ, (r < -250 ∨ 250 < r) → aG r = 0)
    (hcomb : ∀ k : ℤ, aF k + aG k = aF (k + s) + aG (k - s)) :
    ∀ r : ℤ, -250 ≤ r → r ≤ 250 → aF r = aG (r - s) := by
  obtain ⟨F, hcoeffF⟩ := exists_poly_coeff aF
  obtain ⟨G, hcoeffG⟩ := exists_poly_coeff aG
  obtain ⟨sPos, sNeg, hs_eq, hsPos_le, hsNeg_le, hs_ne_nat⟩ :
      ∃ sPos sNeg : ℕ, s = (sPos : ℤ) - (sNeg : ℤ) ∧ sPos ≤ 255 ∧ sNeg ≤ 255 ∧ sPos ≠ sNeg :=
    ⟨(max s 0).toNat, (max (-s) 0).toNat, by omega, by omega, by omega, by omega⟩
  have hpoly_eq : (F + G) * X ^ (sPos + sNeg) = F * X ^ (2 * sNeg) + G * X ^ (2 * sPos) := by
    ext m
    rw [add_mul, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_X_pow']
    have hF_shift : ∀ sh : ℕ, sh ≤ 510 →
        (if sh ≤ m then F.coeff (m - sh) else 0) = aF ((m : ℤ) - (sh : ℤ) - 512) := fun sh hsh => by
      by_cases h1 : sh ≤ m
      · simp only [h1, ↓reduceIte, hcoeffF]
        by_cases h2 : m - sh < 1025
        · simp only [h2, ↓reduceIte]; congr 1; omega
        · simp only [h2, ↓reduceIte]; exact (haF_zero _ (Or.inr (by omega))).symm
      · simp only [h1, ↓reduceIte]; exact (haF_zero _ (Or.inl (by omega))).symm
    have hG_shift : ∀ sh : ℕ, sh ≤ 510 →
        (if sh ≤ m then G.coeff (m - sh) else 0) = aG ((m : ℤ) - (sh : ℤ) - 512) := fun sh hsh => by
      by_cases h1 : sh ≤ m
      · simp only [h1, ↓reduceIte, hcoeffG]
        by_cases h2 : m - sh < 1025
        · simp only [h2, ↓reduceIte]; congr 1; omega
        · simp only [h2, ↓reduceIte]; exact (haG_zero _ (Or.inr (by omega))).symm
      · simp only [h1, ↓reduceIte]; exact (haG_zero _ (Or.inl (by omega))).symm
    rw [hF_shift (sPos + sNeg) (by omega), hG_shift (sPos + sNeg) (by omega),
        hF_shift (2 * sNeg) (by omega), hG_shift (2 * sPos) (by omega)]
    have hk1 : (m : ℤ) - ((2 * sNeg : ℕ) : ℤ) - 512 = ((m : ℤ) - ((sPos + sNeg : ℕ) : ℤ) - 512) + s := by omega
    have hk2 : (m : ℤ) - ((2 * sPos : ℕ) : ℤ) - 512 = ((m : ℤ) - ((sPos + sNeg : ℕ) : ℤ) - 512) - s := by omega
    rw [hk1, hk2]
    exact hcomb _
  have hfac : (F * X ^ sNeg - G * X ^ sPos) * (X ^ sPos - X ^ sNeg) = 0 := by
    have h1 : (F * X ^ sNeg - G * X ^ sPos) * (X ^ sPos - X ^ sNeg) =
        ((F + G) * X ^ (sPos + sNeg) - (F * X ^ (2 * sNeg) + G * X ^ (2 * sPos))) := by
      have hp1 : X ^ (sPos + sNeg) = (X : Polynomial ℝ) ^ sPos * X ^ sNeg := pow_add X sPos sNeg
      have hp2 : X ^ (2 * sNeg) = (X : Polynomial ℝ) ^ sNeg * X ^ sNeg := by rw [two_mul, pow_add]
      have hp3 : X ^ (2 * sPos) = (X : Polynomial ℝ) ^ sPos * X ^ sPos := by rw [two_mul, pow_add]
      rw [hp1, hp2, hp3]; ring
    rw [h1, hpoly_eq, sub_self]
  have hXne : (X : Polynomial ℝ) ^ sPos - X ^ sNeg ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff sPos) h0
    simp only [coeff_sub, coeff_X_pow, ↓reduceIte, coeff_zero, hs_ne_nat] at hc
    norm_num at hc
  have hFG : F * X ^ sNeg = G * X ^ sPos := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hXne)
  intro r hr1 hr2
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, (m : ℤ) = r + (sNeg : ℤ) + 512 :=
    ⟨(r + (sNeg : ℤ) + 512).toNat, by omega⟩
  have hle1 : sNeg ≤ m := by omega
  have hlt1 : m - sNeg < 1025 := by omega
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff m) hFG
  rw [coeff_mul_X_pow', coeff_mul_X_pow'] at hc
  have hF_m : (if sNeg ≤ m then F.coeff (m - sNeg) else 0) = aF r := by
    simp only [hle1, ↓reduceIte, hcoeffF, hlt1]; congr 1; omega
  have hG_m : (if sPos ≤ m then G.coeff (m - sPos) else 0) = aG (r - s) := by
    by_cases h1 : sPos ≤ m
    · simp only [h1, ↓reduceIte, hcoeffG]
      by_cases h2 : m - sPos < 1025
      · simp only [h2, ↓reduceIte]; congr 1; omega
      · simp only [h2, ↓reduceIte]; exact (haG_zero _ (Or.inr (by omega))).symm
    · simp only [h1, ↓reduceIte]; exact (haG_zero _ (Or.inl (by omega))).symm
  rw [hF_m, hG_m] at hc
  exact hc

/-- Forward: `validGK P s w` implies the palindromic translation equation `∀ r : ℤ, ∑ p ∈ P, wExt (p + r) = ∑ p ∈ P, wExt (p + s - r)`. -/
theorem poly_eq_of_valid {P : Finset ℕ} {s : ℤ} (ht : (P, s) ∈ TGK) {w : ℕ → ℝ}
    (hval : validGK P s w) :
    ∀ r : ℤ, ∑ p ∈ P, wExt P s w ((p : ℤ) + r) = ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) := by
  obtain ⟨hmem, hs_ne, _, hQU, _, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have hdisjP : Disjoint P (EGK P s) := Finset.disjoint_left.mpr fun x hxP hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
  have hdisjQ : Disjoint (QGK P s) (EGK P s) := Finset.disjoint_left.mpr fun x hxQ hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_right _ hxQ)
  have hinjQ : Set.InjOn (fun x : ℕ => ((x : ℤ) + s).toNat) (P : Set ℕ) := fun x hx y hy hxy => by
    dsimp only at hxy
    have hx' := toNat_add_s_eq (hPU' hx) hsI
    have hy' := toNat_add_s_eq (hPU' hy) hsI
    omega
  -- First derive: for ALL d : ℕ, ∑ p ∈ P, (wExt (p + d) + wExt (p - d)) = ∑ p ∈ P, (wExt (p + s + d) + wExt (p + s - d))
  have hsym_d : ∀ d : ℕ,
      ∑ p ∈ P, (wExt P s w ((p : ℤ) + (d : ℤ)) + wExt P s w ((p : ℤ) - (d : ℤ))) =
      ∑ p ∈ P, (wExt P s w ((p : ℤ) + s + (d : ℤ)) + wExt P s w ((p : ℤ) + s - (d : ℤ))) := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hL : ∑ p ∈ P, (wExt P s w (p : ℤ) + wExt P s w (p : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnot : p ∉ EGK P s := Finset.disjoint_left.mp hdisjP hp
        simp [wExt_nat, hnot]
      have hR : ∑ p ∈ P, (wExt P s w ((p : ℤ) + s) + wExt P s w ((p : ℤ) + s)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hq : ((p : ℤ) + s).toNat ∈ QGK P s := by rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp
        have hnot : ((p : ℤ) + s).toNat ∉ EGK P s := Finset.disjoint_left.mp hdisjQ hq
        have heq := toNat_add_s_eq (hPU' hp) hsI
        have h0 : wExt P s w ((p : ℤ) + s) = 0 := by
          rw [← heq, wExt_nat]; simp only [hnot, ↓reduceIte]
        rw [h0, add_zero]
      simpa using hL.trans hR.symm
    · by_cases hd1024 : d ≤ 1024
      · have hM := hval.2 d (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hd1024⟩)
        have hsub : ∑ x ∈ EGK P s, MGK P s d x * w x =
            (∑ x ∈ EGK P s, ((P.filter fun p => Nat.dist p x = d).card : ℝ) * w x) -
            (∑ x ∈ EGK P s, ((QGK P s |>.filter fun q => Nat.dist q x = d).card : ℝ) * w x) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by unfold MGK; ring
        rw [hsub, sum_filter_dist_eq hPU' hdisjP w (Nat.pos_of_ne_zero hd0),
            sum_filter_dist_eq hQU hdisjQ w (Nat.pos_of_ne_zero hd0)] at hM
        have hsumQ : ∑ q ∈ QGK P s, (wExt P s w ((q : ℤ) + (d : ℤ)) + wExt P s w ((q : ℤ) - (d : ℤ))) =
            ∑ p ∈ P, (wExt P s w ((p : ℤ) + s + (d : ℤ)) + wExt P s w ((p : ℤ) + s - (d : ℤ))) := by
          rw [QGK_eq_image, Finset.sum_image hinjQ]
          exact Finset.sum_congr rfl fun p hp => by rw [toNat_add_s_eq (hPU' hp) hsI]
        rw [hsumQ] at hM; linarith
      · -- For d > 1024, both sides are 0 because all elements of UGK are in [263, 503]
        have hz : ∀ k : ℤ, (k < 263 ∨ 503 < k) → wExt P s w k = 0 := fun k hk => by
          apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
          have hb := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1; omega
        have hL : ∑ p ∈ P, (wExt P s w ((p : ℤ) + (d : ℤ)) + wExt P s w ((p : ℤ) - (d : ℤ))) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hb := mem_UGK_bounds (hPU' hp)
            rw [hz _ (Or.inr (by omega)), hz _ (Or.inl (by omega)), add_zero]
        have hR : ∑ p ∈ P, (wExt P s w ((p : ℤ) + s + (d : ℤ)) + wExt P s w ((p : ℤ) + s - (d : ℤ))) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hq := hQU (by rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp)
            have hb := mem_UGK_bounds hq
            have hcast := toNat_add_s_eq (hPU' hp) hsI
            rw [hz _ (Or.inr (by omega)), hz _ (Or.inl (by omega)), add_zero]
        exact hL.trans hR.symm
  -- Build shifted polynomials F, G ∈ Polynomial ℝ:
  -- F = ∑ r ∈ Icc (-512) 512, C (∑ p ∈ P, wExt (p + r)) * X ^ (512 + r).toNat
  -- G = ∑ r ∈ Icc (-512) 512, C (∑ p ∈ P, wExt (p - r)) * X ^ (512 + r).toNat
  let aF : ℤ → ℝ := fun r => ∑ p ∈ P, wExt P s w ((p : ℤ) + r)
  let aG : ℤ → ℝ := fun r => ∑ p ∈ P, wExt P s w ((p : ℤ) - r)
  have haF_zero : ∀ r : ℤ, (r < -250 ∨ 250 < r) → aF r = 0 := fun r hr =>
    Finset.sum_eq_zero fun p hp => by
      apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
      have hb1 := mem_UGK_bounds (hPU' hp)
      have hb2 := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1; omega
  have haG_zero : ∀ r : ℤ, (r < -250 ∨ 250 < r) → aG r = 0 := fun r hr =>
    Finset.sum_eq_zero fun p hp => by
      apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
      have hb1 := mem_UGK_bounds (hPU' hp)
      have hb2 := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1; omega
  have haG_eq : ∀ r : ℤ, aG r = aF (-r) := fun r =>
    Finset.sum_congr rfl fun p _ => congrArg (wExt P s w) (sub_eq_add_neg (p : ℤ) r)
  -- Key identity on coefficients: for ALL k : ℤ, aF k + aG k = aF (k + s) + aG (k - s)
  have hcomb : ∀ k : ℤ, aF k + aG k = aF (k + s) + aG (k - s) := fun k => by
    have h1 := hsym_d k.natAbs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    by_cases hk : 0 ≤ k
    · have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      rw [hkn] at h1
      have hL : aF k + aG k = (∑ p ∈ P, wExt P s w ((p : ℤ) + k)) + ∑ p ∈ P, wExt P s w ((p : ℤ) - k) := rfl
      have hR : aF (k + s) + aG (k - s) =
          (∑ p ∈ P, wExt P s w ((p : ℤ) + s + k)) + ∑ p ∈ P, wExt P s w ((p : ℤ) + s - k) := by
        dsimp only [aF, aG]
        congr 1 <;> exact Finset.sum_congr rfl fun p _ => by congr 1; ring
      rw [hL, hR]; exact h1
    · have hkn : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      rw [hkn] at h1
      have hL : aF k + aG k = (∑ p ∈ P, wExt P s w ((p : ℤ) + -k)) + ∑ p ∈ P, wExt P s w ((p : ℤ) - -k) := by
        dsimp only [aF, aG]; rw [add_comm]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun p _ => congrArg (wExt P s w) (by ring))
          (Finset.sum_congr rfl fun p _ => congrArg (wExt P s w) (by ring))
      have hR : aF (k + s) + aG (k - s) =
          (∑ p ∈ P, wExt P s w ((p : ℤ) + s + -k)) + ∑ p ∈ P, wExt P s w ((p : ℤ) + s - -k) := by
        dsimp only [aF, aG]; rw [add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun p _ => by congr 1; ring
      rw [hL, hR]; exact h1
  have hcancel := poly_cancel_shift aF aG s hs_ne (Finset.mem_Icc.mp hsI) haF_zero haG_zero hcomb
  intro r
  by_cases hr : -250 ≤ r ∧ r ≤ 250
  · have hc := hcancel r hr.1 hr.2
    rw [haG_eq] at hc
    have hneg : -(r - s) = s - r := by ring
    rw [hneg] at hc
    have hR : aF (s - r) = ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) :=
      Finset.sum_congr rfl fun p _ => by congr 1; ring
    exact hc.trans hR
  · have hL : aF r = 0 := haF_zero r (by omega)
    have hR : ∑ p ∈ P, wExt P s w ((p : ℤ) + s - r) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
      have hq := hQU (by rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp)
      have hb1 := mem_UGK_bounds hq
      have hcast := toNat_add_s_eq (hPU' hp) hsI
      have hb2 := mem_UGK_bounds (Finset.mem_sdiff.mp hE).1
      omega
    exact hL.trans hR.symm

/-! ## Section 3: Half-Coordinate Structural Corollaries -/

/-- Half-coordinate weight `hw hx = w (263 + 2 * hx)` if `fromHalf hx ∈ E`, else `0`. -/
def hwFn (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (hx : ℤ) : ℝ :=
  wExt P s w (263 + 2 * hx)

lemma hwFn_eq_wExt {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ} (hx : ℕ) :
    hwFn P s w (hx : ℤ) = if fromHalf hx ∈ EGK P s then w (fromHalf hx) else 0 := by
  unfold hwFn fromHalf
  have : (263 : ℤ) + 2 * (hx : ℤ) = ((263 + 2 * hx : ℕ) : ℤ) := by push_cast; ring
  rw [this, wExt_nat]

lemma hwFn_nonneg {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ}
    (hw : ∀ x ∈ EGK P s, 0 ≤ w x) (hx : ℤ) : 0 ≤ hwFn P s w hx :=
  wExt_nonneg hw _

/-- Half-coordinate image of `P ⊆ UGK` inside `Finset ℕ` (elements in `0..120`). -/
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

lemma halfSet_nonempty {S : Finset ℕ} (hS : S.Nonempty) : (halfSet S).Nonempty :=
  hS.image _

lemma half_poly_eq {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w) :
    ∀ hr : ℤ, ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hr) =
              ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr) := by
  intro hr
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hinj : Set.InjOn (fun x : ℕ => (x - 263) / 2) (P : Set ℕ) := fun x hx y hy hxy => by
    dsimp only at hxy
    obtain ⟨x', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hx)
    obtain ⟨y', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hy)
    unfold fromHalf at hxy ⊢; omega
  unfold halfSet
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  have hbase := poly_eq_of_valid ht hval (2 * hr)
  have hL : ∑ p ∈ P, hwFn P s w ((((p - 263) / 2 : ℕ) : ℤ) + hr) =
      ∑ p ∈ P, wExt P s w ((p : ℤ) + 2 * hr) :=
    Finset.sum_congr rfl fun p hp => by
      obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
      unfold hwFn fromHalf; congr 1; omega
  have hR : ∑ p ∈ P, hwFn P s w ((((p - 263) / 2 : ℕ) : ℤ) + hs - hr) =
      ∑ p ∈ P, wExt P s w ((p : ℤ) + s - 2 * hr) :=
    Finset.sum_congr rfl fun p hp => by
      obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
      unfold hwFn fromHalf; congr 1; omega
  rw [hL, hR]; exact hbase

/-- Half-coordinate converse: if `v` obeys the half-coordinate palindromic equation, `validGK P s v`. -/
lemma valid_of_half_poly_eq {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {v : ℕ → ℝ} (hbounds : ∀ x ∈ EGK P s, 0 ≤ v x ∧ v x ≤ 1)
    (hpoly : ∀ hr : ℤ, ∑ hp ∈ halfSet P, hwFn P s v ((hp : ℤ) + hr) =
                       ∑ hp ∈ halfSet P, hwFn P s v ((hp : ℤ) + hs - hr)) :
    validGK P s v := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hinj : Set.InjOn (fun x : ℕ => (x - 263) / 2) (P : Set ℕ) := fun x hx y hy hxy => by
    dsimp only at hxy
    obtain ⟨x', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hx)
    obtain ⟨y', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hy)
    unfold fromHalf at hxy ⊢; omega
  refine valid_of_poly_eq ht hbounds fun r => ?_
  by_cases heven : r % 2 = 0
  · let hr : ℤ := r / 2
    have hr_eq : r = 2 * hr := by omega
    have hbase := hpoly hr
    unfold halfSet at hbase
    rw [Finset.sum_image hinj, Finset.sum_image hinj] at hbase
    have hL : ∑ p ∈ P, wExt P s v ((p : ℤ) + r) =
        ∑ p ∈ P, hwFn P s v ((((p - 263) / 2 : ℕ) : ℤ) + hr) :=
      Finset.sum_congr rfl fun p hp => by
        obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
        unfold hwFn fromHalf; congr 1; omega
    have hR : ∑ p ∈ P, wExt P s v ((p : ℤ) + s - r) =
        ∑ p ∈ P, hwFn P s v ((((p - 263) / 2 : ℕ) : ℤ) + hs - hr) :=
      Finset.sum_congr rfl fun p hp => by
        obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
        unfold hwFn fromHalf; congr 1; omega
    rw [hL, hR]; exact hbase
  · -- Odd `r`: every `p + r` and `p + s - r` is EVEN, hence NOT in `EGK ⊆ UGK`, so both sums are 0!
    have hodd_zero : ∀ k : ℤ, k % 2 = 0 → wExt P s v k = 0 := fun k hk => by
      apply wExt_eq_zero_of_notMem; rintro ⟨h0, hE⟩
      obtain ⟨x', _, hx', _⟩ := mem_UGK_iff.mp (Finset.mem_sdiff.mp hE).1
      unfold fromHalf at hx'; omega
    have hL : ∑ p ∈ P, wExt P s v ((p : ℤ) + r) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
        apply hodd_zero; unfold fromHalf; omega
    have hR : ∑ p ∈ P, wExt P s v ((p : ℤ) + s - r) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        obtain ⟨p', _, rfl, _⟩ := mem_UGK_iff.mp (hPU hp)
        apply hodd_zero; unfold fromHalf; omega
    exact hL.trans hR.symm

/-- Midpoint and endpoint equality in half-coordinates:
`hd0 + hd1 = hp0 + hp1 + hs` and `hwFn hd0 = hwFn hd1 > 0`. -/
theorem half_min_max_eq {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    let hp0 := (halfSet P).min' hPne
    let hp1 := (halfSet P).max' hPne
    let hd0 := (halfSet (suppGK P s w)).min' hEne
    let hd1 := (halfSet (suppGK P s w)).max' hEne
    (hd0 : ℤ) + (hd1 : ℤ) = (hp0 : ℤ) + (hp1 : ℤ) + hs ∧
    hwFn P s w (hd0 : ℤ) = hwFn P s w (hd1 : ℤ) ∧
    0 < hwFn P s w (hd0 : ℤ) := by
  intro hp0 hp1 hd0 hd1
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hEU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hw_pos : ∀ hx ∈ halfSet (suppGK P s w), 0 < hwFn P s w (hx : ℤ) := fun hx hmem => by
    have h1 := (mem_halfSet_iff hEU).mp hmem
    have h2 := Finset.mem_filter.mp h1
    rw [hwFn_eq_wExt]; simp only [h2.1, ↓reduceIte]; exact h2.2
  have hw_zero_out : ∀ k : ℤ, (k < (hd0 : ℤ) ∨ (hd1 : ℤ) < k) → hwFn P s w k = 0 := fun k hk => by
    unfold hwFn wExt
    split_ifs with h
    · by_contra hne
      have hpos : 0 < w (263 + 2 * k).toNat :=
        lt_of_le_of_ne (hval.1 _ h.2).1 (Ne.symm hne)
      have hS : (263 + 2 * k).toNat ∈ suppGK P s w := Finset.mem_filter.mpr ⟨h.2, hpos⟩
      obtain ⟨hx', _, hx_eq, _⟩ := mem_UGK_iff.mp (hEU hS)
      have hk_eq : k = (hx' : ℤ) := by unfold fromHalf at hx_eq; omega
      have hx_mem : hx' ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hEU).mpr (hx_eq ▸ hS)
      have hle1 : hd0 ≤ hx' := Finset.min'_le _ _ hx_mem
      have hle2 : hx' ≤ hd1 := Finset.le_max' _ _ hx_mem
      omega
    · rfl
  have hd0_pos : 0 < hwFn P s w (hd0 : ℤ) := hw_pos hd0 (Finset.min'_mem _ _)
  have hd1_pos : 0 < hwFn P s w (hd1 : ℤ) := hw_pos hd1 (Finset.max'_mem _ _)
  -- Step 1: Plug `hr = hd0 - hp1` into `half_poly_eq`: LHS = hwFn hd0 > 0, so RHS > 0 => hp0 + hp1 + hs <= hd0 + hd1
  have h1 := half_poly_eq ht hs_eq hval ((hd0 : ℤ) - (hp1 : ℤ))
  have h1L : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) - (hp1 : ℤ))) = hwFn P s w (hd0 : ℤ) := by
    rw [Finset.sum_eq_single hp1]
    · congr 1; omega
    · intro hp hpm hne
      have hle := Finset.le_max' _ hp hpm
      exact hw_zero_out _ (Or.inl (by omega))
    · intro hnot; exact absurd (Finset.max'_mem _ _) hnot
  rw [h1L] at h1
  have hsum_ge : (hp0 : ℤ) + (hp1 : ℤ) + hs ≤ (hd0 : ℤ) + (hd1 : ℤ) := by
    by_contra hlt; push Not at hlt
    have hR0 : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) - (hp1 : ℤ))) = 0 :=
      Finset.sum_eq_zero fun hp hpm => by
        have hge := Finset.min'_le _ hp hpm
        exact hw_zero_out _ (Or.inr (by omega))
    linarith
  -- Step 2: Plug `hr = hp0 + hs - hd1` into `half_poly_eq`: RHS = hwFn hd1 > 0, so LHS > 0 => hd0 + hd1 <= hp0 + hp1 + hs
  have h2 := half_poly_eq ht hs_eq hval ((hp0 : ℤ) + hs - (hd1 : ℤ))
  have h2R : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hp0 : ℤ) + hs - (hd1 : ℤ))) = hwFn P s w (hd1 : ℤ) := by
    rw [Finset.sum_eq_single hp0]
    · congr 1; omega
    · intro hp hpm hne
      have hge := Finset.min'_le _ hp hpm
      exact hw_zero_out _ (Or.inr (by omega))
    · intro hnot; exact absurd (Finset.min'_mem _ _) hnot
  rw [h2R] at h2
  have hsum_le : (hd0 : ℤ) + (hd1 : ℤ) ≤ (hp0 : ℤ) + (hp1 : ℤ) + hs := by
    by_contra hlt; push Not at hlt
    have hL0 : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + ((hp0 : ℤ) + hs - (hd1 : ℤ))) = 0 :=
      Finset.sum_eq_zero fun hp hpm => by
        have hle := Finset.le_max' _ hp hpm
        exact hw_zero_out _ (Or.inl (by omega))
    linarith
  have hsum_eq : (hd0 : ℤ) + (hd1 : ℤ) = (hp0 : ℤ) + (hp1 : ℤ) + hs := le_antisymm hsum_le hsum_ge
  -- Now `h1` has `RHS = hwFn hd1` as well!
  have h1R : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) - (hp1 : ℤ))) = hwFn P s w (hd1 : ℤ) := by
    rw [Finset.sum_eq_single hp0]
    · congr 1; omega
    · intro hp hpm hne
      have hge := Finset.min'_le _ hp hpm
      exact hw_zero_out _ (Or.inr (by omega))
    · intro hnot; exact absurd (Finset.min'_mem _ _) hnot
  rw [h1R] at h1
  exact ⟨hsum_eq, h1, hd0_pos⟩

/-- Symmetric-initial and first-asymmetry identity in half-coordinates!
If `∀ j < k, (hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P)`, then:
1. `∀ j < k, hwFn (hd0 + j) = hwFn (hd1 - j)`, AND
2. `hwFn (hd0 + k) + (if hp1 - k ∈ halfSet P then hwFn hd0 else 0) =
    hwFn (hd1 - k) + (if hp0 + k ∈ halfSet P then hwFn hd1 else 0)` (for `k ≤ hp1 - hp0`). -/
theorem half_sym_prefix_and_step {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    let hp0 := (halfSet P).min' hPne
    let hp1 := (halfSet P).max' hPne
    let hd0 := (halfSet (suppGK P s w)).min' hEne
    let hd1 := (halfSet (suppGK P s w)).max' hEne
    ∀ k : ℕ, k ≤ hp1 - hp0 →
      (∀ j < k, (hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P)) →
      (∀ j < k, hwFn P s w ((hd0 : ℤ) + (j : ℤ)) = hwFn P s w ((hd1 : ℤ) - (j : ℤ))) ∧
      (hwFn P s w ((hd0 : ℤ) + (k : ℤ)) + (if hp1 - k ∈ halfSet P then hwFn P s w (hd0 : ℤ) else 0) =
       hwFn P s w ((hd1 : ℤ) - (k : ℤ)) + (if hp0 + k ∈ halfSet P then hwFn P s w (hd1 : ℤ) else 0)) := by
  intro hp0 hp1 hd0 hd1
  obtain ⟨hsum_eq, hd_eq0, _⟩ := half_min_max_eq ht hs_eq hval hPne hEne
  have hd_eq : hwFn P s w (hd0 : ℤ) = hwFn P s w (hd1 : ℤ) := hd_eq0
  have hEU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hw_zero_out : ∀ k : ℤ, (k < (hd0 : ℤ) ∨ (hd1 : ℤ) < k) → hwFn P s w k = 0 := fun k hk => by
    unfold hwFn wExt
    split_ifs with h
    · by_contra hne
      have hpos : 0 < w (263 + 2 * k).toNat :=
        lt_of_le_of_ne (hval.1 _ h.2).1 (Ne.symm hne)
      have hS : (263 + 2 * k).toNat ∈ suppGK P s w := Finset.mem_filter.mpr ⟨h.2, hpos⟩
      obtain ⟨hx', _, hx_eq, _⟩ := mem_UGK_iff.mp (hEU hS)
      have hk_eq : k = (hx' : ℤ) := by unfold fromHalf at hx_eq; omega
      have hx_mem : hx' ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hEU).mpr (hx_eq ▸ hS)
      have hle1 : hd0 ≤ hx' := Finset.min'_le _ _ hx_mem
      have hle2 : hx' ≤ hd1 := Finset.le_max' _ _ hx_mem
      omega
    · rfl
  -- Core step lemma: given `∀ j < k, hwFn (hd0 + j) = hwFn (hd1 - j)` and `∀ j < k, hp0 + j ∈ hP ↔ hp1 - j ∈ hP`,
  -- prove the step identity at `k`!
  have hstep : ∀ k : ℕ, k ≤ hp1 - hp0 →
      (∀ j < k, (hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P)) →
      (∀ j < k, hwFn P s w ((hd0 : ℤ) + (j : ℤ)) = hwFn P s w ((hd1 : ℤ) - (j : ℤ))) →
      hwFn P s w ((hd0 : ℤ) + (k : ℤ)) + (if hp1 - k ∈ halfSet P then hwFn P s w (hd0 : ℤ) else 0) =
      hwFn P s w ((hd1 : ℤ) - (k : ℤ)) + (if hp0 + k ∈ halfSet P then hwFn P s w (hd1 : ℤ) else 0) := by
    intro k hk hsymP hsymW
    have heq := half_poly_eq ht hs_eq hval ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))
    -- Rewrite LHS sum as sum over `j ∈ Finset.range (k + 1)` via `hp = hp1 - j`!
    have hL : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
        ∑ j ∈ Finset.range (k + 1), if hp1 - j ∈ halfSet P then hwFn P s w ((hd0 : ℤ) + ((k - j : ℕ) : ℤ)) else 0 := by
      have hinj : Set.InjOn (fun j : ℕ => hp1 - j) (Finset.range (k + 1) : Set ℕ) := fun a ha b hb hab => by
        dsimp only at hab
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
      have hfilt : ((Finset.range (k + 1)).filter (fun j => hp1 - j ∈ halfSet P)).image (fun j => hp1 - j) =
          (halfSet P).filter (fun hp => hp1 - k ≤ hp) := by
        ext hp; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩; exact ⟨hmem, by omega⟩
        · rintro ⟨hmem, hge⟩
          have hle := Finset.le_max' _ hp hmem
          exact ⟨hp1 - hp, ⟨by omega, by rwa [Nat.sub_sub_self hle]⟩, Nat.sub_sub_self hle⟩
      have hsum1 : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
          ∑ hp ∈ (halfSet P).filter (fun hp => hp1 - k ≤ hp), hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp => hp1 - k ≤ hp)]
        have hz : ∑ hp ∈ (halfSet P).filter (fun hp => ¬ hp1 - k ≤ hp),
            hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) = 0 :=
          Finset.sum_eq_zero fun hp hpm => by
            have hlt := (Finset.mem_filter.mp hpm).2; exact hw_zero_out _ (Or.inl (by omega))
        rw [hz, add_zero]
      rw [hsum1, ← hfilt, Finset.sum_image (hinj.mono (Finset.filter_subset _ _)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split_ifs with hm
      · congr 1; omega
      · rfl
    -- Rewrite RHS sum as sum over `j ∈ Finset.range (k + 1)` via `hp = hp0 + j`!
    have hR : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
        ∑ j ∈ Finset.range (k + 1), if hp0 + j ∈ halfSet P then hwFn P s w ((hd1 : ℤ) - ((k - j : ℕ) : ℤ)) else 0 := by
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
      have hsum1 : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
          ∑ hp ∈ (halfSet P).filter (fun hp => hp ≤ hp0 + k), hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp => hp ≤ hp0 + k)]
        have hz : ∑ hp ∈ (halfSet P).filter (fun hp => ¬ hp ≤ hp0 + k),
            hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) = 0 :=
          Finset.sum_eq_zero fun hp hpm => by
            have hgt := (Finset.mem_filter.mp hpm).2; exact hw_zero_out _ (Or.inr (by omega))
        rw [hz, add_zero]
      rw [hsum1, ← hfilt, Finset.sum_image (hinj.mono (Finset.filter_subset _ _)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split_ifs with hm
      · congr 1; omega
      · rfl
    rw [hL, hR] at heq
    by_cases hk0 : k = 0
    · subst hk0
      have hm0 : hp0 ∈ halfSet P := Finset.min'_mem _ _
      have hm1 : hp1 ∈ halfSet P := Finset.max'_mem _ _
      simp only [Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero, hm0, hm1, ↓reduceIte]
      rw [hd_eq]
    · -- Split off `j = 0` and `j = k`, middle terms `1 ≤ j < k` cancel identically by `hsymP` and `hsymW`!
      have hmid :
          ∑ j ∈ Finset.range (k - 1),
            (if hp1 - (j + 1) ∈ halfSet P then hwFn P s w ((hd0 : ℤ) + ((k - (j + 1) : ℕ) : ℤ)) else 0) =
          ∑ j ∈ Finset.range (k - 1),
            (if hp0 + (j + 1) ∈ halfSet P then hwFn P s w ((hd1 : ℤ) - ((k - (j + 1) : ℕ) : ℤ)) else 0) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := Finset.mem_range.mp hj
          have h1 : j + 1 < k := by omega
          have h2 : k - (j + 1) < k := by omega
          simp only [← hsymP (j + 1) h1, hsymW (k - (j + 1)) h2]
      have hrange : k = (k - 1) + 1 := by omega
      -- Re-split cleanly using `hrange`
      have hsplitL : ∑ j ∈ Finset.range (k + 1),
            (if hp1 - j ∈ halfSet P then hwFn P s w ((hd0 : ℤ) + ((k - j : ℕ) : ℤ)) else 0) =
          (if hp1 - k ∈ halfSet P then hwFn P s w (hd0 : ℤ) else 0) +
          (∑ j ∈ Finset.range (k - 1),
            if hp1 - (j + 1) ∈ halfSet P then hwFn P s w ((hd0 : ℤ) + ((k - (j + 1) : ℕ) : ℤ)) else 0) +
          hwFn P s w ((hd0 : ℤ) + (k : ℤ)) := by
        rw [Finset.sum_range_succ, hrange, Finset.sum_range_succ']
        have hmem1 : hp1 ∈ halfSet P := Finset.max'_mem (halfSet P) hPne
        have hksub : k - k = 0 := Nat.sub_self k
        simp only [Nat.sub_zero, hmem1, ↓reduceIte, hksub, Nat.cast_zero, add_zero, ← hrange]
        ring
      have hsplitR : ∑ j ∈ Finset.range (k + 1),
            (if hp0 + j ∈ halfSet P then hwFn P s w ((hd1 : ℤ) - ((k - j : ℕ) : ℤ)) else 0) =
          (if hp0 + k ∈ halfSet P then hwFn P s w (hd1 : ℤ) else 0) +
          (∑ j ∈ Finset.range (k - 1),
            if hp0 + (j + 1) ∈ halfSet P then hwFn P s w ((hd1 : ℤ) - ((k - (j + 1) : ℕ) : ℤ)) else 0) +
          hwFn P s w ((hd1 : ℤ) - (k : ℤ)) := by
        rw [Finset.sum_range_succ, hrange, Finset.sum_range_succ']
        have hmem0 : hp0 ∈ halfSet P := Finset.min'_mem (halfSet P) hPne
        have hksub : k - k = 0 := Nat.sub_self k
        simp only [Nat.add_zero, hmem0, ↓reduceIte, Nat.sub_zero, hksub, Nat.cast_zero, sub_zero, ← hrange]
        ring
      have heq0 := half_poly_eq ht hs_eq hval ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))
      rw [hL, hR, hsplitL, hsplitR, hmid] at heq0
      linarith
  -- Now prove by strong induction on `k`!
  intro k hk hsymP
  have hprefix : ∀ j ≤ k, j < k → hwFn P s w ((hd0 : ℤ) + (j : ℤ)) = hwFn P s w ((hd1 : ℤ) - (j : ℤ)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro _ hjlt
      have hst := hstep j (by omega) (fun i hi => hsymP i (by omega))
        (fun i hi => ih i hi (by omega) (by omega))
      simp only [← hsymP j hjlt] at hst
      rw [hd_eq] at hst
      linarith
  have hW : ∀ j < k, hwFn P s w ((hd0 : ℤ) + (j : ℤ)) = hwFn P s w ((hd1 : ℤ) - (j : ℤ)) :=
    fun j hj => hprefix j hj.le hj
  exact ⟨hW, hstep k hk hsymP hW⟩

/-- No symmetric `P` can have a minimal fractional support `w`! -/
theorem not_symmetric_P {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty → suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    let hp0 := (halfSet P).min' hPne
    let hp1 := (halfSet P).max' hPne
    ¬ (∀ k ≤ hp1 - hp0, (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P)) := by
  intro hp0 hp1 hsym
  have hEU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  let hd0 := (halfSet (suppGK P s w)).min' hEne
  let hd1 := (halfSet (suppGK P s w)).max' hEne
  obtain ⟨hsum_eq, hd_eq, _⟩ := half_min_max_eq ht hs_eq hval hPne hEne
  -- Show `∀ j : ℕ, hwFn (hd0 + j) = hwFn (hd1 - j)` by strong induction!
  have hW_sym : ∀ hx : ℤ, hwFn P s w hx = hwFn P s w ((hd0 : ℤ) + (hd1 : ℤ) - hx) := by
    -- Wait: easier via `Polynomial ℝ` or direct `half_sym_prefix_and_step`?
    -- Actually `half_sym_prefix_and_step` only covers `j ≤ hp1 - hp0`!
    -- Even better: if `P` is symmetric (`∀ hp ∈ halfSet P, hp0 + hp1 - hp ∈ halfSet P`),
    -- we don't even need `W` symmetric! Just construct `v = 1_{x1, d0+d1-x1}`? NO, we DO need `d0+d1-x1 ∈ supp w`!
    -- And `W_sym` follows in 5 lines from `half_poly_eq`: since `P` is symmetric, let `W_sym` by strong induction on `hx - hd0`!
    have hW_nat : ∀ k : ℕ, hwFn P s w ((hd0 : ℤ) + (k : ℤ)) = hwFn P s w ((hd1 : ℤ) - (k : ℤ)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have heq := half_poly_eq ht hs_eq hval ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))
        -- Re-index RHS by `hp ↦ hp0 + hp1 - hp` (a bijection on `halfSet P` by `hsym`!)
        have hbij : ∀ hp ∈ halfSet P, hp0 + hp1 - hp ∈ halfSet P := fun hp hpm => by
          have hge := Finset.min'_le _ hp hpm
          have hle := Finset.le_max' _ hp hpm
          have hk' : hp - hp0 ≤ hp1 - hp0 := by omega
          have h1' : hp0 + (hp - hp0) ∈ halfSet P := by rwa [Nat.add_sub_cancel' hge]
          have h2' := (hsym (hp - hp0) hk').mp h1'
          have h3' : hp1 - (hp - hp0) = hp0 + hp1 - hp := by omega
          rwa [← h3']
        have hR_rew : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
            ∑ hp ∈ halfSet P, hwFn P s w ((hd1 : ℤ) - ((k : ℤ) - ((hp1 : ℤ) - (hp : ℤ)))) := by
          refine Finset.sum_bij (fun hp _ => hp0 + hp1 - hp) hbij ?_ ?_ ?_
          · intro a ha b hb hab
            have := Finset.le_max' _ a ha; have := Finset.le_max' _ b hb; omega
          · intro b hb
            refine ⟨hp0 + hp1 - b, hbij b hb, ?_⟩
            have := Finset.min'_le _ b hb; have := Finset.le_max' _ b hb; omega
          · intro hp hpm
            have := Finset.min'_le _ hp hpm; have := Finset.le_max' _ hp hpm
            congr 1; omega
        rw [hR_rew] at heq
        -- Split off `hp = hp1` from BOTH sides!
        have hp1_mem : hp1 ∈ halfSet P := Finset.max'_mem _ _
        rw [← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hp1_mem] at heq
        have hrest : ∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ))) =
            ∑ hp ∈ (halfSet P).erase hp1, hwFn P s w ((hd1 : ℤ) - ((k : ℤ) - ((hp1 : ℤ) - (hp : ℤ)))) := by
          refine Finset.sum_congr rfl fun hp hpm => ?_
          have hne : hp ≠ hp1 := (Finset.mem_erase.mp hpm).1
          have hle : hp ≤ hp1 := Finset.le_max' _ hp (Finset.mem_erase.mp hpm).2
          have hlt : hp < hp1 := lt_of_le_of_ne hle hne
          by_cases hkj : hp1 - hp ≤ k
          · have hlt_k : k - (hp1 - hp) < k := by omega
            have hih := ih (k - (hp1 - hp)) hlt_k
            have he1 : (hp : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ)) = (hd0 : ℤ) + ((k - (hp1 - hp) : ℕ) : ℤ) := by omega
            have he2 : (hd1 : ℤ) - ((k : ℤ) - ((hp1 : ℤ) - (hp : ℤ))) = (hd1 : ℤ) - ((k - (hp1 - hp) : ℕ) : ℤ) := by omega
            rw [he1, he2]; exact hih
          · -- Both indices are out of `[hd0, hd1]`!
            have hz : ∀ z : ℤ, (z < (hd0 : ℤ) ∨ (hd1 : ℤ) < z) → hwFn P s w z = 0 := fun z hz => by
              unfold hwFn wExt; split_ifs with h
              · by_contra hne0
                have hpos : 0 < w (263 + 2 * z).toNat := lt_of_le_of_ne (hval.1 _ h.2).1 (Ne.symm hne0)
                have hS : (263 + 2 * z).toNat ∈ suppGK P s w := Finset.mem_filter.mpr ⟨h.2, hpos⟩
                obtain ⟨hx', _, hx_eq, _⟩ := mem_UGK_iff.mp (hEU hS)
                have hx_mem : hx' ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hEU).mpr (hx_eq ▸ hS)
                have := Finset.min'_le _ _ hx_mem; have := Finset.le_max' _ _ hx_mem
                unfold fromHalf at hx_eq; omega
              · rfl
            rw [hz _ (Or.inl (by omega)), hz _ (Or.inr (by omega))]
        rw [hrest] at heq
        have he1 : (hp1 : ℤ) + ((hd0 : ℤ) + (k : ℤ) - (hp1 : ℤ)) = (hd0 : ℤ) + (k : ℤ) := by omega
        have he2 : (hd1 : ℤ) - ((k : ℤ) - ((hp1 : ℤ) - (hp1 : ℤ))) = (hd1 : ℤ) - (k : ℤ) := by omega
        rw [he1, he2] at heq; linarith
    intro hx
    by_cases hge : (hd0 : ℤ) ≤ hx
    · have := hW_nat (hx - (hd0 : ℤ)).toNat
      have h1' : (hd0 : ℤ) + (((hx - (hd0 : ℤ)).toNat : ℕ) : ℤ) = hx := by omega
      have h2' : (hd1 : ℤ) - (((hx - (hd0 : ℤ)).toNat : ℕ) : ℤ) = (hd0 : ℤ) + (hd1 : ℤ) - hx := by omega
      rwa [h1', h2'] at this
    · have hlt : hx < (hd0 : ℤ) := lt_of_not_ge hge
      have hz : ∀ z : ℤ, (z < (hd0 : ℤ) ∨ (hd1 : ℤ) < z) → hwFn P s w z = 0 := fun z hz => by
        unfold hwFn wExt; split_ifs with h
        · by_contra hne0
          have hpos : 0 < w (263 + 2 * z).toNat := lt_of_le_of_ne (hval.1 _ h.2).1 (Ne.symm hne0)
          have hS : (263 + 2 * z).toNat ∈ suppGK P s w := Finset.mem_filter.mpr ⟨h.2, hpos⟩
          obtain ⟨hx', _, hx_eq, _⟩ := mem_UGK_iff.mp (hEU hS)
          have hx_mem : hx' ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hEU).mpr (hx_eq ▸ hS)
          have := Finset.min'_le _ _ hx_mem; have := Finset.le_max' _ _ hx_mem
          unfold fromHalf at hx_eq; omega
        · rfl
      rw [hz _ (Or.inl hlt), hz _ (Or.inr (by omega))]
  -- Now construct `v = 1_{x1, x1'}` where `w x1 = 1`, `x1' = mirror of x1`!
  obtain ⟨x1, hx1E, hx1w⟩ := h1
  obtain ⟨xf, hxfE, hxf0, hxf1⟩ := hfrac
  have hx1S : x1 ∈ suppGK P s w := Finset.mem_filter.mpr ⟨hx1E, by linarith⟩
  obtain ⟨hx1, _, rfl, _⟩ := mem_UGK_iff.mp (hEU hx1S)
  have hx1_mem : hx1 ∈ halfSet (suppGK P s w) := (mem_halfSet_iff hEU).mpr hx1S
  have hx1_le : hd0 ≤ hx1 ∧ hx1 ≤ hd1 := ⟨Finset.min'_le _ _ hx1_mem, Finset.le_max' _ _ hx1_mem⟩
  let hx1' : ℕ := hd0 + hd1 - hx1
  have hmir_w : hwFn P s w (hx1' : ℤ) = 1 := by
    have h1' := hW_sym (hx1 : ℤ)
    have h2' : (hd0 : ℤ) + (hd1 : ℤ) - (hx1 : ℤ) = (hx1' : ℤ) := by dsimp only [hx1']; omega
    rw [h2'] at h1'
    rw [← h1', hwFn_eq_wExt]; simp only [hx1E, ↓reduceIte]; exact hx1w
  have hx1'E : fromHalf hx1' ∈ EGK P s ∧ w (fromHalf hx1') = 1 := by
    rw [hwFn_eq_wExt] at hmir_w
    by_cases hm : fromHalf hx1' ∈ EGK P s
    · simp only [hm, ↓reduceIte] at hmir_w; exact ⟨hm, hmir_w⟩
    · simp only [hm, ↓reduceIte] at hmir_w; norm_num at hmir_w
  let v : ℕ → ℝ := fun x => if x = fromHalf hx1 ∨ x = fromHalf hx1' then 1 else 0
  have hv_val : validGK P s v := by
    refine valid_of_half_poly_eq ht hs_eq (fun x _ => by dsimp only [v]; split_ifs <;> norm_num) (fun hr => ?_)
    have hbij : ∀ hp ∈ halfSet P, hp0 + hp1 - hp ∈ halfSet P := fun hp hpm => by
      have hge := Finset.min'_le _ hp hpm; have hle := Finset.le_max' _ hp hpm
      have h1' : hp0 + (hp - hp0) ∈ halfSet P := by rwa [Nat.add_sub_cancel' hge]
      have h2' := (hsym (hp - hp0) (by omega)).mp h1'
      have h3' : hp1 - (hp - hp0) = hp0 + hp1 - hp := by omega
      rwa [← h3']
    refine Finset.sum_bij (fun hp _ => hp0 + hp1 - hp) hbij ?_ ?_ ?_
    · intro a ha b hb hab
      have := Finset.le_max' _ a ha; have := Finset.le_max' _ b hb; omega
    · intro b hb
      refine ⟨hp0 + hp1 - b, hbij b hb, ?_⟩
      have := Finset.min'_le _ b hb; have := Finset.le_max' _ b hb; omega
    · intro hp hpm
      have := Finset.min'_le _ hp hpm; have := Finset.le_max' _ hp hpm
      -- Check `hwFn v (hp + hr) = hwFn v ((hp0 + hp1 - hp) + hs - hr)`: mirror image across `hd0 + hd1`!
      have hmir_eq : ∀ z : ℤ, hwFn P s v z = hwFn P s v ((hd0 : ℤ) + (hd1 : ℤ) - z) := fun z => by
        have hiff : (∃ h : ℕ, z = (h : ℤ) ∧ (h = hx1 ∨ h = hx1')) ↔
            (∃ h : ℕ, (hd0 : ℤ) + (hd1 : ℤ) - z = (h : ℤ) ∧ (h = hx1 ∨ h = hx1')) := by
          constructor
          · rintro ⟨h, rfl, rfl | rfl⟩
            · exact ⟨hx1', by omega, Or.inr rfl⟩
            · exact ⟨hx1, by omega, Or.inl rfl⟩
          · rintro ⟨h, hzeq, rfl | rfl⟩
            · exact ⟨hx1', by omega, Or.inr rfl⟩
            · exact ⟨hx1, by omega, Or.inl rfl⟩
        have heval : ∀ z' : ℤ, hwFn P s v z' = if ∃ h : ℕ, z' = (h : ℤ) ∧ (h = hx1 ∨ h = hx1') then 1 else 0 := fun z' => by
          by_cases hex : ∃ h : ℕ, z' = (h : ℤ) ∧ (h = hx1 ∨ h = hx1')
          · simp only [hex, ↓reduceIte]
            rcases hex with ⟨h, rfl, rfl | rfl⟩
            · rw [hwFn_eq_wExt]; simp only [hx1E, ↓reduceIte, v, true_or]
            · rw [hwFn_eq_wExt]; simp only [hx1'E.1, ↓reduceIte, v, or_true]
          · simp only [hex, ↓reduceIte]
            unfold hwFn wExt
            split_ifs with h0
            · dsimp only [v]; split_ifs with h1'
              · exfalso; apply hex
                rcases h1' with h1' | h1'
                · exact ⟨hx1, by unfold fromHalf at h1'; omega, Or.inl rfl⟩
                · exact ⟨hx1', by unfold fromHalf at h1'; omega, Or.inr rfl⟩
              · rfl
            · rfl
        rw [heval z, heval _, if_congr hiff rfl rfl]
      have harg : (hd0 : ℤ) + (hd1 : ℤ) - ((hp : ℤ) + hr) = ((hp0 + hp1 - hp : ℕ) : ℤ) + hs - hr := by omega
      rw [← harg]; exact hmir_eq _
  have hv_ne : (suppGK P s v).Nonempty := ⟨fromHalf hx1, Finset.mem_filter.mpr ⟨hx1E, by simp [v]⟩⟩
  have hv_sub : suppGK P s v ⊆ suppGK P s w := fun x hx => by
    obtain ⟨hxE, hxv⟩ := Finset.mem_filter.mp hx
    dsimp only [v] at hxv
    by_cases h1' : x = fromHalf hx1 ∨ x = fromHalf hx1'
    · rcases h1' with rfl | rfl
      · exact hx1S
      · exact Finset.mem_filter.mpr ⟨hx1'E.1, by linarith [hx1'E.2]⟩
    · simp only [h1', ↓reduceIte] at hxv; linarith
  have hsub_back := hmin v hv_val hv_ne hv_sub
  have hxf_in_v := hsub_back (Finset.mem_filter.mpr ⟨hxfE, hxf0⟩)
  have hxf_vpos := (Finset.mem_filter.mp hxf_in_v).2
  dsimp only [v] at hxf_vpos
  by_cases h1' : xf = fromHalf hx1 ∨ xf = fromHalf hx1'
  · rcases h1' with rfl | rfl <;> linarith [hx1'E.2]
  · simp only [h1', ↓reduceIte] at hxf_vpos; linarith

/-- Row-support propagation lemma in half-coordinates:
if `hp ∈ halfSet P` and `hx ∈ halfSet (suppGK P s w)` with `2 * (hx - hp) ≠ hs`,
then `∃ hp' ∈ halfSet P, (hp' + hp + hs - hx) ∈ halfSet (suppGK P s w)`. -/
theorem half_row_support {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    {hp hx : ℕ} (hpm : hp ∈ halfSet P) (hxm : hx ∈ halfSet (suppGK P s w)) :
    ∃ hp' ∈ halfSet P, ∃ hy ∈ halfSet (suppGK P s w), (hy : ℤ) = (hp' : ℤ) + (hp : ℤ) + hs - (hx : ℤ) := by
  have hEU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have h1 := half_poly_eq ht hs_eq hval ((hx : ℤ) - (hp : ℤ))
  have hx_pos : 0 < hwFn P s w (hx : ℤ) := by
    have hS := (mem_halfSet_iff hEU).mp hxm
    have hF := Finset.mem_filter.mp hS
    rw [hwFn_eq_wExt]; simp only [hF.1, ↓reduceIte]; exact hF.2
  have hL_pos : 0 < ∑ p' ∈ halfSet P, hwFn P s w ((p' : ℤ) + ((hx : ℤ) - (hp : ℤ))) := by
    have hle : hwFn P s w ((hp : ℤ) + ((hx : ℤ) - (hp : ℤ))) ≤
        ∑ p' ∈ halfSet P, hwFn P s w ((p' : ℤ) + ((hx : ℤ) - (hp : ℤ))) :=
      Finset.single_le_sum (fun p' _ => hwFn_nonneg (fun x h => (hval.1 x h).1) _) hpm
    have heq : (hp : ℤ) + ((hx : ℤ) - (hp : ℤ)) = (hx : ℤ) := by ring
    rw [heq] at hle; linarith
  rw [h1] at hL_pos
  have hex : ∃ hp' ∈ halfSet P, 0 < hwFn P s w ((hp' : ℤ) + hs - ((hx : ℤ) - (hp : ℤ))) := by
    by_contra hnone; push Not at hnone
    have hle0 : ∑ p' ∈ halfSet P, hwFn P s w ((p' : ℤ) + hs - ((hx : ℤ) - (hp : ℤ))) ≤ 0 :=
      Finset.sum_nonpos fun p' hp' => hnone p' hp'
    linarith
  obtain ⟨hp', hpm', hpos'⟩ := hex
  unfold hwFn wExt at hpos'
  split_ifs at hpos' with h0
  · have hS : (263 + 2 * ((hp' : ℤ) + hs - ((hx : ℤ) - (hp : ℤ)))).toNat ∈ suppGK P s w :=
      Finset.mem_filter.mpr ⟨h0.2, hpos'⟩
    obtain ⟨hy, _, hy_eq, _⟩ := mem_UGK_iff.mp (hEU hS)
    refine ⟨hp', hpm', hy, (mem_halfSet_iff hEU).mpr (hy_eq ▸ hS), ?_⟩
    unfold fromHalf at hy_eq; omega
  · linarith

end

end Gk05
