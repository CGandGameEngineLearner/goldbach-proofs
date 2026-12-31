import Conjectures.TriangleLogSaving.Gr05.Sieve

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def box (l h d b : ℕ) := (Icc l h).filter fun z => z % d = b % d
def strip (l h d : ℕ) (b : ℤ) := (Icc l h).filter fun (z : ℕ) => (d:ℤ) ∣ (z:ℤ) + b
def ban (N d : ℕ) := (Y N).primesLE.filter fun p => ¬p ∣ d
def ok (N d b : ℕ) := ∀ p ∈ (Y N).primesLE, p ∣ d → ¬p ∣ b

lemma inBox {z l h d b : ℕ} :
    z ∈ box l h d b ↔ z ∈ Icc l h ∧ z ≡ b [MOD d] := mem_filter

lemma strip_eq {l h d : ℕ} (hd : 0 < d) (b : ℤ) :
    strip l h d b = box l h d ((-b) % d).toNat := by
  ext z
  rw [strip,inBox,mem_filter,Nat.modEq_iff_dvd]
  have hn := Int.emod_nonneg (-b) (show (d:ℤ) ≠ 0 by omega)
  rw [Int.toNat_of_nonneg hn, Int.emod_def]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1, by convert dvd_sub (dvd_neg.mpr h2) (dvd_mul_right (d:ℤ) ((-b)/d)) using 1; ring⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1, by convert dvd_neg.mpr (dvd_add h2 (dvd_mul_right (d:ℤ) ((-b)/d))) using 1; ring⟩

lemma qr_div {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {z : ℤ} :
    (qr s:ℤ) ∣ z ↔ ∀ p ∈ s, (p:ℤ) ∣ z := by
  have e (t : ℕ) : (t:ℤ) ∣ z ↔ t ∣ z.natAbs := by rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  simp only [e]
  unfold qr
  constructor
  · exact fun h p hp => dvd_trans (dvd_prod_of_mem _ hp) h
  · apply Finset.prod_dvd_of_isRelPrime
    exact fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)

lemma box_cut {l h N d b : ℕ} (hb : ok N d b) :
    (box l h d b).filter (clean N) =
      (box l h d b).filter (fun z => ∀ p ∈ ban N d, ¬p ∣ z) := by
  ext z
  simp only [mem_filter,ban]
  refine and_congr_right fun hz => ?_
  refine ⟨fun hz' p hp => hz' p hp.1, fun hz' p hp => ?_⟩
  by_cases hh : p ∣ d
  · exact fun h => hb p hp hh (((inBox.mp hz).2.of_dvd hh).dvd_iff (dvd_refl _)|>.mp h)
  · exact hz' p ⟨hp,hh⟩

lemma box_bad {l h N d b : ℕ} (hb : ¬ok N d b) :
    (box l h d b).filter (clean N) = ∅ := by
  rw [filter_eq_empty_iff]
  exact fun z hz hc => hb fun p hp hd h => hc p hp (((inBox.mp hz).2.of_dvd hd).dvd_iff (dvd_refl _)|>.mpr h)

lemma pairBox {l h N d b : ℕ} {s : Finset ℕ} (hs : s ⊆ ban N d) :
    ∃ a : ℕ, ((box l h d b).filter fun z => ∀ p ∈ s, p ∣ z) = box l h (d*qr s) a := by
  have cp : d.Coprime (qr s) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((Nat.prime_of_mem_primesLE (mem_filter.mp (hs hp)).1).coprime_iff_not_dvd.mpr
      (mem_filter.mp (hs hp)).2).symm
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder cp b 0
  refine ⟨a,?_⟩
  ext z
  rw [mem_filter,inBox,inBox,Nat.modEq_and_modEq_iff_modEq_mul cp |>.symm,
    show z ≡ a [MOD d] ↔ z ≡ b [MOD d] from ⟨fun t => t.trans ha, fun t => t.trans ha.symm⟩,
    show z ≡ a [MOD qr s] ↔ z ≡ 0 [MOD qr s] from ⟨fun t => t.trans hb, fun t => t.trans hb.symm⟩,Nat.modEq_zero_iff_dvd,← Int.natCast_dvd_natCast,
    qr_div (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp (hs hp)).1)]
  simp only [Int.natCast_dvd_natCast,and_assoc]

end Crown
