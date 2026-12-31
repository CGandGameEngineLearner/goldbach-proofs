import Conjectures.TriangleLogSaving.Eg05.Frame
import Conjectures.TriangleLogSaving.Ek03.CubeCut

open Finset ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius
noncomputable section
namespace EG05

def signature (n a : ℕ) := (Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ a

variable {S T M n t a b d i j v : ℕ}

lemma signature_iff : d ∈ signature n a ↔ 0 < d ∧ d^16 ≤ n ∧ d ∣ a := by
  simp only [signature,mem_filter,mem_Icc]
  exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨h,h'⟩ =>
    ⟨⟨h,(Nat.le_pow (by decide)).trans h'.1⟩,h'⟩⟩

lemma signature_drop (ha : a.Prime) (hu : n < a^16) (b : ℕ) :
    signature n (a*b) = signature n b := by
  ext d
  rw [signature_iff,signature_iff]
  constructor
  · rintro ⟨hd,hl,he⟩
    have hn : ¬a ∣ d := fun he => hu.not_ge
      ((Nat.pow_le_pow_left (Nat.le_of_dvd hd he) _).trans hl)
    exact ⟨hd,hl,(ha.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left he⟩
  · exact fun ⟨hd,hl,he⟩ => ⟨hd,hl,dvd_mul_of_dvd_right he _⟩

lemma wt_signature (n : ℕ) (hb : 0 < b) :
    EK03.wt n b = -(∑ d ∈ signature n b, (μ d : ℝ)) := by
  have he : (Icc 1 b).filter (fun d => d ∣ b ∧ d^16 ≤ n) = signature n b := by
    ext d
    simp only [mem_filter,mem_Icc,signature_iff]
    exact ⟨fun ⟨⟨h,_⟩,hd,h'⟩ => ⟨h,h',hd⟩,fun ⟨h,h',hd⟩ =>
      ⟨⟨h,Nat.le_of_dvd hb hd⟩,hd,h'⟩⟩
  rw [EK03.wt,he]

lemma wt_drop (ha : a.Prime) (hu : n < a^16) (hb : 0 < b) :
    EK03.wt n (a*b) = EK03.wt n b := by
  rw [wt_signature n (Nat.mul_pos ha.pos hb),wt_signature n hb,signature_drop ha hu]

lemma wt_small (hv : 1 < v) (hu : v^16 ≤ n) : EK03.wt n v = 0 := by
  have he : signature n v = v.divisors := by
    ext d
    rw [signature_iff]
    constructor
    · exact fun ⟨_,_,hd⟩ => Nat.mem_divisors.mpr ⟨hd,by omega⟩
    · intro h
      have hd := Nat.dvd_of_mem_divisors h
      exact ⟨Nat.pos_of_mem_divisors h,(Nat.pow_le_pow_left (Nat.le_of_dvd
        (by omega : 0 < v) hd) _).trans hu,hd⟩
  rw [wt_signature n (by omega : 0 < v),he,EK03.Cube.mu_zero hv.ne',neg_zero]

lemma missing_cut (hi : i.Prime) (hj : j.Prime) (hij : i < j) (hv : 0 < v) (hli : v < i)
    (hd : d ∣ i*j*v) (hn : ¬ i*j ∣ d) : d ≤ i*j := by
  have hp := hi.pos
  have hq := hj.pos
  by_cases he : i ∣ d
  · have hn' : ¬ j ∣ d := fun hjd => hn
      (((Nat.coprime_primes hi hj).mpr hij.ne).mul_dvd_of_dvd_of_dvd he hjd)
    rw [mul_comm i,mul_assoc] at hd
    have h := (hj.coprime_iff_not_dvd.mpr hn').symm.dvd_of_dvd_mul_left hd
    exact (Nat.le_of_dvd (by positivity) h).trans (Nat.mul_le_mul_left _ (hli.le.trans hij.le))
  · rw [mul_assoc] at hd
    have h := (hi.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hd
    exact (Nat.le_of_dvd (by positivity) h).trans ((Nat.mul_le_mul_left _ hli.le).trans_eq
      (mul_comm ..))

lemma wt_pair (hi : i.Prime) (hj : j.Prime) (hij : i < j) (hv : 1 < v) (hli : v < i)
    (ht : t = i*j) (hu : t^16 ≤ n) (hl : n < (2*t)^16) : EK03.wt n (t*v) = -1 := by
  subst t
  have h₀ := (Nat.coprime_primes hi hj).mpr hij.ne
  have h₁ := hi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hli)
  have h₂ := hj.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (hli.trans hij))
  have ht := Nat.mul_pos hi.pos hj.pos
  have hm : μ (i*j) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime h₀,moebius_apply_prime hi,moebius_apply_prime hj]
    norm_num
  have he : signature n (i*j*v) = (i*j*v).divisors.filter (fun d => d^16 ≤ n) := by
    ext d
    rw [signature_iff,mem_filter]
    exact ⟨fun ⟨_,hu,hd⟩ => ⟨Nat.mem_divisors.mpr ⟨hd,by positivity⟩,hu⟩,
      fun ⟨h,hu⟩ => ⟨Nat.pos_of_mem_divisors h,hu,Nat.dvd_of_mem_divisors h⟩⟩
  rw [wt_signature n (by positivity : 0 < i*j*v),he]
  apply congrArg Neg.neg
  refine EK03.Cube.weighted_pair ht hv (h₁.mul_left h₂) hu hm ?_ ?_
  · intro d hd hn
    exact (Nat.pow_le_pow_left (missing_cut hi hj hij (by omega) hli
      (Nat.dvd_of_mem_divisors hd) hn) 16).trans hu
  · intro d hd h he
    have ha : d < 2*(i*j) := lt_of_not_ge fun h =>
      hl.not_ge ((Nat.pow_le_pow_left h 16).trans he)
    have hb := Nat.pos_of_mem_divisors hd
    obtain ⟨r,rfl⟩ := h
    rw [mul_comm 2] at ha
    have hr := Nat.lt_of_mul_lt_mul_left ha
    have hr' := Nat.pos_of_mul_pos_left hb
    rw [show r=1 by omega,mul_one]

end EG05
end
