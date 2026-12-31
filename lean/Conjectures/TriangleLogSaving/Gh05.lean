import Mathlib
import Conjectures.TriangleLogSaving.Gh03
import Conjectures.TriangleLogSaving.Fb11

section
open Finset
open scoped Classical
namespace ProofGH05
noncomputable section

def Z (n : ℕ) := (n:ℝ)/(Real.log n)^2
def I (n : ℕ) := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def R (n : ℕ) := (I n).filter fun x => (n-x).Prime ∧ n < x.minFac^3
def G (n : ℕ) := (R n).filter Nat.Prime
def T (n : ℕ) := (R n \ G n).filter fun x => x.minFac^5 ≤ n^2
def M (n : ℕ) := ((R n \ G n) \ T n).filter fun x => 4*x.minFac^2 ≤ n
def r (n : ℕ) := ((R n).card:ℝ)
def t (n : ℕ) := ((T n).card:ℝ)
def m (n : ℕ) := ((M n).card:ℝ)
def S (n : ℕ) := Finset.Icc 0 n
def pairs (C D : Finset ℕ) (z : ℕ) := (((C ×ˢ D).filter fun u => u.1 + u.2 = z).card:ℝ)
def H (n : ℕ) := pairs (T n) (T n)
def J (n : ℕ) := pairs (M n) (T n)
def d (n : ℕ) := ∑ z ∈ S n, (H n z)^2
def v (n : ℕ) := ∑ z ∈ S n, J n z * H n z
def Δ (n : ℕ) := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)
def ph (n : ℕ) (C : Finset ℕ) (b : ℕ) :=
  (∑ x ∈ C, Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (b:ℂ) * (x:ℂ) / (n:ℂ))) / (C.card:ℂ)
def W (n b : ℕ) := ‖ph n (T n) b‖ * ‖ph n (M n) b - ph n (T n) b‖
def E (n : ℕ) := (∑ z ∈ S n, |J n z - (v n/d n)*H n z|)/(m n*t n)
def win (n : ℕ) := (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
def rough (n x : ℕ) := ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
def RR (n : ℕ) := (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
def hit (n q : ℕ) := ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
def A (n : ℕ) := (RR n).filter (hit n)
def D (n : ℕ) := (RR n).filter fun q => ¬ Nat.Prime (n-q)
def κ := Real.log (4/3) / Real.log 2
def dev (n : ℕ) := |((D n).card:ℝ) - ((A n).card:ℝ)/κ|
def Bad (c δ : ℝ) (n : ℕ) := c*Z n ≤ r n ∧ r n ≤ 12*m n ∧ (d n = 0 ∨ 2*d n < v n) ∧
 (∀ b ∈ Finset.range n, Δ n^3 * W n b ≤ δ)

end
end ProofGH05
end

section
open Finset
open scoped Classical
namespace ProofGH05
noncomputable section

private lemma mirror_card {n : ℕ} {X Y : Finset ℕ}
    (h : ∀ x ∈ X, x ≤ n ∧ n-x ∈ Y) : X.card ≤ Y.card := by
  refine Finset.card_le_card_of_injOn (fun x => n-x) (fun x hx => (h x hx).2) ?_
  intro x hx y hy hxy
  change n-x = n-y at hxy
  have := (h x hx).1
  have := (h y hy).1
  omega

private lemma composite_count (n : ℕ) : (M n).card + (T n).card ≤ (D n).card := by
  have hMT : Disjoint (M n) (T n) := by
    refine Finset.disjoint_left.mpr fun x hx => ?_
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  rw [← card_union_of_disjoint hMT]
  have hsub : M n ∪ T n ⊆ R n \ G n := by
    refine union_subset (fun x hx => ?_) (fun x hx => ?_)
    · exact (mem_sdiff.mp (mem_filter.mp hx).1).1
    · exact (mem_filter.mp hx).1
  apply (card_le_card hsub).trans
  apply mirror_card (n := n)
  intro x hx
  obtain ⟨hr,hg⟩ := mem_sdiff.mp hx
  obtain ⟨hi,hq,hsmall⟩ := mem_filter.mp hr
  obtain ⟨hix,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨hx1,hxn⟩ := mem_Icc.mp hix
  have hw : n-x ∈ win n := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  have hrough : rough n x := by
    intro p _ hp hp3 hpd
    have hle := Nat.minFac_le_of_dvd hp.two_le hpd
    exact hsmall.not_ge ((Nat.pow_le_pow_left hle 3).trans hp3)
  have hnp : ¬ x.Prime := fun hp => hg (mem_filter.mpr ⟨hr,hp⟩)
  refine ⟨hxn, mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hq, ?_⟩, ?_⟩⟩
  · rwa [Nat.sub_sub_self hxn]
  · rwa [Nat.sub_sub_self hxn]

private lemma hit_count (n : ℕ) (hn : 1024 ≤ n) : (A n).card ≤ (T n).card := by
  apply mirror_card (n := n)
  intro q hq
  obtain ⟨hr,p,_,hp,_,hp5,hpd⟩ := mem_filter.mp hq
  obtain ⟨hw,hprime,hrough⟩ := mem_filter.mp hr
  obtain ⟨hqn,hlo,hhi⟩ := mem_filter.mp hw
  have hqle := (mem_range.mp hqn).le
  let x := n-q
  have hxlo : n ≤ 4*x := by dsimp [x]; omega
  have hxhi : 2*x < n := by dsimp [x]; omega
  have hx : 4 ≤ x := by omega
  have hi : x ∈ I n := mem_filter.mpr ⟨mem_Icc.mpr (by omega),hxlo,hxhi⟩
  have hmin := Nat.minFac_prime (show x ≠ 1 by omega)
  have hf : n < x.minFac^3 := by
    by_contra! hle
    have hfI : x.minFac ∈ Finset.Icc 2 n :=
      mem_Icc.mpr ⟨hmin.two_le,(Nat.minFac_le (by omega : 0 < x)).trans (by omega)⟩
    exact hrough _ hfI hmin hle (Nat.minFac_dvd x)
  have hR : x ∈ R n := by
    refine mem_filter.mpr ⟨hi,?_,hf⟩
    simpa only [x, Nat.sub_sub_self hqle] using hprime
  have hp' : x.minFac^5 ≤ n^2 :=
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hpd) 5).trans hp5
  have hnp : ¬ x.Prime := by
    intro h
    rw [h.minFac_eq] at hp'
    have h3 : 16 < x^3 := lt_of_lt_of_le (by decide : 16 < (4:ℕ)^3)
      (Nat.pow_le_pow_left hx 3)
    have hx0 : 0 < x := by omega
    apply hp'.not_gt
    calc
      n^2 ≤ (4*x)^2 := Nat.pow_le_pow_left hxlo 2
      _ = 16*x^2 := by ring
      _ < x^3*x^2 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = x^5 := by ring
  exact ⟨hqle,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hR,fun hg => hnp (mem_filter.mp hg).2⟩,hp'⟩⟩

private lemma kappa_lower : (2:ℝ)/5 ≤ κ := by
  have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2)
    (by norm_num : (2:ℝ)^2 ≤ ((4:ℝ)/3)^5)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (by linarith)

lemma compare (n : ℕ) (hn : 1024 ≤ n) :
    m n + t n ≤ ((D n).card:ℝ) ∧ ((A n).card:ℝ) / κ ≤ (5/2)*t n := by
  constructor
  · unfold m t
    exact_mod_cast composite_count n
  · have h : ((A n).card:ℝ) ≤ t n := by unfold t; exact_mod_cast hit_count n hn
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/5) kappa_lower)).mpr
    calc
      _ ≤ (5/2)*t n*(2/5) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left kappa_lower (by unfold t; positivity)

end
end ProofGH05
end

section
open Finset
open scoped Classical
namespace ProofGH05
noncomputable section

private lemma est_pair_mass {n : ℕ} {C D : Finset ℕ}
    (hC : ∀ x ∈ C, 2*x < n) (hD : ∀ y ∈ D, 2*y < n) :
    (∑ z ∈ S n, pairs C D z) = (C.card : ℝ) * (D.card : ℝ) := by
  have hmap : Set.MapsTo (fun u : ℕ × ℕ => u.1 + u.2) (↑(C ×ˢ D)) (↑(S n)) := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    have hx' := hC u.1 hx
    have hy' := hD u.2 hy
    exact mem_Icc.mpr ⟨Nat.zero_le _, by change u.1 + u.2 ≤ n; omega⟩
  have hf := card_eq_sum_card_fiberwise hmap
  rw [card_product] at hf
  unfold pairs
  exact_mod_cast hf.symm

lemma discrepancy {n : ℕ} (hm : 0 < m n) (ht : 0 < t n) (hsize : 3*m n ≤ 5*t n)
    (h : d n = 0 ∨ 2*d n < v n) : 1/5 ≤ E n := by
  have hR (x : ℕ) (hx : x ∈ R n) : 2*x < n :=
    (mem_filter.mp (mem_filter.mp hx).1).2.2
  have hT (x : ℕ) (hx : x ∈ T n) : 2*x < n :=
    hR x (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hM (x : ℕ) (hx : x ∈ M n) : 2*x < n :=
    hR x (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1
  have hH : (∑ z ∈ S n, H n z) = t n * t n := est_pair_mass hT hT
  have hJ : (∑ z ∈ S n, J n z) = m n * t n := est_pair_mass hM hT
  unfold E
  rw [le_div_iff₀ (mul_pos hm ht)]
  refine le_trans ?_ (abs_sum_le_sum_abs _ _)
  rw [sum_sub_distrib, ← mul_sum, hJ, hH]
  by_cases hd : d n = 0
  · rw [hd, div_zero, zero_mul, sub_zero, abs_of_pos (mul_pos hm ht)]
    linarith only [mul_pos hm ht]
  · have hd0 : 0 ≤ d n := sum_nonneg (fun _ _ => sq_nonneg _)
    have hv : 2 < v n / d n := (lt_div_iff₀ (lt_of_le_of_ne hd0 (Ne.symm hd))).mpr
      (h.resolve_left hd)
    refine le_trans ?_ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_right hsize ht.le,
      mul_le_mul_of_nonneg_right hv.le (mul_pos ht ht).le]

end
end ProofGH05
end

section
open Finset
open scoped Classical
namespace ProofGH05
noncomputable section

lemma countBad {c δ ε : ℝ} (hc : 0 < c) (he : 0 < ε) {x y h N : ℕ}
    (hx : 1024 ≤ x) (hn : N ≤ x) (hy : x ≤ y) (hyh : y+h ≤ 2*x)
    (hdev : ∀ n ≥ N, Even n → Bad c δ n → c * Z n / 120 ≤ dev n)
    (hs : (∑ n ∈ (Finset.Ico y (y+h)).filter Even, dev n) <
      (ε*c/480)*h*x/(Real.log x)^2) :
    ((((Finset.Ico y (y+h)).filter Even).filter (Bad c δ)).card:ℝ) ≤ ε*h := by
  let U := (Finset.Ico y (y+h)).filter Even
  let B := U.filter (Bad c δ)
  change (B.card : ℝ) ≤ ε * h
  by_cases hB : B = ∅
  · rw [hB, card_empty, Nat.cast_zero]
    exact mul_nonneg he.le (by positivity)
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  let q := c * x / (480 * (Real.log x)^2)
  have hq : 0 < q := by unfold q; positivity
  have unitBound : ∀ n ∈ B, q ≤ dev n := by
    intro n hnb
    obtain ⟨hnU,hbad⟩ := Finset.mem_filter.mp hnb
    obtain ⟨hi,hev⟩ := Finset.mem_filter.mp hnU
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    have hxn : x ≤ n := hy.trans hi₁
    have hn₁ : (1:ℝ) < n := hx1.trans_le (by exact_mod_cast hxn)
    have hLn := Real.log_pos hn₁
    have hlog : Real.log n ≤ 2*Real.log x := by
      have hn₂ : (n:ℝ) ≤ (x:ℝ)^2 := by
        exact_mod_cast ((hi₂.le.trans hyh).trans (show 2*x ≤ x^2 by nlinarith))
      have hl := Real.log_le_log (zero_lt_one.trans hn₁) hn₂
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      exact hl
    have hZ : (x:ℝ) / (2*Real.log x)^2 ≤ Z n := by
      unfold Z
      exact div_le_div₀ (by positivity) (by exact_mod_cast hxn) (by positivity)
        (pow_le_pow_left₀ hLn.le hlog 2)
    calc
      q = c * ((x:ℝ) / (2 * Real.log x)^2) / 120 := by unfold q; ring
      _ ≤ c * Z n / 120 := by gcongr
      _ ≤ dev n := hdev n (hn.trans hxn) hev hbad
  apply le_of_mul_le_mul_right _ hq
  calc
    (B.card : ℝ) * q = ∑ _n ∈ B, q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, dev n := Finset.sum_le_sum unitBound
    _ ≤ ∑ n ∈ U, dev n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun _ _ _ => abs_nonneg _
    _ ≤ (ε*c/480)*h*x/(Real.log x)^2 := hs.le
    _ = ε*h*q := by unfold q; ring

end
end ProofGH05
end

section
namespace ProofGH05

open Finset
open scoped Classical

/-- The mean bound from FB11 is used only after translating the two
bands. Every exceptional n costs a fixed amount of its error budget. -/
lemma pointwise {n : ℕ} {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hn : 1024 ≤ n)
    (hf : 0 < t n → 0 < m n → ∃ b ∈ range n,
      E n^4 * (min (t n) (m n))^3 ≤ K*(Z n*Δ n)^3*W n b)
    (hb : Bad c ((1/5)^4*(c/20)^3/(2*K)) n) : c*Z n/120 ≤ dev n := by
  obtain ⟨hr,hm,hv,hw⟩ := hb
  by_contra! h
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hn0 : 0 < n := by omega
  have hz : 0 < Z n := by unfold Z; positivity
  obtain ⟨hD,hA⟩ := compare n hn
  have hh := (abs_lt.mp h).2
  have hcZ : 0 < c*Z n := mul_pos hc hz
  have hm' : 0 < m n := by linarith only [hr,hm,hcZ]
  have hsize : 3*m n ≤ 5*t n := by linarith only [hr,hm,hD,hA,hh]
  have ht : 0 < t n := by linarith only [hm',hsize]
  have hmin : c/20*Z n ≤ min (t n) (m n) := by
    apply le_min <;> linarith only [hr,hm,hsize,hcZ]
  have hE := discrepancy hm' ht hsize hv
  obtain ⟨b,hb,hb'⟩ := hf ht hm'
  let A₀ := (1/5:ℝ)^4*(c/20)^3
  have hA₀ : 0 < A₀ := by unfold A₀; positivity
  have hbound : A₀*(Z n)^3 ≤ K*(Z n*Δ n)^3*W n b := by
    refine le_trans ?_ hb'
    unfold A₀
    rw [mul_assoc,← mul_pow]
    gcongr
  have hs : K * (Δ n^3 * W n b) ≤ A₀/2 := by
    have hu : Δ n^3 * W n b ≤ A₀/(2*K) := hw b hb
    have := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hu
    linarith only [this]
  apply (not_lt_of_ge hbound)
  calc
    _ = (K * (Δ n^3 * W n b)) * (Z n)^3 := by ring
    _ < A₀ * (Z n)^3 := mul_lt_mul_of_pos_right (by linarith) (by positivity)

end ProofGH05
end

open ProofGH05

set_option maxHeartbeats 1000000 in
theorem Conjectures.TriangleLogSaving.Gh05 : (open scoped Classical in
∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let h := ⌈(Real.log x)^10⌉₊
∀ y : ℕ, x ≤ y → y+h ≤ 2*x →
let bad := ((Finset.Ico y (y+h)).filter Even).filter fun n : ℕ =>
 let L := Real.log n
 let Z := (n:ℝ)/L^2
 let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
 let R := I.filter fun x => (n-x).Prime ∧ n < x.minFac^3
 let G := R.filter Nat.Prime
 let T := (R \ G).filter fun x => x.minFac^5 ≤ n^2
 let M := ((R \ G) \ T).filter fun x => 4*x.minFac^2 ≤ n
 let r := (R.card:ℝ)
 let m := (M.card:ℝ)
 let S := Finset.Icc 0 n
 let pairs := fun (C D : Finset ℕ) (z : ℕ) => (((C ×ˢ D).filter fun u => u.1 + u.2 = z).card:ℝ)
 let H := pairs T T
 let J := pairs M T
 let d := ∑ z ∈ S, (H z)^2
 let v := ∑ z ∈ S, J z * H z
 let Δ := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)
 let ph := fun (C : Finset ℕ) (b : ℕ) =>
  (∑ x ∈ C, Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (b:ℂ) * (x:ℂ) / (n:ℂ))) / (C.card:ℂ)
 let W := fun b : ℕ => ‖ph T b‖ * ‖ph M b - ph T b‖
 c*Z ≤ r ∧ r ≤ 12*m ∧ (d = 0 ∨ 2*d < v) ∧
 (∀ b ∈ Finset.range n, Δ^3 * W b ≤ δ)
(bad.card:ℝ) ≤ ε*h) := by
  have fb := Conjectures.TriangleLogSaving.Fb11
  classical
  intro c hc
  obtain ⟨K,hK,N,hN⟩ := Conjectures.TriangleLogSaving.Gh03
  let δ := (1/5:ℝ)^4*(c/20)^3/(2*K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hdev : ∀ n ≥ max 1024 N, Even n → Bad c δ n → c * Z n / 120 ≤ dev n := by
    intro n hn heven hb
    obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
    refine pointwise hc hK hn1 ?_ hb
    intro ht hm
    exact (hN n hn2 hn1 heven ht hm).2
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨X,hX,havg⟩ := fb (ε*c/480) (by positivity)
  refine ⟨max X (max 1024 N),?_⟩
  intro x hx hx' h y hy hyh _bad
  obtain ⟨hx1,hx2⟩ := max_le_iff.mp hx
  have hsum : (∑ n ∈ (Finset.Ico y (y+h)).filter Even, dev n) <
      (ε*c/480)*h*x/(Real.log x)^2 := by
    refine lt_of_eq_of_lt ?_ (havg x hx1 y hy hyh)
    apply Finset.sum_congr rfl
    intro n _
    unfold dev
    apply congrArg abs
    apply congrArg₂ (· - ·)
    · apply congrArg (fun set : Finset ℕ => (set.card:ℝ))
      ext q
      simp only [D,RR,Finset.mem_filter]
      simp only [win,rough,Finset.mem_filter]
    · apply congrArg (fun set : Finset ℕ => (set.card:ℝ)/κ)
      ext q
      simp only [A,RR,Finset.mem_filter]
      simp only [win,rough,hit,Finset.mem_filter]
  have cnt := countBad hc he hx' hx2 hy hyh hdev hsum
  have eq : _bad = ((Finset.Ico y (y+h)).filter Even).filter (Bad c δ) := by
    ext n
    simp only [_bad,Finset.mem_filter]
    exact and_congr_right fun _ => Iff.rfl
  rw [eq]
  exact cnt
