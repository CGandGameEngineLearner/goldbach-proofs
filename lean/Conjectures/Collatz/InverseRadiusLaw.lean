import Conjectures.Collatz.InverseEndpointBias
import Conjectures.Collatz.FourthFibreDecay

namespace MX
open FourthLift

theorem toNat {m k v : ℕ} (hm : 0 < m) (h13 : 13*k ≤ m)
    (ha : |(v:ℝ) - m.choose k| ≤ 13*((k:ℝ)/m)*m.choose k) :
    m.choose k * (m - 13*k) ≤ v*m ∧ v*m ≤ m.choose k * (m+13*k) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_right ha hm'.le
  rw [show 13*((k:ℝ)/m)*m.choose k*m = 13*k*m.choose k by field_simp] at h
  have h' : |((v:ℝ) - m.choose k)*m| ≤ 13*k*m.choose k := by
    rw [abs_mul, abs_of_pos hm']
    exact h
  rw [abs_le] at h'
  have H : (m.choose k:ℝ)*(m-13*k:ℕ) ≤ (v:ℝ)*m ∧ (v:ℝ)*m ≤ (m.choose k:ℝ)*(m+13*k:ℕ) := by
    rw [Nat.cast_sub h13]
    push_cast
    constructor <;> linarith only [h'.1,h'.2]
  exact_mod_cast H

private theorem ordDeviation {m k z L : ℕ} (hm : 0 < m) (h : depth k L m)
    (hz : z % 3 ≠ 0) (hk : 2 ≤ k) :
    |((wt k * size (fun _ => True) k m z:ℕ):ℝ) - m.choose k| ≤
      13*((k:ℝ)/m)*m.choose k := by
  have hkm := thick h
  have hfirst := margin h hm hz (show 1 ≤ k by omega) (by decide : 0 < 1)
    le_rfl (by omega) (fun q _ => strong q L)
  rw [charge, Nat.sub_self, E, Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ k),
    show F 0 k m z = (m.choose k:ℤ) from rfl,Int.cast_sub,Int.cast_natCast,
    show tri 1 = 1 by decide, pow_one, pow_one] at hfirst
  have hmiddle := inner h hk hz
  have hlast := lastError (k-2) m z hz (by omega)
  rw [show k-2+1 = k-1 by omega, Nat.sub_add_cancel hk] at hlast
  have he : |((wt k * size (fun _ => True) k m z:ℕ):ℝ) - F (k-1) 1 m z| ≤
      3*(F (k-2) 0 (m-2) z:ℝ) := by
    rw [wt, ite_eq_right (by omega : k ≠ 0), q]
    exact_mod_cast hlast
  have hs := strong (k-2) L (m-2) z (descend h 2) hz (k-2) le_rfl
  rw [Nat.sub_self] at hs
  have hd := decrease hm hkm hk
  have hsmall : 330*((k:ℝ)/m)^2 ≤ 7*((k:ℝ)/m) := by
    have hh := (slim h hm).2
    have hp : 0 ≤ (k:ℝ)/m := by positivity
    nlinarith only [hp, mul_le_mul_of_nonneg_right hh hp]
  have hi := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (m.choose k))
  rw [abs_le] at hfirst hmiddle he ⊢
  constructor <;> linarith only [hfirst,hmiddle,he,hs,hd,hi]

theorem ordBound {m k z L : ℕ} (hm : 0 < m) (h : depth k L m) (hz : z % 3 ≠ 0) :
    m.choose k * (m - 13*k) ≤ wt k * size (fun _=>True) k m z * m ∧
    wt k * size (fun _=>True) k m z * m ≤ m.choose k * (m+13*k) := by
  have h13 : 13*k ≤ m := by
    have hp : 13 ≤ 3^(L+4) :=
      (show 13 ≤ 3^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by have := h.1; omega))
    exact (Nat.mul_le_mul_right k hp).trans h.2.2
  rcases le_or_gt 2 k with hk|hk
  · exact toNat hm h13 (ordDeviation hm h hz hk)
  have H := ordinary m k z hz
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp only [low,top,Nat.choose_zero_right] at H
    rw [le_antisymm H.2 H.1]
    simp
  · rw [Nat.choose_one_right]
    simp only [low,top,Nat.choose_one_right] at H
    constructor
    · rw [Nat.mul_comm m]
      exact Nat.mul_le_mul_right m (by omega)
    · rw [Nat.mul_comm m]
      exact Nat.mul_le_mul_right m (by omega)

end MX


open Finset
namespace FourthLift.Rad
open MX

private theorem padding (a x : ℕ) : R a (2^a*x) = x := by
  induction a with
  | zero => simp [R]
  | succ a ih =>
    rw [pow_succ',mul_assoc,show a+1=1+a by omega,(block _ _ _).1]
    have e (v : ℕ) : R 1 (2*v) = v := by
      change T (2*v) = v
      simp [T]
    rw [e,ih]

theorem padUnit (a y : ℕ) (hy : y % 3 ≠ 0) : 2^a*y % 3 ≠ 0 := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ',mul_assoc]; omega

theorem nearSubset {l n k y u : ℕ} (hn : l ≤ n) (ht : 2^l ≤ u)
    (hl : 3^k < y) (hu : y < 2*3^k) :
    let z := 2^(n-l)*y
    let A := fiber (fun _=>True) k l z
    (A.filter fun x => 2^l*z < 3^k*x + 2^l) ⊆
      ((I n).filter fun x => R n x = y ∧ 2^n*y < 3^k*x+u) := by
  intro z A x hx
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  obtain ⟨_,_,he,hf⟩ := mem.mp ha
  have ez : 2^l*z = 2^n*y := by
    unfold z
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hn]
  have hxy : R n x = y := by
    calc
      _ = R (n-l) (R l x) := by rw [← (block _ _ _).1,Nat.add_sub_of_le hn]
      _ = y := by rw [hf]; exact padding _ _
  have hxe : K n x = k := by
    have hpad (a : ℕ) : K a (2^a*y) = 0 := by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [pow_succ',mul_assoc,show a+1=1+a by omega,(block _ _ _).2]
        have e (v : ℕ) : K 1 (2*v) = 0 ∧ R 1 (2*v) = v := by
          rw [visits,next,show K 0 (2*v)=0 from rfl,show R 0 (2*v)=2*v from rfl]
          simp [T]
        rw [(e _).1,(e _).2,ih]
    calc
      _ = K l x + K (n-l) (R l x) := by rw [← (block _ _ _).2,Nat.add_sub_of_le hn]
      _ = k := by rw [he,hf]; exact Nat.add_eq_left.mpr (hpad _)
  have q := quotient n x
  rw [hxe,hxy] at q
  have h1 := (Nat.le_div_iff_mul_le (by positivity : 0<3^k)).mpr
    (by simpa using hl.le : 1*3^k ≤ y)
  have h2 := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^k)).mpr hu
  rw [q,Nat.le_div_iff_mul_le (by positivity),one_mul] at h1
  rw [q,Nat.div_lt_iff_lt_mul (by positivity)] at h2
  rw [ez] at hr
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,by rw [pow_succ']; exact h2⟩,hxy,by omega⟩

theorem scaledFloor {l k z L : ℕ} (h : depth k L l) (hk : 0 < k) (hz : z % 3 ≠ 0) :
    (1-13*((k:ℝ)/l)) * l.choose k ≤ (q k:ℝ)*size (fun _=>True) k l z := by
  have hl := hk.trans_le (thick h)
  have hi := (ordBound hl h hz).1
  rw [wt,ite_eq_right hk.ne'] at hi
  have h13 : 13*k ≤ l :=
    (Nat.mul_le_mul_right k (show 13 ≤ 3^(L+4) from
      le_trans (by decide : 13 ≤ 3^4) (Nat.pow_le_pow_right (by decide) (by omega)))).trans h.2.2
  have hr : (l.choose k:ℝ)*(l-13*k:ℕ) ≤ q k * (size (fun _=>True) k l z:ℝ) * l := by
    exact_mod_cast hi
  rw [Nat.cast_sub h13] at hr
  push_cast at hr
  have hp : 0 < (l:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm _ (l.choose k:ℝ),sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  rwa [mul_comm _ (l.choose k:ℝ)]

private theorem geoEstimate (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1/6561) (k : ℕ) :
    (∑ j ∈ Icc 1 k, (24*x)^j) ≤ 48*x := by
  have hm : (∑ j ∈ Icc 1 k, (24*x)^j) = 24*x* ∑ j ∈ range k, (24*x)^j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),ih,sum_range_succ,mul_add,pow_succ']
  have he := mul_neg_geom_sum (24*x) k
  have h1 : (0:ℝ) ≤ (24*x)^k := by positivity
  have h2 := mul_le_mul_of_nonneg_right (by linarith only [hh] : 1/2 ≤ 1-24*x)
    (by positivity : (0:ℝ) ≤ ∑ j ∈ range k, (24*x)^j)
  rw [hm]
  have hb : (∑ j ∈ range k, (24*x)^j) ≤ 2 := by linarith only [he,h1,h2]
  linarith only [mul_le_mul_of_nonneg_left hb hx]

end FourthLift.Rad


namespace FourthLift.Rad
open Finset

private theorem visitMono {a b : ℕ} (hab : a ≤ b) (x : ℕ) : K a x ≤ K b x := by
  unfold K
  exact card_le_card (filter_subset_filter _ (range_mono hab))

private theorem thinTail {l k x : ℕ}
    (h : ∀ j ∈ Icc 1 k, K (l-3*j) x ≠ k-j) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → k-j < K (l-3*j) x := by
  intro j hj hk
  induction hk using Nat.decreasingInduction with
  | self =>
    have e := h k (mem_Icc.mpr ⟨hj,le_rfl⟩)
    omega
  | of_succ j hjk ih =>
    have e := h j (mem_Icc.mpr ⟨hj,by omega⟩)
    have hnext := ih (by omega)
    have hle := visitMono (show l-3*(j+1) ≤ l-3*j by omega) x
    omega

-- With r odd steps still to come, reserve 2^(l-2*r) for the accumulated
-- affine remainder. An odd step multiplies this reserve by four.
private theorem reserve {l k x : ℕ} (hl : 3*k ≤ l) (hK : K l x = k)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ k → k-j < K (l-3*j) x)
    (t : ℕ) (ht : t ≤ l) :
    2^t * R t x < 3^(K t x)*x + 2^(l-2*(k-K t x)) := by
  induction t with
  | zero =>
    rw [show K 0 x = 0 from rfl,show R 0 x = x from rfl,pow_zero,pow_zero,one_mul]
    exact Nat.lt_add_of_pos_right (by positivity)
  | succ t ih =>
    have prev := ih (by omega)
    by_cases ho : R t x % 2 = 1
    · have hk : K (t+1) x = K t x + 1 := by rw [visits,ite_eq_left ho]
      have hle := visitMono ht x
      have r : 1 ≤ k-K t x := by omega
      have a := h (k-K t x) r (Nat.sub_le _ _)
      have early : t < l-3*(k-K t x) := by
        by_contra! he
        have := visitMono he x
        omega
      have pw : 2^t ≤ 2^(l-2*(k-K t x)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2*R (t+1) x = 3*R t x+1 := by
        rw [FourthLift.next,T,ite_eq_right (by omega)]
        omega
      have inc : l-2*(k-K (t+1) x) = l-2*(k-K t x)+2 := by omega
      calc
        _ = 3*(2^t*R t x)+2^t := by rw [pow_succ 2 t,mul_assoc,hstep]; ring
        _ < 3*(3^(K t x)*x + 2^(l-2*(k-K t x))) + 2^(l-2*(k-K t x)) := by omega
        _ = _ := by rw [inc,hk,pow_add 2 _ 2,pow_succ 3]; ring
    · have hstep : 2*R (t+1) x = R t x := by
        rw [FourthLift.next,T,ite_eq_left (by omega)]
        omega
      rw [visits,ite_eq_right ho,add_zero,pow_succ 2 t,mul_assoc,hstep]
      exact prev

theorem find_bad {l k x : ℕ} (hl : 3*k ≤ l) (hK : K l x = k)
    (he : 3^k*x + 2^l ≤ 2^l * R l x) :
    ∃ j ∈ Finset.Icc 1 k, K (l-3*j) x = k-j := by
  by_contra! h
  have ht := reserve hl hK (thinTail h) l le_rfl
  rw [hK, Nat.sub_self, mul_zero, Nat.sub_zero] at ht
  exact ht.not_ge he

end FourthLift.Rad


namespace FourthLift.Rad
open MX Finset

private theorem evenPath {n x : ℕ} (h : K n x = 0) : x = 2^n * R n x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [visits] at h
    have he : R n x % 2 = 0 := by split at h <;> omega
    have ho : K n x = 0 := by split at h <;> omega
    rw [pow_succ,mul_assoc,FourthLift.next,T,ite_eq_left he]
    exact (ih ho).trans (congrArg (2^n * ·) (by omega))

private theorem anyOrd {m i L : ℕ} (hm : 0 < m) (h : depth i L m) (w : ℕ) :
    wt i * size (fun _ => True) i m w ≤ 2 * m.choose i := by
  by_cases hu : w % 3 ≠ 0
  · have he := (ordBound hm h hu).2
    have hp : 13 ≤ 3^(L+4) :=
      (show 13 ≤ 3^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by have := h.1; omega))
    have hi := (Nat.mul_le_mul_right i hp).trans h.2.2
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ ≤ m.choose i * (m+13*i) := he
      _ ≤ m.choose i * (2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · by_cases hi : i = 0
    · subst i
      have hs : fiber (fun _ => True) 0 m w ⊆ {2^m * w} := by
        intro x hx
        obtain ⟨_,_,he,hr⟩ := FourthLift.mem.mp hx
        exact mem_singleton.mpr ((evenPath he).trans (by rw [hr]))
      have hb := card_le_card hs
      rw [card_singleton] at hb
      simp only [wt,ite_true,one_mul,size,Nat.choose_zero_right,mul_one]
      omega
    · have hs : fiber (fun _ => True) i m w = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro x hx
        obtain ⟨_,_,he,hr⟩ := FourthLift.mem.mp hx
        have hunit := indiv m x (by omega)
        rw [hr] at hunit
        exact hu hunit
      simp [size,hs]

private theorem weightBound {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    q k ≤ 3^j * wt (k-j) := by
  by_cases h : k = j
  · subst j
    rw [Nat.sub_self,wt,ite_eq_left rfl,mul_one,q]
    calc
      _ ≤ 3 * 3^(k-1) := Nat.mul_le_mul_right _ (by decide)
      _ = 3^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
  · rw [wt,ite_eq_right (by omega : k-j ≠ 0),q,q,mul_left_comm,← pow_add,
        show j+(k-j-1) = k-1 by omega]

private theorem sparseCount {m h k z j L : ℕ} (hm : 0 < m) (hl : depth (k-j) L m)
    (hj : j ≤ k) :
    let E := (fiber (fun _ => True) k (m+h) z).filter fun x => K m x = k-j
    wt (k-j) * E.card ≤ 2^h * (2 * m.choose (k-j)) := by
  intro E
  let f := fun x => R m x % 2^h
  have hf : ∀ x ∈ E, f x ∈ range (2^h) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have H : E.card = ∑ d ∈ range (2^h), (E.filter fun x => f x = d).card := by
    simpa using (sum_fiberwise_of_maps_to (g := f) hf (fun _ => (1:ℕ))).symm
  rw [H,mul_sum]
  calc
    _ ≤ ∑ _d ∈ range (2^h), 2 * m.choose (k-j) := by
      apply sum_le_sum
      intro d _
      let w := d + 2^h * (z / 3^j)
      have hs : (E.filter fun x => f x = d) ⊆ fiber (fun _ => True) (k-j) m w := by
        intro x hx
        obtain ⟨hE,hf'⟩ := mem_filter.mp hx
        obtain ⟨hx',hi⟩ := mem_filter.mp hE
        obtain ⟨hp,_,hk,hr⟩ := FourthLift.mem.mp hx'
        rw [(block m h x).1] at hr
        rw [(block m h x).2,hi] at hk
        have ho : K h (R m x) = j := by omega
        refine FourthLift.mem.mpr ⟨hp,trivial,hi,?_⟩
        change R m x % 2^h = d at hf'
        have hq := quotient h (R m x)
        rw [ho,hr] at hq
        exact (Nat.mod_add_div (R m x) (2^h)).symm.trans (by rw [hf',← hq])
      exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (anyOrd hm hl w)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem sparse {l k z j L : ℕ} (hl : depth k L l) (hk : 0 < k)
    (hj : j ∈ Icc 1 k) (_hz : z % 3 ≠ 0) :
    let A := fiber (fun _ => True) k l z
    (q k:ℝ) * ((A.filter fun x => K (l-3*j) x=k-j).card:ℝ) ≤
      2 * (24*((k:ℝ)/l))^j * l.choose k := by
  intro A
  obtain ⟨hjp,hjk⟩ := mem_Icc.mp hj
  have hp : 4 ≤ 3^(L+4) :=
    (show 4 ≤ 3^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := (Nat.mul_le_mul_right k hp).trans hl.2.2
  have hm : 0 < l-3*j := by omega
  have hd : depth (k-j) L (l-3*j) := by
    refine ⟨hl.1,(Nat.sub_le k j).trans hl.2.1,?_⟩
    rw [Nat.mul_sub]
    have := hl.2.2
    have := Nat.mul_le_mul_right j hp
    omega
  have hc := sparseCount (z:=z) (h:=3*j) hm hd hjk
  rw [Nat.sub_add_cancel (by omega : 3*j ≤ l)] at hc
  let E := A.filter fun x => K (l-3*j) x = k-j
  have ht : q k * E.card ≤ 2 * 24^j * (l-j).choose (k-j) := by
    calc
      _ ≤ 3^j * wt (k-j) * E.card := Nat.mul_le_mul_right _ (weightBound hk hjk)
      _ = 3^j * (wt (k-j) * E.card) := Nat.mul_assoc _ _ _
      _ ≤ 3^j * (2^(3*j) * (2 * (l-3*j).choose (k-j))) := Nat.mul_le_mul_left _ hc
      _ ≤ 3^j * (2^(3*j) * (2 * (l-j).choose (k-j))) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact Nat.choose_le_choose (k-j) (by omega)
      _ = _ := by rw [pow_mul,show (24:ℕ) = 3 * 2^3 by decide,mul_pow]; ring
  have hr : (q k:ℝ) * E.card ≤ 2 * (24:ℝ)^j * (l-j).choose (k-j) := by exact_mod_cast ht
  refine hr.trans ?_
  have hg := decrease (by omega : 0 < l) (thick hl) hjk
  rw [mul_pow (24:ℝ), ← mul_assoc, mul_assoc (2*(24:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end FourthLift.Rad


namespace FourthLift.Rad
open Finset MX

theorem bandK {n k x y : ℕ} (hx : x ∈ I n) (he : R n x = y)
    (hl : 3^k < y) (hu : y < 2*3^k) : K n x = k := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  rw [pow_succ'] at hb
  have hm : 1 ≤ x / 2^n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using ha)
  have hn : x / 2^n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hb
  rw [← quotient, he] at hm hn
  have h₁ := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^(K n x))).mp hm
  have h₂ := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^(K n x))).mp hn
  rcases lt_trichotomy (K n x) k with h|h|h
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh
    omega
  · exact h
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh
    omega

private theorem oddGain {n x : ℕ} (h : R n x % 2 = 1) :
    2^(n+1) * R (n+1) x = 3*(2^n * R n x) + 2^n ∧ K (n+1) x = K n x + 1 := by
  rw [next, visits, ite_eq_left h, T, ite_eq_right (by omega : R n x % 2 ≠ 0),
    pow_succ, mul_assoc, show 2*((3*R n x+1)/2) = 3*R n x+1 by omega]
  exact ⟨by ring,rfl⟩

private theorem evenGain {n x : ℕ} (h : R n x % 2 ≠ 1) :
    2*R (n+1) x = R n x ∧ K (n+1) x = K n x := by
  rw [next, visits, ite_eq_right h, T, ite_eq_left (by omega : R n x % 2 = 0)]
  omega

theorem scaledLower (n x : ℕ) : 3^(K n x)*x ≤ 2^n * R n x := by
  induction n with
  | zero => rw [show K 0 x = 0 from rfl,show R 0 x = x from rfl,pow_zero,pow_zero]
  | succ n ih =>
    by_cases h : R n x % 2 = 1
    · obtain ⟨e,f⟩ := oddGain h
      rw [e,f,pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 3 ih).trans (Nat.le_add_right _ _)
    · obtain ⟨e,f⟩ := evenGain h
      rwa [f,pow_succ,mul_assoc,e]

private theorem strip {t n x : ℕ} (ht : t ≤ n)
    (he : 2^n*R n x < 3^(K n x)*x + 2^t) :
    K t x = K n x ∧ R t x = 2^(n-t)*R n x := by
  induction n,ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : R n x % 2 ≠ 1 := by
      intro h
      obtain ⟨a,b⟩ := oddGain h
      rw [a,b,pow_succ',mul_assoc] at he
      have := scaledLower n x
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    obtain ⟨a,b⟩ := evenGain h
    rw [b,pow_succ,mul_assoc,a] at he
    rw [b,show n+1-t = n-t+1 by omega,pow_succ,mul_assoc,a]
    exact ih he

private theorem moveTop {l w k v : ℕ} (hk : 0 < k) (h2 : 2*k ≤ l)
    (hw : l ≤ w) (hwl : w ≤ l+1) (ha : v*w ≤ w.choose k * (w+13*k)) :
    v*l ≤ l.choose k * (l+120*k) := by
  have hu : v*(l+1-k) ≤ l.choose k * (l+1+13*k) := by
    rcases (show w = l ∨ w = l+1 by omega) with e|e
    · subst w
      exact (Nat.mul_le_mul_left _ (show l+1-k ≤ l by omega)).trans
        (ha.trans (Nat.mul_le_mul_left _ (by omega)))
    · subst w
      apply Nat.le_of_mul_le_mul_right _ (show 0 < l+1 by omega)
      calc
        _ = v*(l+1)*(l+1-k) := by ring
        _ ≤ (l+1).choose k*(l+1+13*k)*(l+1-k) := Nat.mul_le_mul_right _ ha
        _ = (l+1).choose k*(l+1-k)*(l+1+13*k) := by ring
        _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring
  have H : (l+1+13*k)*l ≤ (l+120*k)*(l+1-k) := by
    have h := Nat.sub_add_cancel (show k ≤ l+1 by omega)
    nlinarith only [Nat.mul_le_mul_left k h2,congrArg ((l+120*k) * ·) h,Nat.zero_le k]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < l+1-k by omega)
  calc
    _ = v*(l+1-k)*l := by ring
    _ ≤ l.choose k * (l+1+13*k)*l := Nat.mul_le_mul_right _ hu
    _ ≤ _ := by rw [mul_assoc, mul_assoc (l.choose k)]; exact Nat.mul_le_mul_left _ H

theorem radiusUp {n m k y H L : ℕ} (hk : 0 < k) (hp : 0 < H) (hm : m ≤ n)
    (h : depth k L m) (hy : y % 3 ≠ 0) (hl : 3^k < y) (hu : y < 2*3^k) :
    let l := min n (m+Nat.log 2 H)
    let U := ((I n).filter fun x => R n x = y ∧ 2^n*y < 3^k*x+2^m*H).card
    (q k:ℝ)*U ≤ (1+120*((k:ℝ)/l))*l.choose k := by
  let l := min n (m+Nat.log 2 H)
  let w := min n (l+1)
  let A := (I n).filter fun x => R n x = y ∧ 2^n*y < 3^k*x+2^m*H
  have hml : m ≤ l := by unfold l; omega
  have hlw : l ≤ w := by unfold w l; omega
  have h2 : 2*k ≤ l :=
    (Nat.mul_le_mul_right k (show 2 ≤ 3^(L+4) from
      (show 2 ≤ 3^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))).trans
      (h.2.2.trans hml)
  have hs : A ⊆ fiber (fun _ => True) k w (2^(n-w)*y) := by
    intro x hx
    obtain ⟨hx,he,ha⟩ := mem_filter.mp hx
    have hxk := bandK hx he hl hu
    have xp : 0 < x := (show 0 < 2^n by positivity).trans_le (mem_Ico.mp hx).1
    refine mem.mpr ⟨xp,trivial,?_⟩
    by_cases hw : w = n
    · simpa [hw,he] using hxk
    have e : w = m + (Nat.log 2 H+1) := by unfold w l at *; omega
    have hb : 2^m*H ≤ 2^w := by
      rw [e,pow_add]
      exact Nat.mul_le_mul_left _
        ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp.ne').mp (Nat.lt_succ_self _)).le
    have ha' : 2^n*R n x < 3^(K n x)*x + 2^w := by rw [hxk,he]; omega
    obtain ⟨i,j⟩ := strip (min_le_left n (l+1)) ha'
    exact ⟨i.trans hxk,by rw [show R w x = _ from j,he]⟩
  have hd : depth k L w := ⟨h.1,h.2.1,h.2.2.trans (hml.trans hlw)⟩
  have hb := (ordBound (by omega : 0 < w) hd (pow_unit (n-w) y hy)).2
  rw [wt,ite_eq_right hk.ne'] at hb
  have hh := moveTop hk h2 hlw (min_le_right n (l+1))
    ((Nat.mul_le_mul_right w (Nat.mul_le_mul_left (q k) (card_le_card hs))).trans hb)
  have he : (q k:ℝ)*A.card*l ≤ (l.choose k:ℝ)*(l+120*k) := by exact_mod_cast hh
  have hpos : 0 < (l:ℝ) := Nat.cast_pos.mpr (by omega)
  change (q k:ℝ)*A.card ≤ (1+120*((k:ℝ)/l))*l.choose k
  apply le_of_mul_le_mul_right _ hpos
  exact he.trans_eq (by field_simp)

end FourthLift.Rad



namespace FourthLift.Rad
open MX Finset

theorem radiusLow {n m k y H L : ℕ} (hk : 0 < k) (hp : 0 < H) (hm : m ≤ n)
    (h : depth k L m) (hy : y % 3 ≠ 0) (hl : 3^k < y) (hu : y < 2*3^k) :
    let l := min n (m+Nat.log 2 H)
    let U := ((I n).filter fun x => R n x = y ∧ 2^n*y < 3^k*x+2^m*H).card
    (1-120*((k:ℝ)/l))*l.choose k ≤ (q k:ℝ)*U := by
  intro l U
  have hml : m ≤ l := le_min hm (Nat.le_add_right _ _)
  have hln : l ≤ n := min_le_left _ _
  have hl' : depth k L l := ⟨h.1,h.2.1,h.2.2.trans hml⟩
  have hl3 : 3*k ≤ l := (Nat.mul_le_mul_right k
    (le_trans (by decide : 3 ≤ 3^1) (Nat.pow_le_pow_right (by decide) (by omega : 1≤L+4)))).trans hl'.2.2
  have ht : 2^l ≤ 2^m*H := by
    calc
      _ ≤ 2^(m+Nat.log 2 H) := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')
  let z := 2^(n-l)*y
  let A := fiber (fun _=>True) k l z
  let B := A.filter fun x => 2^l*z < 3^k*x+2^l
  let E := fun j => A.filter fun x => K (l-3*j) x = k-j
  have hz : z % 3 ≠ 0 := padUnit _ _ hy
  have hsub : A ⊆ B ∪ (Icc 1 k).biUnion E := by
    intro x hx
    apply mem_union.mpr
    by_cases hsmall : 2^l*z < 3^k*x + 2^l
    · exact Or.inl (mem_filter.mpr ⟨hx,hsmall⟩)
    obtain ⟨_,_,hK,he⟩ := mem.mp hx
    obtain ⟨j,hj,ha⟩ := find_bad hl3 hK (by rw [he]; exact le_of_not_gt hsmall)
    exact Or.inr (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,ha⟩⟩)
  have hcard : A.card ≤ U + ∑ j ∈ Icc 1 k, (E j).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_le_card (nearSubset hln ht hl hu)) card_biUnion_le))
  let r := (k:ℝ)/l
  have he : (q k:ℝ) * (∑ j ∈ Icc 1 k, ((E j).card:ℝ)) ≤ 96*r*l.choose k := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ Icc 1 k, 2 * (24*r)^j * l.choose k :=
        sum_le_sum fun j hj => sparse hl' hk hj hz
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hg := geoEstimate r (by unfold r; positivity) (slim hl' (by omega)).2 k
        linarith
  have ht' : (A.card:ℝ) ≤ U + ∑ j ∈ Icc 1 k, ((E j).card:ℝ) := by exact_mod_cast hcard
  have hlo : (1-13*r) * l.choose k ≤ (q k:ℝ)*A.card := scaledFloor hl' hk hz
  change (1-120*r) * l.choose k ≤ _
  have hr : (0:ℝ) ≤ r * l.choose k := by unfold r; positivity
  linarith only [hlo,hr,he,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) (q k))]

end FourthLift.Rad

open FourthLift FourthLift.Rad MX
theorem Conjectures.Collatz.InverseRadiusLaw : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n m k y H L : ℕ, 0 < k → 0 < H → m ≤ n → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 H); let U := ((I n).filter (fun x => Tn n x = y ∧ 2 ^ n * y < 3 ^ k * x + 2 ^ m * H)).card; |((q k * U : ℕ) : ℝ) / (Nat.choose l k : ℝ) - 1| ≤ 120 * (k : ℝ) / (l : ℝ))) := by
  classical
  dsimp only
  intro n m k y H L hk hp hm hl hK hd hy hu h3
  have h : depth k L m := ⟨hl,hK,hd⟩
  let l := min n (m+Nat.log 2 H)
  have hkl : k ≤ l := (thick h).trans (le_min hm (Nat.le_add_right _ _))
  have hc : 0 < (l.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkl
  have ha := radiusLow hk hp hm h h3 hy hu
  have hb := radiusUp hk hp hm h h3 hy hu
  dsimp only at ha hb
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hc,div_le_iff₀ hc,
      Nat.cast_mul, mul_div_assoc, neg_add_eq_sub,add_comm _ (1:ℝ)]
  exact ⟨ha,hb⟩
