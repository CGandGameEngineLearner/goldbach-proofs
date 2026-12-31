import Mathlib
import Conjectures.TriangleLogSaving.Dc03
import Conjectures.TriangleLogSaving.Dc05.Mass
import Conjectures.TriangleLogSaving.Dc05.Exceptional
import Conjectures.TriangleLogSaving.Dc05.Prime

namespace DRoad

open Filter Finset

private lemma dr_tel {N : ℕ} (hN : 2 ≤ N) :
    (∏ p ∈ Icc 3 N, (1 - 1 / ((p : ℝ) - 1)^2)) =
      (N : ℝ) / (2 * ((N : ℝ) - 1)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt]
  | succ N hN ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    push_cast
    have h2 : 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have h0 : 0 < (N : ℝ) := by linarith
    have h1 : 0 < (N : ℝ) - 1 := by linarith
    rw [add_sub_cancel_right]
    field_simp
    ring

theorem sg (N : ℕ) :
    (1:ℝ) ≤ 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
      (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1) := by
  by_cases hN : 2 ≤ N
  · have h2 : 2 ≤ (N : ℝ) := by exact_mod_cast hN
    rw [prod_filter]
    have hbase (p : ℕ) (hp : p ∈ Icc 3 N) : (3 : ℝ) ≤ p := by
      exact_mod_cast (mem_Icc.mp hp).1
    have hn (p : ℕ) (hp : p ∈ Icc 3 N) : 0 ≤ 1 - 1 / ((p : ℝ) - 1)^2 := by
      have hh := hbase p hp
      have hh' : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < ((p : ℝ) - 1)^2)).mpr hh')
    calc
      _ ≤ 2 * (∏ p ∈ Icc 3 N, (1 - 1/((p : ℝ)-1)^2)) := by
        rw [dr_tel hN, ← mul_div_assoc, le_div_iff₀ (by linarith)]
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine prod_le_prod₀ hn ?_
        intro p hp
        split
        · apply le_mul_of_one_le_right (hn p hp)
          split
          · have hh := hbase p hp
            rw [le_div_iff₀ (by linarith)]
            linarith
          · exact le_rfl
        · exact sub_le_self _ (by positivity)
  · rw [Icc_eq_empty_of_lt (show N < 3 by omega)]
    norm_num

end DRoad

namespace Arch
noncomputable section
open Finset
open scoped Classical

def r (i : ℕ) : ℝ := if i % 2=0 then 2/3 else 4/3
def ω (i : ℕ) : ℝ := if i % 2=0 then 1 else 1/2
def cost (K T i u v : ℕ) : ℝ :=
  max 0 (r i + 1/2 - (u:ℝ)/T + ((K:ℝ)+i)/T - ((K:ℝ)+i)*((v:ℝ)-u)/T)

def d0 (K N : ℕ) := Real.sqrt ((2:ℝ)^(K-1)*((N/2:ℕ):ℝ))
def v0 (K N : ℕ) := ((N/2:ℕ):ℝ)/d0 K N
def posn (K N i : ℕ) (s : ℝ) : ℝ :=
  if i % 2=0 then d0 K N/2^(i/2)*Real.exp (s*Real.log 2)
  else 2^(i/2)*v0 K N*Real.exp (-(s*Real.log 2))

def edge (N p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ N < p^3 ∧ N < q^3 ∧ N ≤ 4*(p*q) ∧ 2*(p*q) < N ∧ (N-p*q).Prime

def I (N : ℕ) := (Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
def rows (N : ℕ) := (I N).filter fun x => (N-x).Prime ∧ N < x.minFac^3
def F (N : ℕ) := (rows N).filter fun x => ¬∃ r : ℕ, r^2 = x
def D (N K : ℕ) := (2^(K-1)*(N/2)-1).sqrt + 1
def G (S : Finset ℕ) := (S.filter Nat.Prime).card
def same (N K : ℕ) (S T : Finset ℕ) := ∀ d ∈ Icc 1 (D N K),
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
def hit (N K t : ℕ) := ∃ S T : Finset ℕ, S ⊆ F N ∧ T ⊆ F N ∧ Disjoint S T ∧
  same N K S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card

def idx (t K : ℕ) := (range t ×ˢ (univ : Finset Bool)) ×ˢ range K
def toll (K i : ℕ) (s t : ℝ) := r i + 1/2 - s - ((K:ℝ)+i+1)*(t-s)

def hasPaths (N K t : ℕ) : Prop :=
  ∃ (p : ℕ × Bool → ℕ → ℕ) (s : ℕ × Bool → ℕ → ℝ),
    Set.InjOn (fun z : (ℕ × Bool) × ℕ => p z.1 z.2 * p z.1 (z.2+1)) (↑(idx t K)) ∧
    (∀ z ∈ idx t K,
      let j := z.1
      let i := z.2
      edge N (p j i) (p j (i+1)) ∧
      0 ≤ s j i ∧ s j i ≤ s j (i+1) ∧ s j (i+1) ≤ 1 ∧
      (p j i:ℝ) = posn K N i (s j i) ∧ (p j (i+1):ℝ) = posn K N (i+1) (s j (i+1))) ∧
    ((K:ℝ)-1)*t ≤ ∑ z ∈ idx t K, toll K z.2 (s z.1 z.2) (s z.1 (z.2+1))

def occupies (K N T i u v p q : ℕ) : Prop :=
  edge N p q ∧ ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧
    (p:ℝ) = posn K N i s ∧ (q:ℝ) = posn K N (i+1) t ∧ ⌊s*T⌋₊ = u ∧ ⌊t*T⌋₊ = v
end
end Arch

namespace Arch
noncomputable section
open Finset
open scoped Classical

def Paths : Prop := (open scoped Classical in
∀ N D K : ℕ, 1 ≤ K → 1024 ≤ N → Even N →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
(2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
∀ (S T : Finset ℕ) (t : ℕ), S ⊆ F → T ⊆ F → Disjoint S T → same S T →
 0 < t → G S = t → G T = 0 → S.card = (K+1)*t → T.card = S.card →
let d := Real.sqrt ((2:ℝ)^(K-1)*X)
let V : ℝ := (X:ℝ)/d
∃ v : ℕ → ℕ → ℕ,
 let e := fun j i => v j i * v j (i+1)
 let h := fun j (i : ℕ) => if i % 2=0 then Real.log (2^(i/2)*(v j i:ℝ)/d)
                          else Real.log (2^(i/2)*V/v j i)
 (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
   (∀ i ≤ 2*K+1, (v j i).Prime ∧ h j i ∈ Set.Icc 0 (Real.log 2)) ∧
   (∀ i ∈ Finset.Icc 1 (2*K), v j i ≤ D) ∧
   ∀ i < 2*K+1, h j i ≤ h j (i+1) ∧ e j i ∈ (if i % 2=0 then T else S)) ∧
 let U := (Finset.range t) ×ˢ (Finset.range (2*K+1))
 Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) (↑U : Set (ℕ × ℕ)) ∧
 U.image (fun z => e z.1 z.2) = T ∪ S.filter (fun x => ¬x.Prime))

private def pathVertex (v : ℕ → ℕ → ℕ) (K : ℕ) (b : ℕ × Bool) (i : ℕ) : ℕ :=
  if b.2 then v b.1 i else v b.1 (2*K+1-i)

private def pathEdge (K : ℕ) (z : (ℕ × Bool) × ℕ) : ℕ × ℕ :=
  (z.1.1, if z.1.2 then z.2 else 2*K-z.2)

private theorem pathEdge_val (v : ℕ → ℕ → ℕ) {K j i : ℕ} (b : Bool) (hi : i < K) :
    pathVertex v K (j,b) i * pathVertex v K (j,b) (i+1) =
      v j (pathEdge K ((j,b), i)).2 * v j ((pathEdge K ((j,b), i)).2 + 1) := by
  cases b
  · simp only [pathVertex,pathEdge, Bool.false_eq_true, ↓reduceIte,
      show 2*K+1-i = 2*K-i+1 by omega, show 2*K+1-(i+1) = 2*K-i by omega]
    exact Nat.mul_comm _ _
  · rfl

private theorem pathEdge_mem {t K : ℕ} {z : (ℕ × Bool) × ℕ} (hz : z ∈ idx t K) :
    pathEdge K z ∈ (range t) ×ˢ (range (2*K+1)) := by
  simp only [idx, mem_product, mem_range] at hz
  simp only [pathEdge, mem_product, mem_range]
  split <;> omega

private theorem pathInj {t K : ℕ} {v : ℕ → ℕ → ℕ}
    (hin : Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1))
      (↑((range t) ×ˢ (range (2*K+1))) : Set (ℕ × ℕ))) :
    Set.InjOn (fun z : (ℕ × Bool) × ℕ =>
      pathVertex v K z.1 z.2 * pathVertex v K z.1 (z.2+1)) (↑(idx t K)) := by
  rintro ⟨⟨j,b⟩,i⟩ hz ⟨⟨j',b'⟩,i'⟩ hz' he
  have hi : i < K := mem_range.mp (mem_product.mp (show ((j,b),i) ∈ idx t K from hz)).2
  have hi' : i' < K := mem_range.mp (mem_product.mp (show ((j',b'),i') ∈ idx t K from hz')).2
  simp only at he
  rw [pathEdge_val v b hi, pathEdge_val v b' hi'] at he
  have h := hin (pathEdge_mem hz) (pathEdge_mem hz') he
  cases b <;> cases b' <;> simp [pathEdge] at h ⊢ <;> omega

private theorem pathReverse {X K i p : ℕ} (hi : i ≤ 2*K+1) (hx : 0 < X)
    (hk : 1 ≤ K) (hp : 0 < p) :
    let d := Real.sqrt ((2:ℝ)^(K-1)*X)
    let V : ℝ := (X:ℝ)/d
    let h := fun i : ℕ => if i % 2=0 then Real.log (2^(i/2)*(p:ℝ)/d)
                            else Real.log (2^(i/2)*V/p)
    h i = Real.log 2 - h (2*K+1-i) := by
  intro d V h
  have hd : 0 < d := by unfold d; positivity
  have hv : 0 < V := by unfold V; positivity
  have hs : d^2 = (2:ℝ)^(K-1)*X := Real.sq_sqrt (by positivity)
  have hpow : (2:ℝ)^K = 2*2^(K-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have aux (m n : ℕ) (h : m+n=K) :
      Real.log (2^m*(p:ℝ)/d) + Real.log (2^n*V/p) = Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    calc
      _ = (2:ℝ)^(m+n)*X/d^2 := by
        unfold V
        rw [pow_add]
        field_simp
      _ = _ := by
        rw [h,hpow,hs]
        field_simp
  unfold h
  rw [eq_sub_iff_add_eq]
  by_cases he : i % 2=0
  · rw [ite_eq_left he, ite_eq_right (show (2*K+1-i) % 2≠0 by omega)]
    exact aux _ _ (by omega)
  · rw [ite_eq_right he, ite_eq_left (show (2*K+1-i) % 2=0 by omega), add_comm]
    exact aux _ _ (by omega)

private def localLog (K N i p : ℕ) : ℝ :=
  if i % 2=0 then Real.log (2^(i/2)*(p:ℝ)/d0 K N)
  else Real.log (2^(i/2)*v0 K N/p)

private theorem localLog_posn {K N i p : ℕ} (hx : 0 < N/2) (hp : 0 < p) :
    (p:ℝ) = posn K N i (localLog K N i p / Real.log 2) := by
  have hd : 0 < d0 K N := by unfold d0; positivity
  have hv : 0 < v0 K N := by unfold v0; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold localLog posn
  rw [div_mul_cancel₀ _ hl.ne']
  split
  · rw [Real.exp_log (by positivity)]
    field_simp
  · rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp

private theorem pathEdge_good {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p*q ∈ F N) : edge N p q := by
  have hr : p*q ∈ rows N := by
    let _dec (x : ℕ) : Decidable (∃ y : ℕ, y ^ 2 = x) := Classical.propDecidable _
    unfold F at h
    exact (mem_filter.mp h).1
  obtain ⟨hi,hr',hf⟩ := mem_filter.mp hr
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
  have hfp : (p*q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  have hfq : (p*q).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left _ _)
  exact ⟨hp,hq,hf.trans_le (Nat.pow_le_pow_left hfp _),
    hf.trans_le (Nat.pow_le_pow_left hfq _),hl,hu,hr'⟩

private theorem pathTollBase (K : ℕ) :
    (∑ i ∈ range K, (r i + (1/2:ℝ))) =
      (K:ℝ)*3/2 - (if K % 2=0 then 0 else 1/3) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    unfold r
    push_cast
    by_cases he : K % 2=0
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (show (K+1) % 2≠0 by omega)]
      ring
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_left (show (K+1) % 2=0 by omega)]
      ring

private theorem pathToll (K : ℕ) (s : ℕ → ℝ) :
    (∑ i ∈ range K, toll K i (s i) (s (i+1))) =
      (K:ℝ)*3/2 - (if K % 2=0 then 0 else 1/3) + (K:ℝ)*s 0 - 2*K*s K := by
  let f := fun i : ℕ => ((K:ℝ)+i)*s i
  have h (i : ℕ) : toll K i (s i) (s (i+1)) =
      (r i + 1/2) + (f i - f (i+1)) := by
    unfold toll f
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib, pathTollBase, sum_range_sub']
  unfold f
  push_cast
  ring

private theorem pathTollSum {K t : ℕ} {s : ℕ × Bool → ℕ → ℝ}
    (h0 : ∀ j < t, ∀ b : Bool, 0 ≤ s (j,b) 0)
    (hend : ∀ j < t, s (j,false) K + s (j,true) K ≤ 1) :
    ((K:ℝ)-1)*t ≤ ∑ z ∈ idx t K, toll K z.2 (s z.1 z.2) (s z.1 (z.2+1)) := by
  rw [idx,sum_product,sum_product]
  calc
    _ = ∑ _ ∈ range t, ((K:ℝ) - 1) := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [Fintype.sum_bool]
      simp only [pathToll]
      have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (h0 j hj' true)
      have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (h0 j hj' false)
      have h3 := mul_le_mul_of_nonneg_left (hend j hj') (Nat.cast_nonneg (α:=ℝ) K)
      split <;> linarith

theorem paths (dc : Paths) (K N t : ℕ) (hk : 100000 ≤ K) (hn : 1024 ≤ N) (he : Even N)
    (hd : 2*D N K < N/2 ∧ 2^(K-1)*(N/2) ≤ (D N K)^2 ∧ (D N K)^2 < 2^K*(N/2))
    (ht : hit N K t) : hasPaths N K t := by
  obtain ⟨S,T,hs,ht',hdis,hsame,ht0,hgs,hgt,hcs,hct⟩ := ht
  have hk1 : 1 ≤ K := by omega
  have hx : 0 < N/2 := by omega
  obtain ⟨v,hv,hin,_⟩ := dc N (D N K) K hk1 hn he hd S T t hs ht' hdis hsame ht0 hgs hgt hcs hct
  let p := pathVertex v K
  let s := fun (b : ℕ × Bool) (i : ℕ) => localLog K N i (p b i) / Real.log 2
  let h := fun j i : ℕ => localLog K N i (v j i)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvp (j : ℕ) (hj : j < t) (i : ℕ) (hi : i ≤ 2*K+1) :
      (v j i).Prime ∧ h j i ∈ Set.Icc 0 (Real.log 2) := (hv j hj).2.2.1 i hi
  have hvm (j : ℕ) (hj : j < t) (i : ℕ) (hi : i < 2*K+1) :
      h j i ≤ h j (i+1) ∧ v j i * v j (i+1) ∈ F N := by
    obtain ⟨hm,hm'⟩ := (hv j hj).2.2.2.2 i hi
    refine ⟨hm,?_⟩
    split at hm'
    · exact ht' hm'
    · exact hs hm'
  have prime (j : ℕ) (hj : j < t) (b : Bool) (i : ℕ) (hi : i ≤ K) :
      (p (j,b) i).Prime := by
    cases b
    · exact (hvp j hj (2*K+1-i) (by omega)).1
    · exact (hvp j hj i (by omega)).1
  have rev (j : ℕ) (hj : j < t) (i : ℕ) (hi : i ≤ K) :
      s (j,false) i = (Real.log 2 - h j (2*K+1-i)) / Real.log 2 := by
    apply congrArg (fun y => y / Real.log 2)
    exact pathReverse (show i ≤ 2*K+1 by omega) hx hk1 (hvp j hj (2*K+1-i) (by omega)).1.pos
  have bounds (j : ℕ) (hj : j < t) (b : Bool) (i : ℕ) (hi : i ≤ K) :
      0 ≤ s (j,b) i ∧ s (j,b) i ≤ 1 := by
    cases b
    · rw [rev j hj i hi]
      have hh := (hvp j hj (2*K+1-i) (by omega)).2
      exact ⟨div_nonneg (sub_nonneg.mpr hh.2) hl.le, (div_le_one hl).2 (sub_le_self _ hh.1)⟩
    · have hh := (hvp j hj i (by omega)).2
      exact ⟨div_nonneg hh.1 hl.le,(div_le_one hl).2 hh.2⟩
  have mono (j : ℕ) (hj : j < t) (b : Bool) (i : ℕ) (hi : i < K) :
      s (j,b) i ≤ s (j,b) (i+1) := by
    cases b
    · rw [rev j hj i hi.le, rev j hj (i+1) hi, show 2*K+1-i = 2*K-i+1 by omega,
        show 2*K+1-(i+1) = 2*K-i by omega]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (hvm j hj (2*K-i) (by omega)).1 _) hl.le
    · exact div_le_div_of_nonneg_right (hvm j hj i (by omega)).1 hl.le
  refine ⟨p,s,pathInj hin,?_,?_⟩
  · rintro ⟨⟨j,b⟩,i⟩ hz
    have hz' := pathEdge_mem hz
    simp only [idx, mem_product, mem_range] at hz hz'
    have hj := hz.1.1
    have hi := hz.2
    have hp := prime j hj b i hi.le
    have hq := prime j hj b (i+1) hi
    refine ⟨pathEdge_good hp hq ?_,(bounds j hj b i hi.le).1,mono j hj b i hi,
      (bounds j hj b (i+1) hi).2,localLog_posn hx hp.pos,localLog_posn hx hq.pos⟩
    unfold p
    rw [pathEdge_val v b hi]
    exact (hvm j hj _ hz'.2).2
  · refine pathTollSum (fun j hj b => (bounds j hj b 0 (Nat.zero_le _)).1) ?_
    intro j hj
    rw [rev j hj K le_rfl, show 2*K+1-K = K+1 by omega]
    change (Real.log 2 - h j (K+1)) / Real.log 2 + h j K / Real.log 2 ≤ 1
    rw [← add_div,div_le_one hl]
    linarith [(hvm j hj K (by omega)).1]

end
end Arch

namespace Arch
open Finset
noncomputable section

private lemma triangleStep (x d : ℝ) (hd : 0 ≤ d) :
    2*d*max 0 x ≤ (max 0 (x+d))^2 - (max 0 x)^2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact sq_nonneg _
  · rw [max_eq_right h, max_eq_right (add_nonneg h hd)]
    nlinarith [sq_nonneg d]

private lemma triangle {u T : ℕ} (hu : u ≤ T) (A d : ℝ) (ha : 0 ≤ A) (hd : 0 < d) :
    (∑ v ∈ Icc u T, max 0 (A+d-d*((v:ℝ)-u))) ≤ (A+2*d)^2/(2*d) := by
  let P := fun v : ℕ => -(max 0 (A+2*d-d*((v:ℝ)-u)))^2
  have ei : Icc u T = Ico u (T+1) := by ext v; simp
  rw [ei, le_div_iff₀ (by positivity : (0:ℝ) < 2*d), mul_comm, mul_sum]
  calc
    _ ≤ ∑ v ∈ Ico u (T+1), (P (v+1) - P v) := by
      apply sum_le_sum
      intro v _
      unfold P
      push_cast
      rw [neg_sub_neg, show A+2*d-d*((v:ℝ)+1-u) = A+d-d*((v:ℝ)-u) by ring,
        show A+2*d-d*((v:ℝ)-u) = (A+d-d*((v:ℝ)-u))+d by ring]
      exact triangleStep _ _ hd.le
    _ ≤ _ := by
      rw [sum_Ico_sub P (by omega : u ≤ T+1)]
      have hl : P (T+1) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
      have h0 : P u = -(A+2*d)^2 := by
        simp only [P, sub_self, mul_zero, sub_zero, max_eq_right (by positivity : 0 ≤ A+2*d)]
      rw [h0]
      linarith only [hl]

private lemma quadratic {T : ℕ} (ht : 0 < (T:ℝ)) (z : ℝ) :
    (∑ u ∈ range (T+1), (z + 1/2 - (u:ℝ)/T)^2) =
      ((T:ℝ)+1) * (z^2 + 1/12 + 1/(6*T)) := by
  have h (m : ℕ) : (∑ u ∈ range m, (z+1/2-(u:ℝ)/T)^2) =
      (m:ℝ) * ((z+1/2)^2 - (m-1:ℝ)*(z+1/2)/T +
        (m-1:ℝ)*(2*m-1)/(6*T^2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  push_cast
  field_simp
  ring

private lemma sizes (i : ℕ) :
    2/3 ≤ r i ∧ r i ≤ 4/3 ∧ 0 ≤ ω i ∧ ω i ≤ 1 := by
  unfold r ω
  split <;> norm_num

private lemma gridRow {K T i : ℕ} (hK : 100000 ≤ K) (hT : T = 1000*K) :
    (∑ u ∈ range (T+1), ∑ v ∈ Icc u T, cost K T i u v * ω i) ≤
      ((T:ℝ)+1)*(((r i+2*(((K:ℝ)+i)/T))^2+1/12+1/(6*T))/(2*(((K:ℝ)+i)/T))*ω i) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  let d := ((K:ℝ)+i)/T
  have hd : 0 < d := by
    have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
    unfold d
    positivity
  obtain ⟨hr,_,hw,_⟩ := sizes i
  calc
    _ ≤ ∑ u ∈ range (T+1), ((r i+2*d+1/2-(u:ℝ)/T)^2/(2*d))*ω i := by
      apply sum_le_sum
      intro u hu
      have hu' : u ≤ T := by have := mem_range.mp hu; omega
      have huT : (u:ℝ)/T ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hu')
      have hA : 0 ≤ r i+1/2-(u:ℝ)/T := by linarith only [hr,huT]
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hw
      rw [show r i+2*d+1/2-(u:ℝ)/T = r i+1/2-(u:ℝ)/T+2*d by ring]
      refine le_trans (le_of_eq ?_) (triangle hu' _ d hA hd)
      apply sum_congr rfl
      intro v _
      unfold cost d
      ring_nf
    _ = _ := by
      rw [← sum_mul, ← sum_div, quadratic ht]
      unfold d
      ring

private lemma gridScalar {k u t z w : ℝ} (hk : 100000 ≤ k) (ht : t = 1000*k)
    (hu : 0 ≤ u) (hu' : u ≤ k) (hz : z ≤ 4/3) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    ((z+2*((k+u)/t))^2+1/12+1/(6*t))/(2*((k+u)/t))*w ≤
      500 * ((1-u/(2*k)) * (w*(z^2+1/12))) + 3 := by
  have hk0 : 0 < k := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have hku : 0 < k+u := by positivity
  have hd : (k+u)/t ≤ 1/500 := by
    rw [div_le_iff₀ ht0, ht]
    linarith
  have hq : 1/(12*(k+u)) ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity : 0 < 12*(k+u))]
    linarith
  have hrest : 2*z + 2*((k+u)/t) + 1/(12*(k+u)) ≤ 3 := by
    linarith only [hd,hq,hz]
  have hinv : t/(2*(k+u)) ≤ 500*(1-u/(2*k)) := by
    rw [ht]
    field_simp
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have ha := mul_le_mul_of_nonneg_right hinv
    (by positivity : 0 ≤ w * (z^2+1/12))
  have hb := mul_le_mul_of_nonneg_right hrest hw
  calc
    _ = t/(2*(k+u)) * (w*(z^2+1/12)) + (2*z+2*((k+u)/t)+1/(12*(k+u)))*w := by
      field_simp
      ring
    _ ≤ _ := by linarith only [ha, hb, hw']

private lemma layerWeights (K : ℕ) (hk : 0 < (K:ℝ)) :
    (∑ i ∈ range K, (1-(i:ℝ)/(2*K))*(ω i*(r i^2+1/12))) ≤
      35/48 * (3*(K:ℝ)/4+1/4) := by
  let a := fun i : ℕ => 1-(i:ℝ)/(2*K)
  have hstep (i : ℕ) : a (i+1) ≤ a i := by
    simp only [a]
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h (n : ℕ) : (∑ i ∈ range n, a i * (ω i*(r i^2+1/12))) ≤
      35/48 * (∑ i ∈ range n, a i) - (if n % 2=0 then 0 else 29/144*a n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      by_cases h : n % 2=0
      · have h' : (n+1) % 2 ≠ 0 := by omega
        rw [ite_eq_left h] at ih
        rw [ite_eq_right h', ω, r, ite_eq_left h, ite_eq_left h]
        linarith only [ih,hstep n]
      · have h' : (n+1) % 2 = 0 := by omega
        rw [ite_eq_right h] at ih
        rw [ite_eq_left h', ω, r, ite_eq_right h, ite_eq_right h]
        linarith only [ih]
  have ha (n : ℕ) : (∑ i ∈ range n, a i) = (n:ℝ)-(n:ℝ)*(n-1:ℝ)/(4*K) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold a
      push_cast
      ring
  have hK : (∑ i ∈ range K, a i) = 3*(K:ℝ)/4+1/4 := by
    rw [ha]
    field_simp
    ring
  have hh := h K
  rw [hK] at hh
  refine le_trans hh (sub_le_self _ ?_)
  have h0 : 0 ≤ a K := by
    unfold a
    apply sub_nonneg.mpr
    rw [div_le_one (by positivity : (0:ℝ) < 2*K)]
    linarith
  split <;> positivity

theorem grid (K : ℕ) (hk : 100000 ≤ K) :
    let T := 1000*K
    (∑ i ∈ range K, ∑ u ∈ range (T+1), ∑ v ∈ Finset.Icc u T,
      cost K T i u v * ω i) ≤ (281/1000:ℝ)*(T:ℝ)^2 := by
  intro T
  have hK : 100000 ≤ (K:ℝ) := by exact_mod_cast hk
  have hK0 : 0 < (K:ℝ) := by linarith
  have hT : (T:ℝ) = 1000*(K:ℝ) := by unfold T; push_cast; rfl
  calc
    _ ≤ ∑ i ∈ range K, ((T:ℝ)+1) *
        (500*((1-(i:ℝ)/(2*K))*(ω i*(r i^2+1/12))) + 3) := by
      apply sum_le_sum
      intro i hi
      have hi' : (i:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hi).le
      obtain ⟨_,hr,hw,hw'⟩ := sizes i
      exact (gridRow (i := i) hk (show T = 1000*K from rfl)).trans
        (mul_le_mul_of_nonneg_left (gridScalar hK hT (Nat.cast_nonneg i) hi' hr hw hw')
          (by positivity))
    _ ≤ ((T:ℝ)+1) * (500 * (35/48 * (3*(K:ℝ)/4+1/4)) + K*3) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (layerWeights K hK0) (by positivity)) _)
        (by positivity)
    _ ≤ _ := by
      rw [hT]
      nlinarith only [hK, mul_nonneg hK0.le (sub_nonneg.mpr hK)]

end
end Arch

namespace Arch

theorem bounds {N K : ℕ} (hk : 100000 ≤ K) (hn : 8^K ≤ N) :
    1024 ≤ N ∧ 2*D N K < N/2 ∧ 2^(K-1)*(N/2) ≤ (D N K)^2 ∧ (D N K)^2 < 2^K*(N/2) := by
  have hsize : 256 * 2^K ≤ N := by
    calc
      256 * 2^K = 4^4 * 2^K := by norm_num
      _ ≤ 4^K * 2^K :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show 4 ≤ K by omega))
      _ = 8^K := by rw [← mul_pow, show (4:ℕ)*2 = 8 by decide]
      _ ≤ N := hn
  have htwo : 4 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ K by omega)
  let a := 2^(K-1)*(N/2)
  have ha : 512 ≤ a :=
    le_trans (show 512 ≤ N/2 by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  let b := (a-1).sqrt
  have hD : D N K = b+1 := rfl
  have hlo : a ≤ (b+1)^2 := by
    have h : a-1 < (b+1)^2 := Nat.lt_succ_sqrt' (a-1)
    omega
  have hhi : (b+1)^2 < 2*a := by
    have hb : 2 ≤ b := Nat.le_sqrt'.mpr (by omega)
    have hle : b*b < a := lt_of_le_of_lt (Nat.sqrt_le _) (by omega)
    have hmul : 2*b ≤ b*b := Nat.mul_le_mul_right b hb
    nlinarith only [hle, hmul]
  have hpow : 2^K = 2*2^(K-1) := by
    calc
      2^K = 2^(K-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ K by omega)]
      _ = _ := pow_succ' _ _
  have hu : (D N K)^2 < 2^K*(N/2) := by
    rw [hD, hpow, mul_assoc]
    exact hhi
  refine ⟨by omega, ?_, hD ▸ hlo, hu⟩
  by_contra! h
  have hsq := Nat.pow_le_pow_left h 2
  have hmul := Nat.mul_le_mul_right (N/2) (show 4*2^K ≤ N/2 by omega)
  nlinarith only [hsq, hmul, hu]

theorem crunch {T K t : ℕ} {L S X : ℝ} (hk : 100000 ≤ K) (hT : T = 1000*K)
    (hl : L = (K:ℝ)*(3*Real.log 2)) (hs : 1 ≤ S) (hx : 0 < X)
    (ht : ((K:ℝ)-1)*t ≤ 281/1000*(T:ℝ)^2*((47/10)*S*X*(Real.log 2 / (T:ℝ))^2/L^3)) :
    (t:ℝ)*(K:ℝ)^2*L^2/(S*X) ≤ (9/20)*Real.log 2 := by
  have hK : (100000:ℝ) ≤ K := by exact_mod_cast hk
  have hk' : 0 < (K:ℝ)-1 := by linarith
  have hk0 : 0 < (K:ℝ) := by linarith
  have hs0 : 0 < S := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  calc
    (t:ℝ)*(K:ℝ)^2*L^2/(S*X) =
        (((K:ℝ)-1)*t)*((K:ℝ)^2*L^2/(((K:ℝ)-1)*S*X)) := by field_simp
    _ ≤ (281/1000*(T:ℝ)^2*((47/10)*S*X*(Real.log 2/(T:ℝ))^2/L^3)) *
        ((K:ℝ)^2*L^2/(((K:ℝ)-1)*S*X)) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (281/1000)*(47/10)*Real.log 2*K/(3*((K:ℝ)-1)) := by
      rw [hl]
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hlog, mul_le_mul_of_nonneg_right hK hlog.le]

end Arch

namespace Arch

open Real
noncomputable section

private def rectBase (K N i u T : ℕ) :=
  posn K N i (if i % 2=0 then (u:ℝ)/T else ((u:ℝ)+1)/T)

private def rectScale (x : ℝ) := 1 + (1002/1000)*x

private lemma rect_exp {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/1000) :
    exp x < rectScale x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, le_inv_comm₀ (by linarith) (exp_pos x)] at h
  refine h.trans_lt ?_
  rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
  unfold rectScale
  nlinarith [mul_le_mul_of_nonneg_left hx' hx.le]

private lemma rect_slot {K N i u T : ℕ} {s : ℝ} (hN : 0 < ((N/2:ℕ):ℝ))
    (hT : 1000 ≤ (T:ℝ)) (hs : 0 ≤ s) (hu : ⌊s*T⌋₊ = u) :
    0 < rectBase K N i u T ∧ rectBase K N i u T ≤ posn K N i s ∧
    posn K N i s < rectBase K N i u T * rectScale (log 2 / T) := by
  have hr : 0 < log 2 := log_pos (by norm_num)
  have hr1 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have ht : 0 < (T:ℝ) := by linarith
  have hstep := rect_exp (div_pos hr ht)
    (show log 2 / T ≤ 1 / 1000 by rw [div_le_iff₀ ht]; linarith)
  have hl : (u : ℝ) ≤ s*T := hu ▸ Nat.floor_le (by positivity)
  have hh : s*T < (u : ℝ)+1 := hu ▸ Nat.lt_floor_add_one (s*T)
  have lo := (div_le_iff₀ ht).mpr hl
  have hi := (lt_div_iff₀ ht).mpr hh
  have hd : 0 < d0 K N := by unfold d0; positivity
  have hv : 0 < v0 K N := div_pos hN hd
  have bounds (A l y : ℝ) (hA : 0 < A) (hly : l ≤ y) (hgap : y-l ≤ log 2 / T) :
      0 < A * exp l ∧ A * exp l ≤ A * exp y ∧ A * exp y < A * exp l * rectScale (log 2 / T) := by
    refine ⟨by positivity, mul_le_mul_of_nonneg_left (exp_le_exp.mpr hly) hA.le, ?_⟩
    have he := (exp_le_exp.mpr hgap).trans_lt hstep
    calc
      _ = A * exp l * exp (y-l) := by rw [mul_assoc, ← exp_add, add_sub_cancel]
      _ < _ := mul_lt_mul_of_pos_left he (by positivity)
  unfold rectBase posn
  by_cases hi' : i % 2=0
  · simp only [hi', ↓reduceIte]
    refine bounds _ _ _ (by positivity) (mul_le_mul_of_nonneg_right lo hr.le) ?_
    have h : s - (u:ℝ)/T ≤ 1 / T := by
      rw [add_div] at hi; linarith
    rw [← sub_mul, show log 2 / T = 1 / T * log 2 by ring]
    exact mul_le_mul_of_nonneg_right h hr.le
  · simp only [hi', ↓reduceIte]
    refine bounds _ _ _ (by positivity) (neg_le_neg (mul_le_mul_of_nonneg_right hi.le hr.le)) ?_
    have h : ((u:ℝ)+1)/T - s ≤ 1 / T := by rw [add_div]; linarith
    rw [neg_sub_neg, ← sub_mul, show log 2 / T = 1 / T * log 2 by ring]
    exact mul_le_mul_of_nonneg_right h hr.le

private lemma rect_jump {K T i u v : ℕ} {s t : ℝ}
    (hk : 100000 ≤ K) (hT : T = 1000*K)
    (hcost : 0 < cost K T i u v) (hs : 0 ≤ s) (hst : s ≤ t)
    (hu : ⌊s*T⌋₊ = u) (hv : ⌊t*T⌋₊ = v) :
    (t-s)*log 2 ≤ 1/100 := by
  have hkr : 100000 ≤ (K : ℝ) := by exact_mod_cast hk
  have htr : (T : ℝ) = 1000*K := by exact_mod_cast hT
  have ht0 : 0 < (T : ℝ) := by linarith
  have hu0 : (u : ℝ) ≤ s*T := hu ▸ Nat.floor_le (by positivity)
  have hv1 : t*T < (v : ℝ)+1 := hv ▸ Nat.lt_floor_add_one (t*T)
  have hr : r i ≤ 4/3 := by unfold r; split <;> norm_num
  have hh := (lt_max_iff.mp hcost).resolve_left (lt_irrefl _)
  have hprod : 0 < (r i + 1/2)*(T : ℝ) - u + ((K:ℝ)+i) - ((K:ℝ)+i)*((v:ℝ)-u) := by
    have := mul_pos hh ht0
    field_simp at this
    linarith
  have hbound : (v:ℝ) - u < 2000 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < (K:ℝ)+i by positivity)).mp
    linarith [mul_le_mul_of_nonneg_right hr ht0.le, Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) u]
  have hts : t-s ≤ 1/100 := by
    apply (mul_le_mul_iff_left₀ ht0).mp
    linarith
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : log 2 ≤ 1)
    (sub_nonneg.mpr hst)).trans (by linarith)

private lemma rect_prod {K N i : ℕ} {s t : ℝ} (hN : 0 < ((N/2:ℕ):ℝ))
    (hst : s ≤ t) (hgap : (t-s)*log 2 ≤ 1/100) :
    posn K N i s * posn K N (i+1) t ≤ (1011/1000)*ω i*((N/2:ℕ):ℝ) := by
  have hd : 0 < d0 K N := by unfold d0; positivity
  have hpos : 0 ≤ (t-s)*log 2 := mul_nonneg (sub_nonneg.mpr hst)
    (log_nonneg (by norm_num))
  have he (z : ℝ) (hz : z ≤ 1/100) : exp z ≤ 1011/1000 := by
    have h := Real.add_one_le_exp (-z)
    rw [Real.exp_neg, le_inv_comm₀ (by linarith) (exp_pos z)] at h
    refine h.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hi : posn K N i s * posn K N (i+1) t =
      ω i * ((N/2:ℕ):ℝ) * exp (if i % 2=0 then -((t-s)*log 2) else (t-s)*log 2) := by
    unfold posn ω v0
    by_cases h : i % 2=0
    · rw [ite_eq_left h, ite_eq_right (show (i+1) % 2≠0 by omega), ite_eq_left h, ite_eq_left h,
        show (i+1)/2=i/2 by omega, mul_mul_mul_comm, ← exp_add]
      congr 1
      · field_simp
      · congr 1
        ring
    · rw [ite_eq_right h, ite_eq_left (show (i+1) % 2=0 by omega), ite_eq_right h, ite_eq_right h,
        show (i+1)/2=i/2+1 by omega, pow_succ, mul_mul_mul_comm, ← exp_add]
      congr 1
      · field_simp
      · congr 1
        ring
  have homega : 0 < ω i := by unfold ω; split <;> norm_num
  rw [hi]
  exact (mul_le_mul_of_nonneg_left (he _ (by split <;> linarith))
      (mul_pos homega hN).le).trans_eq (by ring)


private lemma rect_big {Z : ℕ} (h : 100 ≤ log Z) : (200 : ℝ)^3 ≤ Z := by
  have hz : 0 < (Z : ℝ) := by
    by_contra! hh
    have hh' := le_antisymm hh (Nat.cast_nonneg Z)
    rw [hh', log_zero] at h
    norm_num at h
  have hl : log ((2 : ℝ)^30) ≤ log Z := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact (show (200:ℝ)^3 ≤ (2:ℝ)^30 by norm_num).trans
    ((Real.log_le_log_iff (by positivity) hz).mp hl)

private lemma rect_side {Z n x a f : ℝ}
    (hz : Z ≤ n) (hb : (200:ℝ)^3 ≤ Z) (hc : n < x^3)
    (ha : 0 < a) (hax : a ≤ x) (hxa : x < a*f) (hf : f ≤ 101/100) :
    100 ≤ a ∧ Z ≤ a^4 := by
  have hx : x ≤ 2*a :=
    hxa.le.trans ((mul_le_mul_of_nonneg_left hf ha.le).trans (by linarith))
  have hbig : 100 ≤ a := by
    by_contra! hsmall
    have hle := pow_le_pow_left₀ (ha.trans_le hax).le (show x ≤ 200 by linarith) 3
    linarith
  refine ⟨hbig, (hz.trans hc.le).trans ((pow_le_pow_left₀ (ha.trans_le hax).le hx 3).trans ?_)⟩
  nlinarith only [mul_le_mul_of_nonneg_right (show 8 ≤ a by linarith) (pow_nonneg ha.le 3)]

private lemma rect_mass {Z n p q a c f : ℝ}
    (hz : Z ≤ n) (hn : 8*n ≤ 9*Z)
    (hlo : n ≤ 4*(p*q)) (hhi : 2*(p*q) < n)
    (ha : 100 ≤ a) (hc : 100 ≤ c) (hap : a ≤ p) (hcq : c ≤ q)
    (hpa : p < a*f) (hqc : q < c*f) (hf1 : 1 ≤ f) (hf2 : f ≤ 101/100) :
    Z/8 ≤ a*c ∧ (a*f)*(c*f) ≤ 2*Z/3 ∧ a*f ≤ Z := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hf0 : 0 < f := by linarith
  have hb : a*c ≤ p*q := mul_le_mul hap hcq hc0.le (ha0.trans_le hap).le
  have ht : p*q ≤ (a*f)*(c*f) :=
    mul_le_mul hpa.le hqc.le (hc0.trans_le hcq).le (by positivity)
  have hscale : (a*f)*(c*f) ≤ a*c*(101/100)^2 := by
    rw [mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0.le hf2 2) (by positivity)
  have htop : (a*f)*(c*f) ≤ 2*Z/3 := by linarith
  have hbd : a*f ≤ (a*f)*(c*f) :=
    le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hf1)
  exact ⟨by linarith, htop, by linarith⟩

private lemma rect_area {a c x M : ℝ} (hM : 0 ≤ M)
    (h : a*c ≤ (1011/1000)*M) :
    (a * rectScale x - a) * (c * rectScale x - c) ≤
      (102/100)*M*x^2 := by
  calc
    _ = a*c*((1002/1000)^2*x^2) := by unfold rectScale; ring
    _ ≤ (1011/1000)*M*((1002/1000)^2*x^2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by linarith only [mul_nonneg hM (sq_nonneg x)]

theorem rect {K N Z T i u v p q : ℕ} (hk : 100000 ≤ K) (hT : T = 1000*K)
    (hi : i < K) (hz : Z ≤ N) (hn : 8*N ≤ 9*Z) (hl : 100 ≤ Real.log Z)
    (hcost : 0 < cost K T i u v) (hmem : occupies K N T i u v p q) :
    ∃ a c b d : ℝ, 100 ≤ a ∧ 0 < c ∧ (Z:ℝ) ≤ a^4 ∧ (Z:ℝ) ≤ c^4 ∧
    a ≤ b ∧ b ≤ 2*a ∧ c ≤ d ∧ d ≤ 2*c ∧ (Z:ℝ)/8 ≤ a*c ∧
    b*d ≤ 2*(Z:ℝ)/3 ∧ b ≤ Z ∧
    (b-a)*(d-c) ≤ (102/100:ℝ)*ω i*((N/2:ℕ):ℝ)*(Real.log 2/T)^2 ∧
    ∀ p q, occupies K N T i u v p q →
      a ≤ (p:ℝ) ∧ (p:ℝ) < b ∧ c ≤ (q:ℝ) ∧ (q:ℝ) < d := by
  let a := rectBase K N i u T
  let c := rectBase K N (i+1) v T
  let f := rectScale (log 2 / T)
  have hmem' := hmem
  obtain ⟨⟨_,_,hp3,hq3,hlo,hhi,_⟩,s,t,hs,hst,_,he1,he2,hu,hv⟩ := hmem'
  have hr := rect_big hl
  have hzn : (Z:ℝ) ≤ N := by exact_mod_cast hz
  have hX : 0 < ((N/2:ℕ):ℝ) := by
    have h2 : (2:ℝ) ≤ N := by linarith
    have h2' : 2 ≤ N := by exact_mod_cast h2
    exact_mod_cast (show 0 < N/2 by omega)
  have ht : 1000 ≤ (T:ℝ) := by
    have hke : 1 ≤ K := (Nat.zero_le i).trans_lt hi
    rw [hT]
    exact_mod_cast (show 1000 ≤ 1000*K by simpa using Nat.mul_le_mul_left 1000 hke)
  have ht0 : 0 < (T:ℝ) := by linarith
  have hf1 : 1 ≤ f := by
    unfold f rectScale
    have h : 0 < log 2 := Real.log_pos (by norm_num)
    exact le_add_of_nonneg_right (by positivity)
  have hf2 : f ≤ 101/100 := by
    have h : log 2 / T ≤ 1/1000 :=
      (div_le_iff₀ ht0).mpr (by linarith [Real.log_two_lt_d9])
    unfold f rectScale
    linarith
  have all (p q : ℕ) (hm : occupies K N T i u v p q) :
      0 < a ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < a*f ∧ 0 < c ∧ c ≤ (q:ℝ) ∧ (q:ℝ) < c*f := by
    obtain ⟨_,s',t',hs',hst',_,hp',hq',hu',hv'⟩ := hm
    rw [hp',hq']
    obtain ⟨ha,hap,hpa⟩ := rect_slot (i:=i) hX ht hs' hu'
    exact ⟨ha,hap,hpa,rect_slot (i:=i+1) hX ht (hs'.trans hst') hv'⟩
  obtain ⟨ha0,hap,hpa,hc0,hcq,hqc⟩ := all p q hmem
  obtain ⟨ha,ha4⟩ := rect_side hzn hr
    (show (N:ℝ) < (p:ℝ)^3 by exact_mod_cast hp3) ha0 hap hpa hf2
  obtain ⟨hc,hc4⟩ := rect_side hzn hr
    (show (N:ℝ) < (q:ℝ)^3 by exact_mod_cast hq3) hc0 hcq hqc hf2
  obtain ⟨h7,h8,h9⟩ := rect_mass hzn
    (show 8*(N:ℝ) ≤ 9*Z by exact_mod_cast hn)
    (show (N:ℝ) ≤ 4*((p:ℝ)*q) by exact_mod_cast hlo)
    (show 2*((p:ℝ)*q) < N by exact_mod_cast hhi) ha hc hap hcq hpa hqc hf1 hf2
  have hfp (x : ℝ) (hx : 0 < x) : x*f ≤ 2*x :=
    (mul_le_mul_of_nonneg_left hf2 hx.le).trans (by linarith)
  refine ⟨a,c,a*f,c*f,ha,hc0,ha4,hc4,le_mul_of_one_le_right ha0.le hf1,hfp _ ha0,
    le_mul_of_one_le_right hc0.le hf1,hfp _ hc0,h7,h8,h9,?_,?_⟩
  · have homega : 0 < ω i := by unfold ω; split <;> norm_num
    rw [mul_assoc (102/100:ℝ) (ω i)]
    refine rect_area (mul_pos homega hX).le ?_
    refine (mul_le_mul hap hcq hc0.le (Nat.cast_nonneg p)).trans ?_
    rw [he1,he2,← mul_assoc]
    exact rect_prod hX hst (rect_jump hk hT hcost hs hst hu hv)
  · intro p' q' hm
    obtain ⟨_,ha',hb',_,hc',hd'⟩ := all p' q' hm
    exact ⟨ha',hb',hc',hd'⟩

end
end Arch

namespace Arch
noncomputable section
open Finset Real Filter
open scoped Classical

def X (N : ℕ) := ((N/2:ℕ) : ℝ)
def area (N T i : ℕ) := ω i * X N * (log 2 / (T:ℝ))^2
def allowance (N T : ℕ) (L : ℝ) := (47/10)*Wdg.sg N*X N*(log 2 / (T:ℝ))^2/L^3

structure Frame (K N Z T : ℕ) (L : ℝ) : Prop where
  hk : 100000 ≤ K
  hn : 1024 ≤ N
  ev : Even N
  ht : T = 1000*K
  lo : Z ≤ N
  hi : 8*N ≤ 9*Z
  large : (K:ℝ) ≤ L
  LZ : L ≤ log Z
  s : 1 ≤ Wdg.sg N
  nice : Wdg.Nice Z N
  kind : Wdg.Kind Z

variable {K N Z T i u v : ℕ} {L : ℝ}

lemma Frame.long (f : Frame K N Z T L) : 100000 ≤ L := by
  exact le_trans (by exact_mod_cast f.hk) f.large

lemma Frame.double (f : Frame K N Z T L) : (N:ℝ) = 2*X N := by
  unfold X
  exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp f.ev)).symm

lemma Frame.allow (f : Frame K N Z T L) : 0 ≤ allowance N T L := by
  have hs : 0 ≤ Wdg.sg N := zero_le_one.trans f.s
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) f.long
  unfold allowance X
  positivity

lemma Frame.val (f : Frame K N Z T L) {p q : ℕ} (he : edge N p q) :
    (11/50:ℝ)*L^3 ≤ Wdg.val N (p,q) := by
  obtain ⟨hp,hq,hpp,hqq,hpq,h2,_⟩ := he
  have hL := f.long
  have hl : L ≤ log N := by
    have hz : 0 < Z := by have := f.hn; have := f.hi; omega
    exact f.LZ.trans (log_le_log (Nat.cast_pos.mpr hz) (Nat.cast_le.mpr f.lo))
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (show 0 < N by omega)
  have ha := hl.trans (log_le_log hn (Nat.cast_le.mpr hpp.le))
  have hb := hl.trans (log_le_log hn (Nat.cast_le.mpr hqq.le))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at ha hb
  have hc := hl.trans (log_le_log hn (Nat.cast_le.mpr hpq))
  have hd := hl.trans (log_le_log hn (Nat.cast_le.mpr (show N ≤ 2*(N-p*q) by omega)))
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hq' : 0 < ((N-p*q:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,log_mul (by norm_num) (by positivity),
    log_mul hp0.ne' hq0.ne'] at hc
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hq'.ne'] at hd
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hab : (221/1000:ℝ)*L^2 ≤ log p * log q := by
    have h : 0 ≤ (3*log p-L)*(3*log q-L) :=
      mul_nonneg (by linarith) (by linarith)
    have h' := mul_le_mul_of_nonneg_left (show L-3 ≤ log p+log q by linarith) (show 0 ≤ L by linarith)
    nlinarith only [h,h',mul_nonneg (show 0 ≤ L-100000 by linarith) (show 0 ≤ L by linarith),hL]
  have hq'' : 999/1000*L ≤ log ((N-p*q:ℕ):ℝ) := by linarith [log_two_lt_d9]
  have hL' : 0 < L := by linarith
  change _ ≤ log p * (log q * log ((N-p*q:ℕ):ℝ))
  rw [← mul_assoc]
  have h := mul_le_mul hab hq'' (by positivity) (mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  linarith only [h,show 0 < L^3 by positivity]

lemma area_bound (f : Frame K N Z T L) (i : ℕ) :
    4*X N ≤ (1/100:ℝ)*area N T i * (log Z)^11 := by
  have hK : (100000:ℝ) ≤ K := by exact_mod_cast f.hk
  have hk : (K:ℝ) ≤ log Z := f.large.trans f.LZ
  have ht : (T:ℝ) = 1000*(K:ℝ) := by exact_mod_cast f.ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hlz : 100000 ≤ log Z := by linarith
  have h9 : (100000:ℝ)^9 ≤ (log Z)^9 := by gcongr
  have h2 : (T:ℝ)^2 ≤ 1000000 * (log Z)^2 := by
    rw [ht,mul_pow]
    norm_num
    gcongr
  have hr : (1/2:ℝ)^2 ≤ (log 2)^2 := by
    have h := log_two_gt_d9
    gcongr
    linarith
  have hw : 1/2 ≤ ω i := by unfold ω; split <;> norm_num
  have hn : 0 ≤ X N := Nat.cast_nonneg _
  have hcost : 4*(T:ℝ)^2 ≤ 1/100*(1/2:ℝ)*(1/2:ℝ)^2*(log Z)^11 := by
    have h := mul_le_mul_of_nonneg_right h9 (sq_nonneg (log Z))
    linarith only [h,h2,sq_nonneg (log Z)]
  have hi : (4:ℝ) ≤ 1/100*(1/2:ℝ)*(log 2/T)^2*(log Z)^11 := by
    rw [div_pow,mul_div_assoc',div_mul_eq_mul_div]
    refine (le_div_iff₀ (by positivity)).mpr (hcost.trans ?_)
    gcongr
  calc
    _ ≤ (1/100*(1/2:ℝ)*(log 2/T)^2*(log Z)^11)*X N := mul_le_mul_of_nonneg_right hi hn
    _ ≤ (1/100*ω i*(log 2/T)^2*(log Z)^11)*X N := by gcongr
    _ = _ := by unfold area; ring

end
end Arch

namespace Arch
noncomputable section
open Finset Real Filter
open scoped Classical

def Rectangles : Prop :=
  ∀ {K N Z T i u v p q : ℕ}, 100000 ≤ K → T = 1000*K → i < K → Z ≤ N → 8*N ≤ 9*Z →
    100 ≤ Real.log Z → Even N → 0 < cost K T i u v → occupies K N T i u v p q →
    ∃ a c b d : ℝ, 100 ≤ a ∧ 0 < c ∧ (Z:ℝ) ≤ a^4 ∧ (Z:ℝ) ≤ c^4 ∧ a ≤ b ∧ b ≤ 2*a ∧
      c ≤ d ∧ d ≤ 2*c ∧ (Z:ℝ)/8 ≤ a*c ∧ b*d ≤ 2*(Z:ℝ)/3 ∧ b ≤ Z ∧
      (b-a)*(d-c) ≤ (102/100:ℝ)*area N T i ∧
      ∀ p q, occupies K N T i u v p q → a ≤ (p:ℝ) ∧ (p:ℝ) < b ∧ c ≤ (q:ℝ) ∧ (q:ℝ) < d

variable {K N Z T i u v : ℕ} {L : ℝ}

lemma cell (hr : Rectangles) (f : Frame K N Z T L) (hi : i < K) (C : Finset (ℕ × ℕ))
    (hw : ∀ e ∈ C, occupies K N T i u v e.1 e.2) :
    (C.card:ℝ) * cost K T i u v ≤ cost K T i u v * ω i * allowance N T L := by
  have hcost : 0 ≤ cost K T i u v := le_max_left _ _
  have hω : 0 < ω i := by unfold ω; split <;> norm_num
  have hL := f.long
  have hZ : 100 ≤ log Z := by linarith only [hL,f.LZ]
  have hA := f.allow
  have hs : 0 < Wdg.sg N := lt_of_lt_of_le zero_lt_one f.s
  have hl : 0 < L := by linarith
  rcases hcost.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul,zero_mul]
  rcases C.eq_empty_or_nonempty with hC|hC
  · rw [hC,card_empty,Nat.cast_zero,zero_mul]; positivity
  obtain ⟨e,he⟩ := hC
  obtain ⟨a,c,b,d,ha,hc,ha4,hc4,hab,hb,hcd,hd,hac,hbd,hbz,hwid,hall⟩ :=
    hr f.hk f.ht hi f.lo f.hi hZ f.ev h (hw e he)
  have hset : C ⊆ Wdg.pair Z N a c b d := by
    rintro ⟨p,q⟩ hm
    have hm' : occupies K N T i u v p q := hw (p,q) hm
    obtain ⟨hp,hq,_,_,_,h2,hpr⟩ := hm'.1
    obtain ⟨ha,hb,hc,hd⟩ := hall p q hm'
    have hqz : q ≤ Z := by
      have := f.hi
      have hiq := Nat.le_mul_of_pos_left q hp.pos
      omega
    have hpz : p ≤ Z := Nat.cast_le.mp (hb.le.trans hbz)
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpz⟩,hp,ha,hb⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hqz⟩,hq,hc,hd⟩⟩,hpr⟩
  have hlow : (C.card:ℝ)*(11/50*L^3) ≤ Wdg.wt N (Wdg.pair Z N a c b d) := by
    calc
      _ = ∑ _e ∈ C, 11/50*L^3 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ Wdg.wt N C := sum_le_sum fun e he => f.val (hw e he).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hset fun e _ _ => by
        unfold Wdg.val
        exact mul_nonneg (log_natCast_nonneg _) (mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  have hmass := Wdg.mass f.nice f.kind f.s hZ a c b d ha hc ha4 hc4 hab hb hcd hd hac hbd hbz
  have hbr : 2*(a*c) ≤ 4*X N := by
    have hac' := mul_le_mul hab hcd hc.le (by linarith)
    have h0 : (Z:ℝ) ≤ N := Nat.cast_le.mpr f.lo
    linarith only [h0,hac',hbd,Nat.cast_nonneg (α:=ℝ) Z,f.double]
  have harea := hbr.trans (area_bound f i)
  have hmass' : |Wdg.wt N (Wdg.pair Z N a c b d) - Wdg.sg N * ((b-a)*(d-c))| ≤
      1/100*Wdg.sg N*area N T i := by
    apply le_of_mul_le_mul_right _ (show 0 < (log Z)^11 by positivity)
    refine hmass.trans ?_
    linarith only [mul_le_mul_of_nonneg_left harea hs.le]
  have hnonneg : 0 ≤ Wdg.sg N * area N T i := by unfold area X; positivity
  have hfinal : (C.card:ℝ)*L^3 ≤ 47/10 * Wdg.sg N * area N T i := by
    linarith only [hlow, (abs_le.mp hmass').2, mul_le_mul_of_nonneg_left hwid hs.le,hnonneg]
  have hcard : (C.card:ℝ) ≤ 47/10 * Wdg.sg N * area N T i / L^3 :=
    (le_div_iff₀ (by positivity)).mpr hfinal
  refine (mul_le_mul_of_nonneg_right hcard hcost).trans (le_of_eq ?_)
  unfold allowance area
  ring

end
end Arch

namespace Arch
noncomputable section
open Finset Real Filter
open scoped Classical

lemma toll_bound {K T i : ℕ} (hT : 0 < T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    toll K i s t ≤ cost K T i ⌊s*T⌋₊ ⌊t*T⌋₊ := by
  have ht : 0 < (T:ℝ) := by positivity
  have ha := Nat.floor_le (show 0 ≤ s*T by positivity)
  have hb := Nat.floor_le (show 0 ≤ t*T from mul_nonneg (hs.trans hst) ht.le)
  have hc := Nat.lt_floor_add_one (s*T)
  have hd := mul_le_mul_of_nonneg_left
    (show (⌊t*T⌋₊:ℝ) - (⌊s*T⌋₊:ℝ) ≤ (t-s)*T+1 by linarith)
    (show (0:ℝ) ≤ K+(i:ℝ) by positivity)
  apply le_trans _ (le_max_right _ _)
  unfold toll
  field_simp
  linarith only [hd,ha,mul_nonneg (sub_nonneg.mpr hst) ht.le]

lemma account {K N Z T t : ℕ} {L : ℝ} (hr : Rectangles) (f : Frame K N Z T L)
    (hp : hasPaths N K t) :
    ((K:ℝ)-1)*t ≤ 281/1000*(T:ℝ)^2*allowance N T L := by
  obtain ⟨p,s,hinj,he,hmin⟩ := hp
  have hT : 0 < T := by have := f.hk; rw [f.ht]; omega
  let A := idx t K
  let point := fun z : (ℕ × Bool) × ℕ => (p z.1 z.2, p z.1 (z.2+1))
  let left := fun z : (ℕ × Bool) × ℕ => ⌊s z.1 z.2*T⌋₊
  let right := fun z : (ℕ × Bool) × ℕ => ⌊s z.1 (z.2+1)*T⌋₊
  let owns := fun (z : (ℕ × Bool) × ℕ) i u v => z.2 = i ∧ left z = u ∧ right z = v
  let addend := fun z i u v => if owns z i u v then cost K T i u v else 0
  have hpos (z i u v) : 0 ≤ addend z i u v := by
    unfold addend
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hindex : ∀ z ∈ A, toll K z.2 (s z.1 z.2) (s z.1 (z.2+1)) ≤
      ∑ i ∈ range K, ∑ u ∈ range (T+1), ∑ v ∈ Icc u T, addend z i u v := by
    intro z hz
    obtain ⟨_,h0,hs,h1,_⟩ := he z hz
    have hl : left z ≤ right z := Nat.floor_mono (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
    have hv : right z ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)
    have hu : left z ∈ range (T+1) := mem_range.mpr (by omega)
    have hm : right z ∈ Icc (left z) T := mem_Icc.mpr ⟨hl,hv⟩
    have hi := (mem_product.mp hz).2
    refine le_trans ?_ (single_le_sum (f:=fun i => ∑ u ∈ range (T+1), ∑ v ∈ Icc u T,
      addend z i u v) (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hpos _ _ _ _) hi)
    refine le_trans ?_ (single_le_sum (f:=fun u => ∑ v ∈ Icc u T, addend z z.2 u v)
      (fun _ _ => sum_nonneg fun _ _ => hpos _ _ _ _) hu)
    refine le_trans ?_ (single_le_sum (f:=addend z z.2 (left z)) (fun _ _ => hpos _ _ _ _) hm)
    rw [show addend z z.2 (left z) (right z) = cost K T z.2 (left z) (right z)
      from ite_eq_left ⟨rfl,rfl,rfl⟩]
    exact toll_bound hT h0 hs
  have hblock (i : ℕ) (hi : i ∈ range K) (u v : ℕ) :
      (∑ z ∈ A, addend z i u v) ≤ cost K T i u v * ω i * allowance N T L := by
    let B := A.filter fun z => owns z i u v
    have hcard : (B.image point).card = B.card := by
      apply card_image_of_injOn
      intro z hz w hw hwz
      exact hinj (mem_filter.mp hz).1 (mem_filter.mp hw).1
        (congrArg (fun e : ℕ × ℕ => e.1*e.2) hwz)
    have hm : ∀ e ∈ B.image point, occupies K N T i u v e.1 e.2 := by
      intro e hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      obtain ⟨hz',how⟩ := mem_filter.mp hz
      obtain ⟨rfl,rfl,rfl⟩ := how
      obtain ⟨hed,h0,hs,h1,ha,hb⟩ := he z hz'
      exact ⟨hed,_,_,h0,hs,h1,ha,hb,rfl,rfl⟩
    have hb := cell hr f (mem_range.mp hi) (B.image point) hm
    rw [hcard] at hb
    unfold addend
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact hb
  have hgrid : (∑ i ∈ range K, ∑ u ∈ range (T+1), ∑ v ∈ Icc u T,
      cost K T i u v * ω i) ≤ 281/1000*(T:ℝ)^2 := by
    rw [f.ht]; exact grid K f.hk
  refine (hmin.trans (sum_le_sum hindex)).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hgrid f.allow)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun v _ => hblock i hi u v

end
end Arch

namespace Arch
open Finset Filter Real
open scoped Classical
noncomputable section

theorem rectangles : Rectangles := by
  intro K N Z T i u v p q hk hT hi hz hn hl _ hs hw
  obtain ⟨a,c,b,d,ha,hc,ha4,hc4,hab,hb,hcd,hd,hac,hbd,hbz,hwid,hall⟩ :=
    rect hk hT hi hz hn hl hs hw
  refine ⟨a,c,b,d,ha,hc,ha4,hc4,hab,hb,hcd,hd,hac,hbd,hbz,hwid.trans (le_of_eq ?_),hall⟩
  unfold area X
  ring

def Pnt : Prop := ∀ᶠ Z : ℕ in atTop, Wdg.Kind Z

def Exc : Prop := ∀ H : ℕ, 1 ≤ H → ∀ᶠ Y : ℕ in atTop,
  let good := fun N : ℕ => ∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Wdg.Nice Z N
  (((Ico Y (2*Y)).filter (fun N => Even N ∧ ¬good N)).card:ℝ) ≤ Y/(log Y)^H

def peak (K N : ℕ) := (range (N+1)).sup (fun t => if hit N K t then t else 0)
def small (K N : ℕ) (L : ℝ) : Prop :=
  (peak K N:ℝ)*(K:ℝ)^2*L^2/(Wdg.sg N*X N) ≤ (9/20)*log 2

theorem small_of_nice (dc : Paths) {K N Z : ℕ} (hk : 100000 ≤ K) (he : Even N)
    (hy : 8^K ≤ Z) (hz : Z ≤ N) (hn : 8*N ≤ 9*Z) (hnice : Wdg.Nice Z N)
    (hp : Wdg.Kind Z) : small K N (log ((8^K:ℕ):ℝ)) := by
  let L := log ((8^K:ℕ):ℝ)
  have hL : L = (K:ℝ)*(3*log 2) := by
    unfold L
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]
  have hlong : (K:ℝ) ≤ L := by
    rw [hL]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [log_two_gt_d9])
  have hLZ : L ≤ log Z := log_le_log (by positivity) (Nat.cast_le.mpr hy)
  obtain ⟨hl,hd⟩ := bounds hk (hy.trans hz)
  have hs : 1 ≤ Wdg.sg N := DRoad.sg N
  have hx : 0 < X N := Nat.cast_pos.mpr (by omega)
  have f : Frame K N Z (1000*K) L := ⟨hk,hl,he,rfl,hz,hn,hlong,hLZ,hs,hnice,hp⟩
  let score := fun t => if hit N K t then t else 0
  obtain ⟨t,_,ht⟩ := exists_mem_eq_sup _ (show (range (N+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) score
  change (peak K N:ℝ)*(K:ℝ)^2*L^2/(Wdg.sg N*X N) ≤ (9/20)*log 2
  change peak K N = score t at ht
  rw [ht]
  unfold score
  split
  · next h =>
    exact crunch hk f.ht hL hs hx (account rectangles f (paths dc K N t hk hl he hd h))
  · rw [Nat.cast_zero,zero_mul,zero_mul,zero_div]
    positivity

theorem finish (dc : Paths) (pnt : Pnt) (exc : Exc) : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∃ c : ℝ, 0 < c ∧ c < 6*Real.log 2/13 ∧ ∀ H : ℕ, 1 ≤ H → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let hit := fun t : ℕ => ∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card
 let tmax := (Finset.range (N+1)).sup (fun t => if hit t then t else 0)
 let Z := (tmax:ℝ)*(K:ℝ)^2*L^2/(Sg N*X)
 Z ≤ c
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by

  intro sg0
  have h2 := log_two_gt_d9
  refine ⟨(9/20)*log 2,by linarith,by linarith,?_⟩
  intro H hH
  obtain ⟨w,hw⟩ := eventually_atTop.mp pnt
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8:ℕ))
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (100000:ℕ)).and
    ((ht.eventually (eventually_ge_atTop w)).and (ht.eventually (exc H hH))))
  refine ⟨k₀,?_⟩
  intro K hK _ Y L J good
  obtain ⟨hk,hy,hc⟩ := hk₀ K hK
  let ok := fun N : ℕ => ∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Wdg.Nice Z N
  have hsub : (@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J) ⊆
      (Ico Y (2*Y)).filter (fun N => Even N ∧ ¬ok N) := by
    intro N hm
    obtain ⟨hj,hbad⟩ := (@Finset.mem_filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J N).mp hm
    obtain ⟨hi,he,_⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hi,he,?_⟩
    rintro ⟨Z,hZ,hN,hn,hnice⟩
    exact hbad (small_of_nice dc hk he hZ hN hn hnice (hw Z (hy.trans hZ)))
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans hc

end
end Arch

theorem Conjectures.TriangleLogSaving.Dc08 : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∃ c : ℝ, 0 < c ∧ c < 6*Real.log 2/13 ∧ ∀ H : ℕ, 1 ≤ H → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let hit := fun t : ℕ => ∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card
 let tmax := (Finset.range (N+1)).sup (fun t => if hit t then t else 0)
 let Z := (tmax:ℝ)*(K:ℝ)^2*L^2/(Sg N*X)
 Z ≤ c
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  exact Arch.finish Conjectures.TriangleLogSaving.Dc03 Wdg.prime Wdg.exceptional
