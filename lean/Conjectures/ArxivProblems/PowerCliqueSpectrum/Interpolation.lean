import Mathlib
import Conjectures.ArxivProblems.PaleyDensitySpectrum

/-!
# Rank and length estimates for power-difference interpolation

Separate the chosen multiplier of the direction count from the two
contact orders. The cost is controlled jointly by a Lucas row and its
sumset. The binary case needs a different estimate on the sumset.
All thresholds are independent of the field and the particular marks.
-/

noncomputable section

namespace PowerLimit

namespace Sparse

open Polynomial Finset PaleyMove PaleyDigits PaleyLimit PaleyLimit.PairRank

variable {K : Type*} [Field K] {R ι : Type*} {p d q e s r h n : ℕ}

/-- Possible powers in a product of two shifted powers. Distinct sums,
including sums with carries, are counted only once. -/
def sums (p d : ℕ) : Finset ℕ := ((J p d) ×ˢ (J p d)).image (fun z => z.1+z.2)

theorem mem_sums : r ∈ sums p d ↔ ∃ i ∈ J p d, ∃ j ∈ J p d, i+j = r := by
  simp only [sums,mem_image,Prod.exists,mem_product]
  grind

theorem block [Fact p.Prime] (hr : r ∈ sums p d) (i : ℕ) :
    ∃ z ∈ sums p (d/p^i), ∃ b : Bool, r/p^i = z + (if b then 1 else 0) := by
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_sums.mp hr
  refine ⟨_,mem_sums.mpr ⟨_,J_div ha i,_,J_div hc i,rfl⟩,?_⟩
  rw [Nat.add_div (by have := (Fact.out : p.Prime).pos; positivity)]
  split
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

lemma absent [CharP K p] (hr : r ∉ sums p d) (u v : K) :
    (pair d u v).coeff r = 0 := by
  have hc (x : K) (i : ℕ) (hi : i ∉ J p d) : ((X-C x)^d).coeff i = 0 := by
    have h : (d.choose i : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr (not_not.mp (mt mem_J.mpr hi))
    rw [sub_eq_add_neg,← map_neg,coeff_X_add_C_pow,h,mul_zero]
  rw [pair,coeff_mul]
  refine sum_eq_zero ?_
  rintro ⟨i,j⟩ hij
  have he : i+j = r := by simpa using hij
  by_cases hi : i ∈ J p d
  · have hj : j ∉ J p d := fun hj => hr (mem_sums.mpr ⟨i,hi,j,hj,he⟩)
    simp only [hc v j hj,mul_zero]
  simp only [hc u i hi,zero_mul]

/-- Keep only supported high parts with their carry bit, and stop
storing shifts when they reach the width of the exponent box. -/
abbrev Index (p e s d : ℕ) := (Fin s × Fin s) ⊕
  (Σ i : Fin (e+1), (sums p (d / p^i.val)) × Bool × Fin (min s (p^i.val)) × Fin s × Bool)

def listed (L u v : R → K) (p e s d : ℕ) : Index p e s d → (R → K)
  | .inl (a,b) => item (family u v d) L u v 0 a.val b.val
  | .inr ⟨i,z,c,a,b,t⟩ => item (family u v d) L u v ((z.val + if c then 1 else 0)*p^i.val)
      (if t then a.val else b.val) (if t then b.val else a.val)

def spanRows (L : ι → R → K) (u v : R → K) (p e s d : ℕ) :=
  Submodule.span K (Set.range fun t : ι × Index p e s d =>
    listed (L t.1) u v p e s d t.2)

def layer (p s d i : ℕ) := min s (p^i) * (sums p (d/p^i)).card

def cost (p e s d : ℕ) := s + 4 * ∑ i ∈ range (e+1), layer p s d i

lemma index_card (p e s d : ℕ) :
    Fintype.card (Index p e s d) = s * cost p e s d := by
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_coe]
  rw [cost,mul_add,mul_sum,mul_sum,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold layer
  ring

theorem bound [Fintype ι] (L : ι → R → K) (u v : R → K) (p e s d : ℕ) :
    Module.finrank K (spanRows L u v p e s d) ≤ Fintype.card ι * (s * cost p e s d) := by
  refine (finrank_range_le_card (R := K) (fun t : ι × Index p e s d =>
    listed (L t.1) u v p e s d t.2)).trans ?_
  rw [Fintype.card_prod,index_card]

theorem present [Fact p.Prime] (L : ι → R → K) (u v : R → K)
    [CharP K p] (hd : 2*d < p^(e+1)) (j : ι)
    {a b : ℕ} (hr : r ≤ 2*d) (ha : a < s) (hb : b < s) :
    item (family u v d) (L j) u v r a b ∈ spanRows L u v p e s d := by
  induction r using Nat.strong_induction_on generalizing a b with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with hz|hz
    · subst r
      exact Submodule.subset_span ⟨(j,Sum.inl (⟨a,ha⟩,⟨b,hb⟩)),rfl⟩
    by_cases hm : r ∈ sums p d
    case neg =>
      have he : item (family u v d) (L j) u v r a b = 0 := by
        funext z
        simp only [item,weight,family,absent hm,mul_zero,Pi.zero_apply]
      rw [he]
      exact Submodule.zero_mem _
    obtain ⟨i,hi,hJ⟩ := first_digit hz (hr.trans_lt hd)
    have hle := Nat.le_of_dvd hz hi
    obtain ⟨z,hz',c,he⟩ := block hm i.val
    have hu : (z+(if c then 1 else 0))*p^i.val = r := by rw [← he,Nat.div_mul_cancel hi]
    by_cases h₁ : a < p^i.val
    · apply Submodule.subset_span
      refine ⟨(j,.inr ⟨i,⟨z,hz'⟩,c,⟨a,lt_min ha h₁⟩,⟨b,hb⟩,true⟩),?_⟩
      simp [listed,hu]
    by_cases h₂ : b < p^i.val
    · apply Submodule.subset_span
      refine ⟨(j,.inr ⟨i,⟨z,hz'⟩,c,⟨b,lt_min hb h₂⟩,⟨a,ha⟩,false⟩),?_⟩
      simp [listed,hu]
    have hn : (Nat.choose r (p^i.val):K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff K p _).mp (mem_J.mp hJ)
    have hp := (Fact.out : p.Prime).pos
    exact reduce _ _ _ _ _ _ _ _ _ (pow_pos hp _) hle hn (le_of_not_gt h₁) (le_of_not_gt h₂)
      (fun k hk _ h₁ _ h₂ => ih k hk (hk.le.trans hr) (h₁.trans_lt ha) (h₂.trans_lt hb))

end Sparse
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Sparse

open Polynomial Finset PaleyMove PaleyDigits PaleyLimit PaleyLimit.PairRank

variable {K : Type*} [Field K] {R ι : Type*} {p d q e s r h n : ℕ}

lemma expand [Fact p.Prime] (L : ι → R → K) (u v : R → K)
    [CharP K p] (hd : 2*d < p^(e+1)) (j : ι) (a b : Fin s) (t : K) :
    (fun i => L j i * (u i ^ a.val * v i ^ b.val) * ((t-u i)^d * (t-v i)^d)) ∈
      spanRows L u v p e s d := by
  have he : (fun i => L j i * (u i ^ a.val * v i ^ b.val) * ((t-u i)^d * (t-v i)^d)) =
      ∑ r ∈ range (2*d+1), t^r • item (family u v d) (L j) u v r a.val b.val := by
    funext i
    rw [← pair_eval, eval_eq_sum_range, pair_natDegree, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [item,weight,family,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _
    (present L u v hd j (by simpa using hr) a.isLt b.isLt)

variable {S : Finset K}

lemma convert_marks [Fintype R] [CharP K p] [Fact p.Prime] (hd : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hc : 2*n < S.card*h)
    (x z u v : R → K)
    (hx : ∀ i, ∀ t ∈ S, (t - x i)^d = (t^q - u i)^d)
    (hz : ∀ i, ∀ t ∈ S, (t - z i)^d = (t^q - v i)^d)
    (a b : Fin s) (k : ℕ) :
    (fun i => (C (u i^a.val * v i^b.val) * pair n (x i) (z i)).coeff k) ∈
      spanRows (mono x z h) u v p e s d := by
  apply hermite hc
  · intro i
    exact (natDegree_C_mul_le _ _).trans_eq (pair_natDegree ..)
  intro t ht j hj
  apply local_jet _ x z (fun i => u i^a.val * v i^b.val) _ hn hj
  intro l
  simp_rw [fun i => hx i t ht,fun i => hz i t ht]
  exact expand (mono x z h) u v hd l a b (t^q)


private lemma enough {A t M : ℕ} (hn : n ≤ q) (hs : 0 < s) (hq : 0 < q)
    (ha : A ≤ h*h*(s*M))
    (hbig : 3*h*h*M < t*s) :
    (q+2*n)*A < t*(s*s)*q := by
  calc
    _ ≤ (3*q)*(h*h*(s*M)) := Nat.mul_le_mul (by omega) ha
    _ = (3*h*h*M)*(s*q) := by ring
    _ < (t*s)*(s*q) := Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos hs hq)
    _ = _ := by ring


theorem dependence [Fact p.Prime] [CharP K p]
    (hpow : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hnq : n ≤ q) (hc : 2*n < S.card*h)
    (hs : 0 < s) (hsq : s ≤ q) {U : Finset ℕ} (hu : ∀ r ∈ U, r < n)
    (hbig : 3*h*h*cost p e s d < U.card*s)
    (he : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^q-z^q)^d) :
    Supported S q n s U := by
  classical
  let x : S × S → K := fun i => i.1.val
  let z : S × S → K := fun i => i.2.val
  let Y : S × S → K := fun i => (x i)^q
  let Z : S × S → K := fun i => (z i)^q
  let W := spanRows (mono x z h) Y Z p e s d
  let A : U × Fin s × Fin s → S × S → K[X] :=
    fun j i => C (Y i ^ j.2.1.val * Z i ^ j.2.2.val) *
      hasseDeriv j.1.val (pair n (x i) (z i))
  have hm : ∀ j k, (fun i => (A j i).coeff k) ∈ W := by
    intro j k
    have ht := convert_marks hpow hn hc x z Y Z
      (fun i => he i.1.val i.1.property) (fun i => he i.2.val i.2.property)
      j.2.1 j.2.2 (k+j.1.val)
    have heq : (fun i => (A j i).coeff k) =
        (Nat.choose (k+j.1.val) j.1.val : K) •
        (fun i => (C (Y i ^ j.2.1.val * Z i ^ j.2.2.val) *
          pair n (x i) (z i)).coeff (k+j.1.val)) := by
      funext i
      simp only [A,coeff_C_mul,hasseDeriv_coeff,Pi.smul_apply,smul_eq_mul]
      ring
    rw [heq]
    exact W.smul_mem _ ht
  have hb : ∀ j i, (A j i).natDegree ≤ 2*n := by
    intro j i
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_hasseDeriv_le _ _).trans
    rw [pair_natDegree]
    exact Nat.sub_le _ _
  have hq0 : 0 < q := hs.trans_le hsq
  have hdim : (q+2*n)*Module.finrank K W <
      Fintype.card (U × Fin s × Fin s) * q := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    apply enough hnq hs hq0 _ hbig
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      bound (mono x z h) Y Z p e s d
  obtain ⟨c,hne,hdeg,hzero⟩ := short_relation hq0 A W hm hb hdim
  let c' := fun (r : ℕ) (a b : Fin s) => if hr : r ∈ U then c (⟨r,hr⟩,a,b) else 0
  refine ⟨fun r => c' r.val, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hne
    funext j
    have ht := congrFun (congrFun (congrFun hz ⟨j.1.val,hu _ j.1.property⟩) j.2.1) j.2.2
    simpa only [c',dite_eq_left j.1.property,Pi.zero_apply] using ht
  · intro r a b
    change (c' _ a b).natDegree < q
    unfold c'
    split
    · exact hdeg _
    simpa using hq0
  · intro r hr a b
    simp [c',hr]
  intro u hu' v hv'
  let term (r : ℕ) := ∑ a : Fin s, ∑ b : Fin s,
    c' r a b * C ((u^q)^a.val * (v^q)^b.val) * hasseDeriv r (pair n u v)
  change ∑ r : Fin n, term r.val = 0
  rw [Fin.sum_univ_eq_sum_range term,← sum_subset (show U ⊆ range n from
    fun r hr => mem_range.mpr (hu r hr)) (f := term) (by
      intro r _ hr; simp [term,c',hr])]
  rw [Finset.sum_subtype U (fun _ => Iff.rfl : ∀ r, r ∈ U ↔ r ∈ U)]
  have hout := hzero (⟨u,hu'⟩,⟨v,hv'⟩)
  simpa only [term,c',dite_eq_left (Subtype.property _),A,x,z,Y,Z,Fintype.sum_prod_type,
    mul_assoc] using hout


open PaleyPair PaleyLimit.Pole

variable {N W : ℕ}

/-- Use the supported-order obstruction after imposing the sparsified
jet count. There is no parity hypothesis and no fixed ratio between d and q. -/
theorem curve [Fact p.Prime] [CharP K p] (hq : q = p^e)
    {d h : ℕ} (hpow : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hnq : n ≤ q) {S : Finset K} (hc : 2*n < S.card*h)
    (hs : 0 < s) (hsq : s ≤ q) {U : Finset ℕ} (ht : ∀ r ∈ U, r < n)
    (hu : U ⊆ J p n) (hbig : 3*h*h*cost p e s d < U.card*s)
    (he : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^q-z^q)^d)
    (hN : 0 < N) (hNq : N ≤ q) (hW : W ≤ n)
    (hA : Access p n N W) (hsize : q*s ≤ S.card*N) :
    ∃ F : K[X][X], F ≠ 0 ∧ PaleyCurve.xdeg F ≤ W ∧ F.natDegree ≤ s-1 ∧
      ∀ z ∈ S, F.evalEval z (z^q) = 0 := by
  by_contra! hm
  have hi : PoleIndependent S q W s := by
    apply PaleyPair.independent_of_no_curve
    intro F hx hy hs'
    by_contra hf
    obtain ⟨z,hz,hne⟩ := hm F hf hx hy
    exact hne (hs' _ hz)
  exact obstruction hq hN hNq hW hA hsize hu
    (dependence hpow hn hnq hc hs hsq ht hbig he) hi


end Sparse
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

/-- The first e digits of a proper fraction b/a in base p. -/
def truncRow (p a b e : ℕ) := b*p^e/a

def rowCount (p a b e : ℕ) := (J p (truncRow p a b e)).card

structure Proper (p a b : ℕ) : Prop where
  pos : 0 < b
  lt : b < a
  cop : a.Coprime p

theorem proper_of_div (hb : 0 < b) (hba : b < a) (he : 0 < e)
    (ha : a ∣ p^e+1) : Proper p a b := by
  have hc : (p^e+1).Coprime (p^e) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact ⟨hb,hba,(hc.of_dvd_left ha).of_dvd_right (dvd_pow_self _ he.ne')⟩

namespace Proper

variable (H : Proper p a b)
include H

lemma apos : 0 < a := H.pos.trans H.lt

lemma rem (i : ℕ) : 0 < b*p^i %  a := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hd := (H.cop.pow_right i).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz)
  exact H.lt.not_ge (Nat.le_of_dvd H.pos hd)

lemma tail (i : ℕ) : Proper p a (b*p^i %  a) :=
  ⟨H.rem i,Nat.mod_lt _ H.apos,H.cop⟩

lemma complement : Proper p a (a-b) :=
  ⟨Nat.sub_pos_of_lt H.lt,Nat.sub_lt H.apos H.pos,H.cop⟩

lemma small (i : ℕ) (hp : 0 < p) : truncRow p a b i < p^i := by
  apply (Nat.div_lt_iff_lt_mul H.apos).mpr
  rw [mul_comm (p^i)]
  exact Nat.mul_lt_mul_of_pos_right H.lt (pow_pos hp i)

lemma split (i m : ℕ) : truncRow p a b (i+m) =
    truncRow p a (b*p^i % a) m + p^m*truncRow p a b i := by
  unfold truncRow
  rw [pow_add,← mul_assoc]
  conv_lhs => rw [← Nat.mod_add_div (b*p^i) a,add_mul,mul_assoc a,
    mul_comm (b*p^i/a) (p^m),Nat.add_mul_div_left _ _ H.apos]

lemma div (i m : ℕ) (hp : 0 < p) : truncRow p a b (i+m)/p^m = truncRow p a b i := by
  rw [H.split, Nat.add_mul_div_left _ _ (pow_pos hp m),
    Nat.div_eq_of_lt ((H.tail i).small m hp),zero_add]

lemma mod (i m : ℕ) (hp : 0 < p) :
    truncRow p a b (i+m) % p^m = truncRow p a (b*p^i % a) m := by
  rw [H.split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((H.tail i).small m hp)]

lemma reserve (m t : ℕ) (ht : a*t ≤ p^m) : truncRow p a b m + t ≤ p^m := by
  apply Nat.le_of_mul_le_mul_left _ H.apos
  have hu := Nat.mul_le_mul_right (p^m) H.lt
  rw [mul_add]
  exact (Nat.add_le_add (Nat.mul_div_le _ _) ht).trans (by simpa [add_mul] using hu)

lemma mod_reserve (hp : 0 < p) (hi : i ≤ e) (hN : 0 < N)
    (ht : a*(h+N) ≤ p^i) :
    (truncRow p a b e + h) %  p^i + N ≤ p^i ∧
    (truncRow p a b e + h) / p^i = truncRow p a b (e-i) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm i u,H.split, Nat.add_sub_cancel,add_right_comm _ (p^i * _)]
  have hu := (H.tail u).reserve _ _ ht
  have hh : truncRow p a (b*p^u % a) i + h < p^i := by omega
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh,Nat.add_mul_div_left _ _ (pow_pos hp i),
    Nat.div_eq_of_lt hh,zero_add]
  omega

lemma lower (i : ℕ) : p^i ≤ a * (truncRow p a b i+1) := by
  have ht := Nat.mod_lt (b*p^i) H.apos
  have hd := Nat.div_add_mod (b*p^i) a
  have hu := Nat.le_mul_of_pos_left (p^i) H.pos
  unfold truncRow
  rw [mul_add,mul_one]
  omega

lemma complement_sum (i : ℕ) :
    truncRow p a b i + truncRow p a (a-b) i + 1 = p^i := by
  have ha := H.apos
  have hb := H.rem i
  have hmod := Nat.mod_lt (b*p^i) ha
  have hu : (a-b)*p^i + b*p^i = a*p^i := by
    rw [← add_mul,Nat.sub_add_cancel H.lt.le]
  have h₁ := Nat.div_add_mod (b*p^i) a
  have h₂ := Nat.div_add_mod ((a-b)*p^i) a
  have hv := Nat.mod_lt ((a-b)*p^i) ha
  have he : a * (truncRow p a b i + truncRow p a (a-b) i) < a*p^i := by
    unfold truncRow
    rw [mul_add]
    omega
  have hh : a*p^i < a * (truncRow p a b i + truncRow p a (a-b) i + 2) := by
    unfold truncRow
    rw [mul_add,mul_add]
    omega
  have := Nat.lt_of_mul_lt_mul_left he
  have := Nat.lt_of_mul_lt_mul_left hh
  omega

lemma truncRow_eq (hc : a*c = p^e+1) : truncRow p a b e + 1 = b*c := by
  have hh : b*p^e+b = b*c*a := by
    calc
      _ = b*(a*c) := by rw [hc]; ring
      _ = _ := by ring
  have h₀ := H.pos
  have h₁ := H.lt
  have h₂ := Nat.div_add_mod (b*p^e) a
  have h₃ := Nat.mod_lt (b*p^e) H.apos
  have hu : b*p^e/a < b*c := (Nat.div_lt_iff_lt_mul H.apos).mpr (by omega)
  have hv : b*c < b*p^e/a+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := a)
    rw [add_mul,mul_comm (b*p^e/a)]
    omega
  unfold truncRow
  omega

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

variable [Fact p.Prime]

theorem J_zero : 0 ∈ J p n := mem_J.mpr (by
  rw [Nat.choose_zero_right];exact (Fact.out : p.Prime).not_dvd_one)

lemma J_empty_row : (J p 0).card = 1 := by
  have he : J p 0 = {0} := by
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => Nat.eq_zero_of_le_zero (J_le hz),fun hz => hz.symm ▸ J_zero⟩
  rw [he,card_singleton]

lemma J_rec (p n : ℕ) [Fact p.Prime] :
    (J p n).card = (n % p+1)*(J p (n/p)).card := by
  simpa only [Nat.mod_add_div] using J_card_block (m := n/p)
    (Nat.mod_lt n (Fact.out : p.Prime).pos)

lemma J_parts (n i : ℕ) :
    (J p n).card = (J p (n % p^i)).card * (J p (n/p^i)).card := by
  induction i generalizing n with
  | zero => rw [pow_zero,Nat.mod_one,Nat.div_one,J_empty_row,one_mul]
  | succ i ih =>
    rw [J_rec p n,J_rec p (n % p^(i+1)),Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),
      pow_succ,Nat.mod_mul_left_div_self, mul_comm (p^i) p,
      ← Nat.div_div_eq_div_mul,ih (n/p),mul_assoc]

lemma J_small (hn : n < p) : (J p n).card = n+1 := by
  rw [J_rec,Nat.mod_eq_of_lt hn,Nat.div_eq_of_lt hn,J_empty_row,mul_one]

lemma count_pos (p a b i : ℕ) [Fact p.Prime] : 0 < rowCount p a b i :=
  card_pos.mpr ⟨0,J_zero⟩

namespace Proper

variable (H : Proper p a b)
include H

lemma digit_rec (i : ℕ) :
    rowCount p a b (i+1) = (truncRow p a (b*p^i % a) 1 + 1) * rowCount p a b i := by
  unfold rowCount
  have hp := (Fact.out : p.Prime).pos
  have hl := (H.tail i).small 1 hp
  rw [pow_one] at hl
  rw [H.split,pow_one,J_card_block hl]

lemma cat (i m : ℕ) :
    rowCount p a b (i+m) = rowCount p a b i * rowCount p a (b*p^i % a) m := by
  have hp := (Fact.out : p.Prime).pos
  unfold rowCount
  rw [J_parts _ m,H.mod _ _ hp,H.div _ _ hp,mul_comm]

omit [Fact p.Prime] in
lemma undo (hm : a ∣ p^m+1) : b*p^m %  a = a-b := by
  obtain ⟨c,hc⟩ := hm
  have he := H.truncRow_eq hc.symm
  have h₁ := Nat.div_add_mod (b*p^m) a
  have hh : a*(truncRow p a b m+1) = b*p^m+b := by
    rw [he,← mul_assoc,mul_comm a b,mul_assoc,← hc,mul_add,mul_one]
  rw [mul_add,mul_one,truncRow] at hh
  omega

lemma double_block (hm : a ∣ p^m+1) (n : ℕ) :
    rowCount p a b (m+(m+n)) =
    rowCount p a b m * rowCount p a (a-b) m * rowCount p a b n := by
  rw [H.cat,H.undo hm,H.complement.cat,H.complement.undo hm,
    Nat.sub_sub_self H.lt.le, mul_assoc]

lemma period (hm : a ∣ p^m+1) (n r : ℕ) :
    rowCount p a b ((2*m)*n+r) =
    (rowCount p a b m * rowCount p a (a-b) m)^n * rowCount p a b r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*m*(n+1)+r = m+(m+(2*m*n+r)) by ring,H.double_block hm,ih,
      pow_succ',← mul_assoc]

omit [Fact p.Prime] in
lemma extremes (i : ℕ) :
    let u := truncRow p a (b*p^i % a) 1
    let v := truncRow p a ((a-b)*p^i % a) 1
    u+v+1 = p := by
  have hi := H.complement_sum i
  have hj := H.complement_sum (i+1)
  rw [H.split,H.complement.split,pow_one,pow_succ'] at hj
  dsimp
  linarith only [hj,congrArg (p * ·) hi]

lemma paired (i : ℕ) :
    p * (rowCount p a b i * rowCount p a (a-b) i) ≤
      rowCount p a b (i+1) * rowCount p a (a-b) (i+1) := by
  rw [H.digit_rec,H.complement.digit_rec,mul_mul_mul_comm]
  apply Nat.mul_le_mul_right
  have h := H.extremes i
  dsimp at h
  nlinarith

lemma many (hp : 3 ≤ p) (hb : 2*b ≤ a) (hu : a ≤ 3*b)
    (hm : 0 < m) :
    p^m < rowCount p a b m * rowCount p a (a-b) m := by
  induction m with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · have hp₀ := (Fact.out : p.Prime).pos
      have h₁ := H.small 1 hp₀
      have h₂ := H.complement.small 1 hp₀
      have he := H.complement_sum 1
      have hh : 0 < truncRow p a b 1 := Nat.div_pos (by rw [pow_one];nlinarith) H.apos
      have hv : 0 < truncRow p a (a-b) 1 := by
        have h₀ := H.lt
        exact Nat.div_pos (by rw [pow_one];nlinarith [Nat.sub_add_cancel h₀.le]) H.apos
      rw [pow_one] at h₁ h₂ he
      rw [zero_add,pow_one,rowCount,rowCount,J_small h₁,J_small h₂]
      nlinarith
    rw [pow_succ']
    exact (Nat.mul_lt_mul_of_pos_left (ih hi) (by omega)).trans_le (H.paired i)

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Sparse

lemma J_step (p n : ℕ) [Fact p.Prime] :
    (J p (n+1)).card ≤ 2*(J p n).card := by
  have h : J p (n+1) ⊆ J p n ∪ (J p n).image Nat.succ := by
    intro x hx
    cases x with
    | zero => exact mem_union_left _ J_zero
    | succ x =>
      rw [mem_union]
      by_cases hi : x ∈ J p n
      · exact Or.inr (mem_image.mpr ⟨x,hi,rfl⟩)
      left
      rw [mem_J] at *
      intro hd
      exact hx (by rw [Nat.choose_succ_succ];exact dvd_add (not_not.mp hi) hd)
  exact (card_le_card h).trans ((card_union_le ..).trans (by
    rw [two_mul];exact Nat.add_le_add_left card_image_le _))

lemma sum_simple (p n : ℕ) : (sums p n).card ≤ 2*n+1 := by
  have h : sums p n ⊆ range (2*n+1) := by
    intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sums.mp hz
    rw [mem_range]
    have := J_le hi
    have := J_le hj
    omega
  simpa only [card_range] using card_le_card h

lemma sum_rec (p n : ℕ) [Fact p.Prime] :
    (sums p n).card ≤ (2*(n % p)+1)*(sums p (n/p)).card := by
  let f : ℕ × ℕ → ℕ := fun z => z.1+p*z.2
  have h : sums p n ⊆ ((range (2*(n % p)+1)) ×ˢ (sums p (n/p))).image f := by
    intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sums.mp hz
    obtain ⟨hi,h₁⟩ := J_split.mp hi
    obtain ⟨hj,h₂⟩ := J_split.mp hj
    refine mem_image.mpr ⟨(i % p+j % p,i/p+j/p),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_sums.mpr ⟨_,h₁,_,h₂,rfl⟩⟩,?_⟩
    simp only [f,mul_add]
    have := Nat.mod_add_div i p
    have := Nat.mod_add_div j p
    omega
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_product,card_range]))

/-- The three possible totals in an active binary digit cost less than
the eight-fifths power of the number of submasks. -/
theorem binary_count (n : ℕ) : (sums 2 n).card^5 ≤ (J 2 n).card^8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [J_empty_row,one_pow]
      exact (Nat.pow_le_pow_left (sum_simple 2 0) 5)
    refine (Nat.pow_le_pow_left (sum_rec 2 n) 5).trans ?_
    rw [J_rec 2 n,mul_pow,mul_pow]
    apply Nat.mul_le_mul _ (ih _ (Nat.div_lt_self hn (by decide)))
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> rw [h] <;> decide

namespace Proper

variable (H : Proper 2 a b)
include H

lemma paired_two (e : ℕ) :
    rowCount 2 a b e * rowCount 2 a (a-b) e = 2^e := by
  induction e with
  | zero =>
    simp only [pow_zero,rowCount,truncRow,mul_one,Nat.div_eq_of_lt H.lt,
      Nat.div_eq_of_lt H.complement.lt,J_empty_row]
  | succ i ih =>
    rw [H.digit_rec,H.complement.digit_rec,mul_mul_mul_comm,ih,pow_succ']
    have ht := H.extremes i
    dsimp at ht
    congr 1
    have hz : truncRow 2 a (b*2^i % a) 1 = 0 ∨ truncRow 2 a ((a-b)*2^i % a) 1 = 0 := by omega
    rcases hz with hz|hz <;> rw [hz] <;> simp <;> omega

lemma binary_bounds (hm : 0 < m) (hd : a ∣ 2^m+1) (e : ℕ) :
    2^e ≤ 2^(2*m)*(rowCount 2 a b e)^2 ∧
      (rowCount 2 a b e)^2 ≤ 2^(2*m)*2^e := by
  let r := e % (2*m)
  let t := e/(2*m)
  have he : e = 2*m*t+r := (Nat.div_add_mod e (2*m)).symm
  have hr : r < 2*m := Nat.mod_lt _ (by omega)
  have h₁ := count_pos 2 a b r
  have h₂ : rowCount 2 a b r ≤ 2^r := by
    have := H.paired_two r
    rw [← this]
    exact Nat.le_mul_of_pos_right _ (count_pos ..)
  have hr' : 2^r ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) hr.le
  conv in rowCount 2 a b e => rw [he,H.period hd,H.paired_two]
  simp only [he,H.period hd,H.paired_two,mul_pow,pow_add]
  rw [show ((2^m)^t)^2 = 2^(2*m*t) by rw [← pow_mul,← pow_mul];congr 1;ring]
  constructor
  · rw [mul_left_comm (2^(2*m))]
    exact Nat.mul_le_mul_left _ (hr'.trans (Nat.le_mul_of_pos_right _ (pow_pos h₁ 2)))
  rw [mul_left_comm (2^(2*m)),sq (rowCount 2 a b r)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (h₂.trans hr') h₂)

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Sparse

lemma layer_max (p e s d : ℕ) :
    ∃ i ≤ e, cost p e s d ≤ (5*(e+2)) * max s (layer p s d i) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (e+1)) (layer p s d)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let L := max s (layer p s d i)
  have hu : s ≤ L := le_max_left ..
  have hn : ∑ j ∈ range (e+1), layer p s d j ≤ (e+1)*L := by
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s := range (e+1)) (fun j hj => (hm j hj).trans (le_max_right s _))
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),?_⟩
  change s + 4 * _ ≤ 5*(e+2)*L
  linarith only [hn,hu,Nat.zero_le (e*L),Nat.zero_le L]

theorem crude {d : ℕ} (hp : 0 < p) (h : d ≤ p^e) (hs : s ≤ p^e) :
    cost p e s d ≤ 15*(e+2)*p^e := by
  obtain ⟨i,hi,hh⟩ := layer_max p e s d
  have hx : layer p s d i ≤ 3*p^e := calc
    _ ≤ p^i * (2*(d/p^i)+1) :=
      Nat.mul_le_mul (min_le_right _ _) (sum_simple ..)
    _ ≤ _ := by linarith only [h,Nat.mul_div_le d (p^i),Nat.pow_le_pow_right hp hi]
  exact hh.trans ((Nat.mul_le_mul_left _ (max_le (by omega : s ≤ 3*p^e) hx)).trans_eq (by ring))

def penalty (m : ℕ) := (4*2^(2*m))^4

namespace Proper

variable (H : Proper 2 a b)
include H

lemma upper_shift (hm : 0 < m) (hd : a ∣ 2^m+1) (hi : i ≤ e) :
    (J 2 ((truncRow 2 a b e + 1) / 2^i)).card^2 ≤
       4*2^(2*m)*2^(e-i) := by
  have hdiv : truncRow 2 a b e / 2^i = truncRow 2 a b (e-i) := by
    convert H.div (e-i) i (by decide) using 2
    rw [Nat.sub_add_cancel hi]
  have hu : (J 2 ((truncRow 2 a b e + 1) / 2^i)).card ≤ 2*rowCount 2 a b (e-i) := by
    have hle : (truncRow 2 a b e + 1) / 2^i ≤ truncRow 2 a b (e-i)+1 := by
      rw [← hdiv]
      exact (Nat.div_le_div_right (Nat.add_le_add_left (Nat.one_le_pow i 2 (by decide)) _)).trans_eq
        (by rw [Nat.add_div_right _ (show 0 < 2^i by positivity)])
    have hg : truncRow 2 a b (e-i) ≤ (truncRow 2 a b e + 1) / 2^i :=
      hdiv ▸ Nat.div_le_div_right (Nat.le_succ _)
    rcases Nat.eq_or_lt_of_le hg with he|he
    · rw [← he,rowCount]; omega
    rw [hle.antisymm he]
    exact J_step ..
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (H.binary_bounds hm hd _).2

lemma binary_layer (hm : 0 < m) (hd : a ∣ 2^m+1) (hi : i ≤ e) (s : ℕ) :
    (layer 2 s (truncRow 2 a b e+1) i)^5 ≤ penalty m * s * (2^e)^4 := by
  let L := min s (2^i)
  let n := (truncRow 2 a b e+1)/2^i
  have hl : L^5 ≤ s * (2^i)^4 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (min_le_left ..) (Nat.pow_le_pow_left (min_le_right ..) _)
  have hu : (sums 2 n).card^5 ≤ (4*2^(2*m)*2^(e-i))^4 := calc
    _ ≤ (J 2 n).card^8 := binary_count _
    _ = ((J 2 n).card^2)^4 := pow_mul _ 2 4
    _ ≤ _ := Nat.pow_le_pow_left (H.upper_shift hm hd hi) _
  rw [layer,mul_pow]
  refine (Nat.mul_le_mul hl hu).trans_eq ?_
  rw [mul_pow (4*2^(2*m)),show 2^e = 2^i*2^(e-i) by rw [← pow_add,Nat.add_sub_of_le hi],
    mul_pow (2^i),penalty]
  ring

theorem binary_cost (hm : 0 < m) (hd : a ∣ 2^m+1) (hs : s ≤ (2^e).sqrt) :
    (cost 2 e s (truncRow 2 a b e+1))^10 ≤
      (5*(e+2))^10 * (penalty m)^2 * (2^e)^9 := by
  obtain ⟨i,hi,hu⟩ := layer_max 2 e s (truncRow 2 a b e+1)
  have hle : s^5 ≤ penalty m * s * (2^e)^4 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by unfold penalty; positivity))
      (Nat.pow_le_pow_left (hs.trans (Nat.sqrt_le_self _)) _)
  have hx := H.binary_layer hm hd hi s
  have hz : max s (layer 2 s (truncRow 2 a b e+1) i) ^5 ≤ penalty m * s * (2^e)^4 := by
    rcases max_choice s (layer 2 s (truncRow 2 a b e+1) i) with h|h
    · rwa [h]
    rwa [h]
  have hh : s^2 ≤ 2^e := by rw [sq]; exact Nat.le_sqrt.mp hs
  refine (Nat.pow_le_pow_left hu 10).trans ?_
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show 10 = 5*2 by decide,pow_mul]
  refine (Nat.pow_le_pow_left hz 2).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hh).trans_eq (by ring))

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Filter Sparse

/-- Work with the integer inequalities after a single real limit. -/
lemma exp_gain (k B : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    ∀ᶠ i : ℕ in atTop, B*i^k*x^i < y^i := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hh : 1 < (y:ℝ)/x := (one_lt_div hx').mpr (by exact_mod_cast hxy)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hh).const_mul (B:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hi
  change (B:ℝ) * ((i:ℝ)^k / ((y:ℝ)/x)^i) < 1 at hi
  rw [← mul_div_assoc,div_lt_one (pow_pos (by positivity) _),div_pow,
    lt_div_iff₀ (pow_pos hx' _)] at hi
  exact_mod_cast hi

lemma shift_gain (k B x : ℕ) (hx : 1 < x) :
    ∀ᶠ i : ℕ in atTop, B*(i+2)^k < x^i := by
  filter_upwards [exp_gain k (B*3^k) (by decide : 0 < 1) hx,eventually_ge_atTop 1] with i hi hi'
  rw [one_pow,mul_one,mul_assoc,← mul_pow] at hi
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hi

namespace Proper

variable (H : Proper p a b) [Fact p.Prime]
include H

theorem odd_gain (hp : 3 ≤ p) (hb : 2*b ≤ a) (hu : a ≤ 3*b)
    (hm : 0 < m) (hd : a ∣ p^m+1) (B : ℕ) :
    ∀ᶠ e : ℕ in atTop, B*(e+2)^2*p^e < (rowCount p a b e)^2 := by
  let R := rowCount p a b m * rowCount p a (a-b) m
  have hpow : p^(2*m) < R^2 := by
    rw [mul_comm 2,pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr (H.many hp hb hu hm)
  have hx : 0 < p^(2*m) := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (exp_gain 2 (B*(4*m+2)^2*p^(2*m)) hx hpow)
  filter_upwards [eventually_ge_atTop ((M+1)*(2*m))] with e he
  let n := e/(2*m)
  let r := e % (2*m)
  have hn : M+1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr he
  have hr : r < 2*m := Nat.mod_lt _ (by omega)
  have heq : e = 2*m*n+r := (Nat.div_add_mod e (2*m)).symm
  have hle : e+2 ≤ (4*m+2)*n := by nlinarith
  have hrp : p^r ≤ p^(2*m) := Nat.pow_le_pow_right (by omega) hr.le
  have hcnt : R^n ≤ rowCount p a b e := by
    calc
      _ ≤ R^n * rowCount p a b r := Nat.le_mul_of_pos_right _ (count_pos ..)
      _ = rowCount p a b (2*m*n+r) := (H.period hd n r).symm
      _ = _ := by rw [← heq]
  have hep : p^e ≤ (p^(2*m))^n * p^(2*m) := by
    rw [← pow_mul]
    exact (show p^e = p^(2*m*n)*p^r by rw [← pow_add,← heq]).le.trans
      (Nat.mul_le_mul_left _ hrp)
  calc
    _ ≤ B*((4*m+2)*n)^2*((p^(2*m))^n * p^(2*m)) := by gcongr
    _ = B*(4*m+2)^2*p^(2*m)*n^2*(p^(2*m))^n := by ring
    _ < (R^2)^n := hM n (by omega)
    _ = (R^n)^2 := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hcnt _

lemma shift_cost (hh : 0 < h) (hi : a*(h+1) ≤ p^i) (he : i ≤ e) :
    rowCount p a b e ≤ (p^i*2)*(orders p (truncRow p a b e+h)).card := by
  let D := truncRow p a b e
  have hp := (Fact.out : p.Prime).pos
  have hv := H.mod_reserve hp he (by decide : 0 < 1) hi
  have heq : D / p^i = (D+h) / p^i := by
    rw [hv.2]
    exact (show D / p^i = truncRow p a b (e-i) from by
      convert H.div (e-i) i hp using 2
      rw [Nat.sub_add_cancel he])
  have hr : (J p (D %  p^i)).card ≤ p^i := calc
    _ ≤ (range (D %  p^i+1)).card := card_filter_le ..
    _ ≤ _ := by rw [card_range];exact Nat.mod_lt _ (by positivity)
  change (J p D).card ≤ p^i * 2 * (orders p (D+h)).card
  rw [J_parts D i,heq,mul_assoc]
  exact Nat.mul_le_mul hr ((shrink p (D+h) i).trans (orders_lb (by omega)))

lemma eventual_shift (hh : 0 < h) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ e : ℕ in atTop,
      rowCount p a b e ≤ C*(orders p (truncRow p a b e+h)).card := by
  have hp := (Fact.out : p.Prime).one_lt
  let i := Nat.clog p (a*(h+1))
  refine ⟨p^i*2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop i] with e he
  exact H.shift_cost hh (Nat.le_pow_clog hp _) he

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Filter Sparse

lemma root_bound {q : ℕ} (hq : 0 < q) : q ≤ 4*q.sqrt^2 := by
  have h : 1 ≤ q.sqrt := Nat.le_sqrt.mpr hq
  nlinarith [Nat.lt_succ_sqrt q]

private lemma odd_room {w t R C L B : ℕ} (hq : 0 < q) (hw : q ≤ 4*w^2)
    (ht : t ≤ C*R)
    (hg : (4*(B*15*C)^2)*(e+2)^2*q < t^2)
    (hl : L ≤ 15*(e+2)*q) : B*L < w*R := by
  apply Nat.lt_of_mul_lt_mul_right (a := C)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  calc
    _ ≤ 4*(B*(15*(e+2)*q)*C)^2 := by gcongr
    _ = ((4*(B*15*C)^2)*(e+2)^2*q)*q := by ring
    _ < t^2*q := Nat.mul_lt_mul_of_pos_right hg hq
    _ ≤ (C*R)^2*(4*w^2) := by gcongr
    _ = _ := by ring

private lemma even_room {w t R C L B A : ℕ} (hq : 0 < q) (hw : q ≤ 4*w^2)
    (ht : t ≤ C*R) (ht' : q ≤ A*t^2)
    (hg : (4*A)^5*(C*B*5)^10*(penalty m)^2*(e+2)^10 < q)
    (hl : L^10 ≤ (5*(e+2))^10 * (penalty m)^2 * q^9) : B*L < w*R := by
  have hu : q^2 ≤ 4*A*C^2*(w*R)^2 := calc
    _ ≤ 4*w^2*(A*(C*R)^2) := by
      rw [sq q]
      exact Nat.mul_le_mul hw (ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)))
    _ = _ := by ring
  apply (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := (4*A*C^2)^5)
  calc
    _ ≤ (4*A*C^2)^5 * (B^10 * ((5*(e+2))^10 * (penalty m)^2 * q^9)) := by
      rw [mul_pow B L]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
    _ = (4*A)^5*(C*B*5)^10*(penalty m)^2*(e+2)^10 * q^9 := by
      rw [mul_pow (4*A),← pow_mul,mul_pow 5,mul_pow (C*B),mul_pow C B,show 2*5=10 by decide]
      simp only [mul_assoc,mul_left_comm,mul_comm]
    _ < q * q^9 := Nat.mul_lt_mul_of_pos_right hg (by positivity)
    _ = (q^2)^5 := by ring
    _ ≤ (4*A*C^2*(w*R)^2)^5 := Nat.pow_le_pow_left hu _
    _ = _ := by rw [mul_pow,← pow_mul]

/-- For each bounded characteristic all sufficiently long rows have
the same linear rank comparison throughout the square-root window. -/
theorem Proper.long_gain [Fact p.Prime] (H : Proper p a b)
    (hb : 2*b ≤ a) (hu : a ≤ 3*b) (hm : 0 < m) (hd : a ∣ p^m+1)
    (hh : 0 < h) (B : ℕ) :
    ∀ᶠ e : ℕ in atTop, ∀ s ≤ (p^e).sqrt,
      B * cost p e s (truncRow p a b e+1) <
        (p^e).sqrt * (orders p (truncRow p a b e+h)).card := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨C,_,hrow⟩ := H.eventual_shift hh
  rcases hp.eq_two_or_odd with rfl|hodd
  · have he := shift_gain 10 ((4*2^(2*m))^5*(C*B*5)^10*(penalty m)^2) 2 (by decide)
    filter_upwards [hrow,he] with e ht hg
    intro s hs
    exact even_room (by positivity) (root_bound (by positivity)) ht (H.binary_bounds hm hd e).1
      hg (H.binary_cost hm hd hs)
  have h₃ : 3 ≤ p := by have := hp.two_le; omega
  filter_upwards [hrow, H.odd_gain h₃ hb hu hm hd (4*(B*15*C)^2)] with e ht hg
  intro s hs
  exact odd_room (by positivity) (root_bound (by positivity)) ht hg
    (crude hp.pos (H.small _ hp.pos) (hs.trans (Nat.sqrt_le_self _)))

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Filter Sparse PaleyLimit.Pole

/-- A common interface for large digits and for long rows. -/
def Fits (p e a b h L : ℕ) : Prop :=
  ∃ s W : ℕ, 0 < s ∧ s ≤ W ∧ L*W ≤ (p^e).sqrt ∧
    Access p (truncRow p a b e+h) (h*s) W ∧
    3*h*h*cost p e s (truncRow p a b e+1) <
      (orders p (truncRow p a b e+h)).card*s

def width (a h : ℕ) := 2*a*h+h

lemma reserve_width (_ha : 0 < a) (hh : 0 < h) (hs : 0 < s) :
    a*(h+h*s)+h*s ≤ width a h*s ∧ s ≤ width a h*s := by
  have hle := Nat.le_mul_of_pos_right (a*h) hs
  unfold width
  constructor
  · linarith only [hle]
  exact Nat.le_mul_of_pos_left _ (by omega)

namespace Proper

variable [Fact p.Prime] (H : Proper p a b)
include H

lemma wide (hh : 0 < h) (hs : 0 < s)
    (hsize : p*(width a h*s) ≤ p^e) :
    Access p (truncRow p a b e+h) (h*s) (p*(width a h*s)) := by
  right
  let t := a*(h+h*s)
  have ha := H.apos
  have ht : 1 < t := by
    have := Nat.le_mul_of_pos_left (h+h*s) ha
    have := Nat.mul_pos hh hs
    unfold t; omega
  have hp := (Fact.out : p.Prime).one_lt
  have hle := (reserve_width ha hh hs).1
  have hx : t ≤ p^e :=
    (show t ≤ width a h*s by unfold t;omega).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < p)).trans hsize)
  let i := Nat.clog p t
  have hi : i ≤ e := (Nat.clog_le_iff_le_pow hp).mpr hx
  have hg : t ≤ p^i := Nat.le_pow_clog hp _
  refine ⟨i,?_,(H.mod_reserve (by omega) hi (Nat.mul_pos hh hs) hg).1⟩
  have hu : p^i ≤ t*p := by
    rw [show p^i = p^i.pred * p by
      rw [← pow_succ,show i.pred+1=i from Nat.succ_pred_eq_of_pos (Nat.clog_pos hp ht)]]
    exact Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self p ht).le
  exact (Nat.add_le_add hu (Nat.le_mul_of_pos_right _ (by omega : 0 < p))).trans
    (by rw [← add_mul,mul_comm _ p];exact Nat.mul_le_mul_left _ hle)

lemma narrow (he : 0 < e) (hh : 0 < h) (hs : 0 < s) (hsize : width a h*s ≤ p) :
    Access p (truncRow p a b e+h) (h*s) (width a h*s) := by
  left
  have hp := (Fact.out : p.Prime).pos
  have hb := (reserve_width H.apos hh hs).1
  have ht : a*(h+h*s) ≤ p := by omega
  have hu := H.mod_reserve hp he (Nat.mul_pos hh hs) (by rw [pow_one];exact ht)
  rw [pow_one] at hu
  have hN : h*s ≤ (truncRow p a b e+h) % p := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [add_comm 1 r,H.split,pow_one,add_right_comm _ (p * _),
      Nat.add_mul_mod_self_left]
    have h₁ := (H.tail r).reserve 1 _ (by rw [pow_one]; exact ht)
    have h₂ := (H.tail r).lower 1
    rw [pow_one] at h₁ h₂
    rw [Nat.mod_eq_of_lt (by have := Nat.mul_pos hh hs;omega)]
    have ha : h*s ≤ truncRow p a (b*p^r % a) 1+1 := by
      apply Nat.le_of_mul_le_mul_left _ H.apos
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans (ht.trans h₂)
    omega
  have hsmall : h*s ≤ a*(h+h*s) :=
    (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ H.apos)
  exact ⟨by omega,hN,hu.1⟩

theorem fits_long {L : ℕ} (hL : 0 < L) (hh : 0 < h)
    (hb : 2*b ≤ a) (hu : a ≤ 3*b) (hm : 0 < m) (hd : a ∣ p^m+1) :
    ∀ᶠ e : ℕ in atTop, Fits p e a b h L := by
  let D := L*(p*width a h)
  have hp := (Fact.out : p.Prime).pos
  have ha := H.apos
  have hD : 0 < D := by unfold D width;positivity
  have hsoon : ∀ᶠ e : ℕ in atTop, D ≤ (p^e).sqrt := by
    filter_upwards [eventually_ge_atTop (D*D)] with e he
    exact Nat.le_sqrt.mpr (he.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  filter_upwards [hsoon,H.long_gain hb hu hm hd hh (2*D*(3*h*h))] with e he hgain
  let w := (p^e).sqrt
  let s := w/D
  let W := p*(width a h*s)
  have hs : 0 < s := Nat.div_pos he hD
  have hs' : s ≤ W := (reserve_width ha hh hs).2.trans (Nat.le_mul_of_pos_left _ hp)
  have hw : L*W ≤ w := by
    rw [show L*W = D*s by unfold W D;ring]
    exact Nat.mul_div_le _ _
  have hw' : W ≤ w := (Nat.le_mul_of_pos_left W hL).trans hw
  refine ⟨s,W,hs,hs',hw,H.wide hh hs (hw'.trans (Nat.sqrt_le_self _)),?_⟩
  have hle : w ≤ 2*D*s := by
    have heq := Nat.div_add_mod w D
    have hlt := Nat.mod_lt w hD
    have hh' := Nat.le_mul_of_pos_right D hs
    rw [show 2*D*s = 2*(D*s) by ring]
    unfold s at *
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2*D)
  rw [← mul_assoc (2*D)]
  exact (hgain s (hs'.trans hw')).trans_le ((Nat.mul_le_mul_right _ hle).trans_eq (by ring))

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Filter Sparse PaleyLimit.Pole

lemma three_at (he : 0 < e) : e+2 ≤ 3^e := by
  induction e with
  | zero => omega
  | succ i ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · decide
    have := ih hi
    omega

def largeS (a h e : ℕ) := 100*h*h*(e+2)*a^e

def cutoff (a h L : ℕ) := (L*width a h*(100*h*h)*3*a)^6 + a*(h+1)

lemma fit_power {X L : ℕ} (he : 0 < e) (hL : L = X*width a h*(100*h*h)*3*a) :
    X*(width a h*largeS a h e) ≤ L^e := by
  rw [hL,mul_pow,mul_pow,largeS,← mul_assoc,← mul_assoc,
    ← mul_assoc (X*width a h),← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
    (three_at he))

lemma boost {B t : ℕ} (hp : 0 < p) (hcut : B^6 ≤ p) (ht : t ≤ B^e) : t ≤ (p^e).sqrt ∧
      (e ≤ 2 → t ≤ p) ∧ (2 < e → p*t ≤ (p^e).sqrt) := by
  have hle : t^6 ≤ p^e := calc
    _ ≤ (B^e)^6 := Nat.pow_le_pow_left ht _
    _ = (B^6)^e := by rw [← pow_mul,← pow_mul,mul_comm e]
    _ ≤ _ := Nat.pow_le_pow_left hcut _
  have hweak : t^2 ≤ p^e := by
    rcases Nat.eq_zero_or_pos t with rfl|ht'
    · simp
    exact (Nat.pow_le_pow_right ht' (by decide : 2 ≤ 6)).trans hle
  refine ⟨Nat.le_sqrt.mpr (by rwa [← sq]),?_,?_⟩
  · intro he'
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact hweak.trans (Nat.pow_le_pow_right hp he')
  intro he'
  apply Nat.le_sqrt.mpr
  rw [← sq]
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = p^6*t^6 := by rw [← pow_mul,mul_pow]
    _ ≤ p^6*p^e := Nat.mul_le_mul_left _ hle
    _ ≤ _ := by rw [← pow_add,← pow_mul];exact Nat.pow_le_pow_right hp (by omega)

namespace Proper

variable [Fact p.Prime] (H : Proper p a b)
include H

lemma tall (e : ℕ) : p^e ≤ a^e*rowCount p a b e := by
  induction e with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact count_pos p a b 0
  | succ i ih =>
    have hh := (H.tail i).lower 1
    rw [pow_one] at hh
    rw [pow_succ' p,pow_succ' a,H.digit_rec,mul_mul_mul_comm]
    exact Nat.mul_le_mul hh ih

lemma shifted (he : 0 < e) (hh : 0 < h) (hp : a*(h+1) ≤ p) :
    p^e ≤ 2*a^e*(orders p (truncRow p a b e+h)).card := by
  have hp' := (Fact.out : p.Prime).pos
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
  have ht := (H.tail i).reserve 1 _ (by rw [pow_one];exact hp)
  rw [pow_one] at ht
  have hv : rowCount p a b (1+i) ≤ (J p (truncRow p a b (1+i)+h)).card := by
    rw [add_comm 1 i,H.digit_rec,H.split,pow_one,add_right_comm _ (p*_),
      J_card_block (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (H.tall _).trans ((Nat.mul_le_mul_left _ (hv.trans (orders_lb (by omega)))).trans_eq
    (by ring))

theorem fits_large {L : ℕ} (hL : 0 < L) (hh : 0 < h) (he : 0 < e)
    (hp : cutoff a h L ≤ p) : Fits p e a b h L := by
  have hp' := (Fact.out : p.Prime).pos
  have ha := H.apos
  let s := largeS a h e
  let W := width a h*s
  have hs : 0 < s := by unfold s largeS;positivity
  have hw : s ≤ W := (reserve_width ha hh hs).2
  have hsA : a*(h+1) ≤ p := by unfold cutoff at hp;omega
  have hm : (L*width a h*(100*h*h)*3*a)^6 ≤ p := by unfold cutoff at hp;omega
  obtain ⟨hW,h₁,h₂⟩ := boost hp' hm (fit_power he rfl)
  have ht := (Nat.le_mul_of_pos_left W hL).trans hW
  have hsq := hw.trans (ht.trans (Nat.sqrt_le_self _))
  have hg : 3*h*h*cost p e s (truncRow p a b e+1) <
      (orders p (truncRow p a b e+h)).card*s := by
    have hu := crude hp' (H.small e hp') hsq
    have hl := H.shifted he hh hsA
    apply Nat.lt_of_mul_lt_mul_left (a := 2*a^e)
    calc
      _ ≤ 2*a^e*(3*h*h*(15*(e+2)*p^e)) := by gcongr
      _ = 90*(h*h*(e+2)*a^e*p^e) := by ring
      _ < 100*(h*h*(e+2)*a^e*p^e) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = p^e*s := by unfold s largeS; ring
      _ ≤ _ := (Nat.mul_le_mul_right s hl).trans_eq (by ring)
  rcases le_or_gt e 2 with he'|he'
  · exact ⟨s,W,hs,hw,hW,H.narrow he hh hs ((Nat.le_mul_of_pos_left W hL).trans (h₁ he')),hg⟩
  have hb : L*(p*W) ≤ (p^e).sqrt := by rw [mul_left_comm];exact h₂ he'
  exact ⟨s,p*W,hs,hw.trans (Nat.le_mul_of_pos_left _ hp'),hb,H.wide hh hs
    (((Nat.le_mul_of_pos_left _ hL).trans hb).trans (Nat.sqrt_le_self _)),hg⟩

end Proper

end Digits
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Digits

open Finset PaleyDigits PaleyLimit.Sizes

variable {p a b c i j m n h N e q s : ℕ}

open Filter Sparse PaleyLimit.Pole

/-- A single field order threshold for all prime bases and exponents.
For a bounded base only one admissible exponent is needed to supply a
period. The large-base case has no residual dependence on the exponent. -/
theorem fits {L : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hL : 0 < L) :
    ∀ᶠ q : ℕ in atTop, ∀ p e : ℕ, p.Prime → 0 < e → p^e=q →
      a ∣ q+1 → Fits p e a (a/2) h L := by
  have fixed (p : ℕ) : ∀ᶠ q : ℕ in atTop, ∀ e : ℕ, p.Prime → 0 < e → p^e=q →
      a ∣ q+1 → Fits p e a (a/2) h L := by
    by_cases hp : p.Prime
    case neg => exact Eventually.of_forall fun _ _ h' => False.elim (hp h')
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases H : ∃ m : ℕ, 0 < m ∧ a ∣ p^m+1
    case neg =>
      exact Eventually.of_forall fun _ e _ he heq hd =>
        False.elim (H ⟨e,he,heq.symm ▸ hd⟩)
    obtain ⟨m,hm,hd⟩ := H
    have hfrac := proper_of_div (show 0 < a/2 by omega) (by omega) hm hd
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      (hfrac.fits_long hL hh (by omega) (by omega) hm hd)
    filter_upwards [eventually_ge_atTop (p^M)] with q hq
    intro e _ _ heq _
    exact hM e ((Nat.pow_le_pow_iff_right hp.one_lt).mp (hq.trans_eq heq.symm))
  have allsmall := (eventually_all_finset (range (cutoff a h L))).mpr (fun p _ => fixed p)
  filter_upwards [allsmall] with q hq
  intro p e hp he heq hd
  rcases lt_or_ge p (cutoff a h L) with hl|hl
  · exact hq p (mem_range.mpr hl) e hp he heq hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hfrac := proper_of_div (show 0 < a/2 by omega) (by omega) he
    (show a ∣ p^e+1 by rwa [heq])
  exact hfrac.fits_large hL hh he hl

lemma usable {L k : ℕ} (ha : 2 ≤ a) (hk : 0 < k) (hL : 0 < L)
    (hb : a*a ≤ q) (hh : 8*k ≤ q)
    (hp : p.Prime) (he : 0 < e) (heq : p^e=q) (hac : a*c = q+1)
    (hf : Fits p e a (a/2) (4*k) L) :
    ∃ d n s W : ℕ,
      d = a/2*c ∧ 2*d < p^(e+1) ∧ n+1 = d+4*k ∧ n ≤ q ∧ 0 < s ∧ s ≤ W ∧
      L*W ≤ q.sqrt ∧ W ≤ n ∧ 4*k*s ≤ q ∧
      Access p n (4*k*s) W ∧
      3*(4*k)*(4*k)*cost p e s d < (orders p n).card*s := by
  obtain ⟨s,W,hs,hsw,hW,hA,hg⟩ := hf
  rw [heq] at hW
  have hc : 0 < c := by
    by_contra! h
    rw [show c=0 by omega,mul_zero] at hac
    omega
  have H := proper_of_div (show 0 < a/2 by omega) (by omega) he
    (show a ∣ p^e+1 by rw [heq,← hac];exact dvd_mul_right ..)
  let D := truncRow p a (a/2) e
  have hd : D+1 = a/2*c := H.truncRow_eq (hac.trans (by rw [heq]))
  have h₁ : 2*(D+1) ≤ q+1 := by
    rw [hd,← hac,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : 2*(D+1) < p^(e+1) := by
    rw [pow_succ,heq]
    have := Nat.mul_le_mul_left q hp.two_le
    omega
  have h₃ : q.sqrt ≤ D+1 := by
    have hu : a*(D+1) ≥ q := heq ▸ H.lower e
    have hle : a ≤ q.sqrt := Nat.le_sqrt.mpr hb
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
    exact (Nat.mul_le_mul_right _ hle).trans ((Nat.sqrt_le _).trans hu)
  have h₄ : W ≤ q.sqrt := (Nat.le_mul_of_pos_left _ hL).trans hW
  have h₅ : 4*k*s ≤ W := by
    rcases hA with hA|⟨i,hi,_⟩
    · have := hA.1;omega
    omega
  exact ⟨D+1,D+4*k,s,W,hd,h₂,by omega,by omega,hs,hsw,hW,by omega,
    h₅.trans (h₄.trans (Nat.sqrt_le_self q)),hA,hg⟩

end Digits
end PowerLimit
end
