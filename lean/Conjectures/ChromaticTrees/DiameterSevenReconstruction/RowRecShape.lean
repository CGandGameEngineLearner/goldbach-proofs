import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PrimitiveRow
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ProfileCases

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecProducts
/-!
# Products and the truncated operator on bivariate jets

Write Before k P for equality to zero through order k-1 in the inner
variable. All products below are genuine polynomials in t and v.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def Before (k : ℕ) (P : Bi) : Prop := ∀ i, i<k → jet i P=0

lemma jet_add (k : ℕ) (P Q : Bi) : jet k (P+Q)=jet k P+jet k Q := by
  ext n
  simp only [jet_coeff,coeff_add]

lemma jet_one (P : Bi) : jet 0 P = P.map (evalRingHom 0) := by
  ext n
  rw [jet_coeff,coeff_map,coeff_zero_eq_eval_zero]
  rfl

lemma jet_mul (k : ℕ) (P Q : Bi) :
    jet k (P*Q) = ∑ i ∈ Finset.range (k+1), jet i P * jet (k-i) Q := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,eval_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (eval (C v) P).coeff i * (eval (C v) Q).coeff j),eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,jet_eval,jet_eval]

lemma jet_mul_lt {k j l : ℕ} {P Q : Bi} (hp : Before j P) (hq : Before l Q)
    (lt : k<j+l) : jet k (P*Q)=0 := by
  rw [jet_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have le := Finset.mem_range.mp hi
  rcases lt_or_ge i j with h|h
  · rw [hp i h,zero_mul]
  · rw [hq (k-i) (by omega),mul_zero]

lemma jet_mul_eq {j l : ℕ} {P Q : Bi} (hp : Before j P) (hq : Before l Q) :
    jet (j+l) (P*Q) = jet j P*jet l Q := by
  rw [jet_mul,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left]
  intro i hi ne
  have le := Finset.mem_range.mp hi
  rcases lt_or_gt_of_ne ne with h|h
  · rw [hp i h,zero_mul]
  · rw [hq (j+l-i) (by omega),mul_zero]

lemma jet_start {k : ℕ} {P Q : Bi} (hq : Before k Q) :
    jet k (P*Q)=jet 0 P*jet k Q := by
  simpa using jet_mul_eq (P:=P) (j:=0) (fun _ e => by omega) hq

def trim (z : ℕ → ℚ) (P : Bi) := transform (displacement z) 1 P.divX

lemma trim_sub (z : ℕ → ℚ) (P Q : Bi) : trim z (P-Q) = trim z P - trim z Q := by
  rw [trim,trim,trim,div_sub,map_sub]

lemma trim_add (z : ℕ → ℚ) (P Q : Bi) : trim z (P+Q) = trim z P + trim z Q := by
  rw [trim,trim,trim,divX_add,map_add]

lemma trim_first (z : ℕ → ℚ) {k : ℕ} {P : Bi} (low : Before k P) :
    jet k (trim z P)=(jet k P).divX := by
  rw [trim,←jet_div]
  apply first_transform
  intro i hi
  rw [jet_div,low i hi,divX_zero]

lemma trim_before (z : ℕ → ℚ) {k : ℕ} {P : Bi} (low : Before k P) : Before k (trim z P) := by
  intro i hi
  rw [trim_first z (show Before i P from fun j hj => low j (hj.trans hi)),low i hi,divX_zero]

def input (z : ℕ → ℚ) (A : Side) : Bi := full (direction z) A

lemma jet_base (z : ℕ → ℚ) (A : Side) : jet 0 (input z A)=base (profile A) := by
  apply regular_ext (profile A)
  intro v hv
  rw [input,eval_jet z A v hv,elementary_zero,mul_one]

lemma trim_base (z : ℕ → ℚ) (A : Side) :
    jet 0 (trim z (input z A))=(base (profile A)).divX := by
  rw [trim_first z (show Before 0 (input z A) from fun _ e => by omega),jet_base]

lemma trim_G (z : ℕ → ℚ) (A : Side) :
    trim z (input z A)=(G (direction z) A).comp (X-1) := by
  rw [G,translate_transform]; rfl

lemma trim_product {A B U V : Side} (z : ℕ → ℚ)
    (eq : G labels A * G labels B = G labels U * G labels V) :
    trim z (input z A)*trim z (input z B) = trim z (input z U)*trim z (input z V) := by
  have he := congrArg (Polynomial.map (atLabels (direction z))) eq
  simp only [Polynomial.map_mul,labels_G] at he
  rw [trim_G,trim_G,trim_G,trim_G,←mul_comp,←mul_comp,he]

lemma input_add (z : ℕ → ℚ) (A B : Side) :
    input z (A+B)=input z A*input z B := by
  rw [input,input,input,full,full,full,Multiset.map_add,product_add]

lemma base_add (L M : Multiset ℕ) : base (L+M)=base L*base M := by
  rw [base,base,base,Multiset.map_add,product_add]

lemma profile_add (A B : Side) : profile (A+B) = profile A+profile B := by
  simp [profile]

lemma profile_card (A : Side) : (profile A).card=A.card := Multiset.card_map _ _

lemma base_monic (L : Multiset ℕ) : (base L).Monic := product_monic _

lemma base_degree (L : Multiset ℕ) : (base L).natDegree=L.card := by
  rw [base,product_degree,Multiset.card_map]

lemma base_trim_ne {L : Multiset ℕ} (pos : 0<L.card) : (base L).divX≠0 := by
  intro hz
  have he := divX_mul_X_add (base L)
  rw [hz,zero_mul,zero_add] at he
  have hd := congrArg natDegree he
  rw [natDegree_C,base_degree] at hd
  omega

end D7.RowRec
end

-- Original module D7.RowRecDegree
/-!
# Degree bounds for coefficients and divided columns

Each factor of the input has total degree at most one in (t,v).
An input jet of order at least the number of rows is therefore constant.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma input_cons (z : ℕ → ℚ) (c : Row) (A : Side) :
    input z (c ::ₘ A) = (X+C (form (direction z) c))*input z A := by
  rw [input,full,Multiset.map_cons,product_cons]; rfl

lemma input_step (z : ℕ → ℚ) (c : Row) (A : Side) (k : ℕ) :
    jet (k+1) (input z (c ::ₘ A)) =
      lin c.card * jet (k+1) (input z A) + C (form z c)*jet k (input z A) := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,input_cons,eval_mul,eval_add,eval_X,eval_C,form_direction,←add_assoc,
    ←map_add,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,lin,
    eval_add,eval_mul,eval_add,eval_X,eval_C,eval_mul,eval_C,jet_eval,jet_eval]

lemma input_bound (z : ℕ → ℚ) (A : Side) (k i : ℕ) (high : A.card<k+i) :
    (jet k (input z A)).coeff i=0 := by
  induction A using Multiset.induction_on generalizing k i with
  | empty =>
    rw [jet_coeff]
    have e : input z 0=1 := by simp [input,full,product]
    rw [e]
    cases i with
    | zero =>
      have hk : k≠0 := by omega
      simp [coeff_one,hk]
    | succ i => simp [coeff_one]
  | cons c A ih =>
    rw [Multiset.card_cons] at high
    cases k with
    | zero =>
      rw [jet_base]
      apply coeff_eq_zero_of_natDegree_lt
      rw [base_degree,profile_card,Multiset.card_cons]
      omega
    | succ k =>
      rw [input_step,lin,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
        ih k i (by omega),ih (k+1) i (by omega),mul_zero,mul_zero,add_zero,add_zero]
      cases i with
      | zero => rw [coeff_X_mul_zero]
      | succ i => rw [coeff_X_mul,ih (k+1) i (by omega)]

lemma high_div_zero (z : ℕ → ℚ) (A : Side) {k : ℕ} (high : A.card≤k) :
    (jet k (input z A)).divX=0 := by
  ext i
  rw [coeff_divX,input_bound z A k (i+1) (by omega),coeff_zero]

lemma natDegree_column (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ)
    (hf : supported L k f) :
    (column L k f).natDegree ≤ L.card-k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [column,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  rw [coeff_C_mul]
  rcases lt_or_ge (L.count p) k with lt|ge
  · rw [hf p lt,zero_mul]
  · have hk : kernel L k p ≠ 0 := by
      intro h
      have e := kernel_clear L k p ge
      rw [h,mul_zero] at e
      exact (base_monic L).ne_zero e.symm
    have hd := congrArg natDegree (kernel_clear L k p ge)
    rw [natDegree_mul (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _)) hk,
      natDegree_pow,lin,natDegree_X_add_C,mul_one,base_degree] at hd
    rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

lemma column_strict {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}
    (pos : 0<L.card) (hk : 0<k) (hf : supported L k f) :
    (column L k f).natDegree < (base L).natDegree := by
  rw [base_degree]
  exact (natDegree_column L k f hf).trans_lt (by omega)

lemma constant_multiple {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}
    (pos : 0<L.card) (hk : 0<k) (hf : supported L k f)
    (hn : column L k f ≠ 0) (a : ℚ) : column L k f ≠ C a * base L := by
  intro h
  exact hn (eq_zero_of_dvd_of_natDegree_lt (by rw [h]; exact dvd_mul_left _ _)
    (column_strict pos hk hf))

end D7.RowRec
end

-- Original module D7.RowRecNormal
/-!
# Normalized first differences

The coefficient array records the Newton scalar as well as the changing
power sum. An all-orders match forces equality of the actual input.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def scalar (k : ℕ) : ℚ := (-1:ℚ)^(k-1)/(k:ℚ)

def entries (z : ℕ → ℚ) (A B : Side) (k p : ℕ) :=
  scalar k * change z A B k p

lemma scalar_ne {k : ℕ} (hk : 0<k) : scalar k≠0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr hk.ne')

lemma column_scalar (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (a : ℚ) :
    column L k (fun p => a*f p) = C a * column L k f := by
  simp only [column,map_mul,Finset.mul_sum,mul_assoc]

variable {z : ℕ → ℚ} {A B : Side} {k : ℕ}

lemma entries_support (same : profile A=profile B) (low : earlier z A B k) :
    supported (profile A) k (entries z A B k) := by
  intro p lt
  rw [entries,short_change same low lt,mul_zero]

lemma normalized_jet (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    jet k (input z A-input z B)=column (profile A) k (entries z A B k) := by
  change jet k (delta z A B) = column (profile A) k (fun p => scalar k * change z A B k p)
  rw [column_scalar]
  apply mul_left_cancel₀ (C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hk.ne') :
    (C (k:ℚ) : Poly) ≠ 0)
  rw [first_column same hk low,←mul_assoc,←map_mul,scalar,mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr hk.ne')]
  rfl

lemma jet_before (same : profile A=profile B) (low : earlier z A B k) :
    Before k (input z A-input z B) := jet_earlier same low

def First (z : ℕ → ℚ) (A B : Side) (k : ℕ) : Prop :=
  0<k ∧ earlier z A B k ∧ ∃ p, change z A B k p≠0

lemma input_diff (same : profile A=profile B) (ne : input z A ≠ input z B) :
    ∃ k, First z A B k := by
  classical
  have he : ∃ k, 0<k ∧ ∃ p, change z A B k p ≠ 0 := by
    by_contra! h
    apply ne
    ext i j
    have low : earlier z A B (j+1) := fun k hk _ => h k hk
    have hj := jet_before same low j (by omega)
    have hc := congrArg (fun P : Poly => P.coeff i) hj
    rw [jet_coeff,coeff_sub,coeff_sub,coeff_zero] at hc
    exact sub_eq_zero.mp hc
  refine ⟨Nat.find he,(Nat.find_spec he).1,?_,(Nat.find_spec he).2⟩
  intro j hj lt p
  by_contra ne
  exact (Nat.find_min he lt) ⟨hj,p,ne⟩

def Mixed (L : Multiset ℕ) : Prop :=
  (∀ p, L.count p < L.card) ∧ ∃ p, 1<L.count p

lemma Mixed.pos {L : Multiset ℕ} (h : Mixed L) : 0<L.card :=
  lt_of_le_of_lt (Nat.zero_le _) (h.1 0)

theorem mixed_injective {L : Multiset ℕ} (mix : Mixed L) {f : ℕ → ℚ}
    (hk : 0<k) (hs : supported L k f) (h : (column L k f).divX = 0) :
    ∀ p, f p=0 := by
  rcases lt_or_ge k L.card with lt|ge
  · apply column_injective hs _ h
    by_cases e : k=1
    · exact Or.inr ⟨e,mix.2⟩
    · exact Or.inl ⟨by omega,lt⟩
  · exact fun p => hs _ ((mix.1 p).trans_le ge)

theorem first_visible (same : profile A=profile B) (mix : Mixed (profile A))
    (first : First z A B k) :
    (column (profile A) k (entries z A B k)).divX ≠ 0 := by
  obtain ⟨hk,low,p,hp⟩ := first
  exact fun h => mul_ne_zero (scalar_ne hk) hp
    (mixed_injective mix hk (entries_support same low) h p)

lemma match_all (same : profile A=profile B)
    (eq : ∀ k, 0<k → ∀ p, change z A B k p=0) : input z A=input z B := by
  by_contra ne
  obtain ⟨k,hk,_,p,hp⟩ := input_diff same ne
  exact hp (eq k hk p)

end D7.RowRec
end

-- Original module D7.RowRecDouble
/-!
# Cancellation at one size on two equal profiles

For a doubled profile, divisibility of its column by P already excludes
all coefficients supported on groups of size below the order. This is
the polynomiality argument needed before comparing the two alignments.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {k p : ℕ} {f : ℕ → ℚ}

lemma excess_zero (hp : k≤L.count p)
    (hd : lin p^(L.count p-k+1) ∣ column L k f) (hk : 0<k) : f p=0 := by
  have hm := Multiset.count_pos.mp (hk.trans_le hp)
  have rem := (pow_dvd_pow (lin p) (show L.count p-k+1≤L.count p by omega)).trans
    (remainder_dvd k f hm)
  have h := dvd_sub hd rem
  rw [sub_sub_cancel,kernel,mul_left_comm,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _))] at h
  have he := at_root h
  rw [eval_mul,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_right (others_nonzero _ _)

lemma reduce_support (hs : supported (L+L) k f) (hk : 0<k)
    (hd : base L ∣ column (L+L) k f) : supported L k f := by
  intro p lt
  rcases lt_or_ge ((L+L).count p) k with h|h
  · exact hs _ h
  apply excess_zero h _ hk
  apply dvd_trans _ hd
  rw [base_split L p]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  rw [Multiset.count_add] at h ⊢
  omega

lemma double_kernel {p : ℕ} (h : k≤L.count p) :
    kernel (L+L) k p = base L * kernel L k p := by
  apply mul_left_cancel₀ (pow_ne_zero k (show lin p≠0 from X_add_C_ne_zero _))
  rw [kernel_clear _ _ _ (by rw [Multiset.count_add]; omega),base_add,
    mul_left_comm,kernel_clear L k p h]

lemma double_column (hs : supported L k f) :
    column (L+L) k f = base L * column L k f := by
  rw [column,column,Multiset.toFinset_add,Finset.union_idempotent,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) k with lt|ge
  · simp [hs p lt]
  · rw [double_kernel ge,mul_left_comm]

lemma early_total (mix : Mixed L) (hk : 0<k) (hs : supported (L+L) k f)
    {T : Poly} (h : base L*T=column (L+L) k f) (hv : T.divX=0) :
    T=0 ∧ ∀ p, f p=0 := by
  have hf := reduce_support hs hk ⟨T,h.symm⟩
  rw [double_column hf] at h
  have he := mul_left_cancel₀ (base_monic _).ne_zero h
  rw [he] at hv
  have hz := mixed_injective mix hk hf hv
  exact ⟨by rw [he]; simp [column,hz],hz⟩

lemma factor_dvd {p : ℕ} : lin p^L.count p ∣ base L := by
  rw [base_split L p]
  exact dvd_mul_right _ _

lemma inactive_dvd (hp : f p=0) : lin p^L.count p ∣ column L k f := by
  by_cases h : p ∈ L
  · simpa [hp] using remainder_dvd k f h
  · simp [Multiset.count_eq_zero.mpr h]

lemma double_total_dvd {p : ℕ} {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (eq : base L*T=column (L+L) (j+l) c + column L j f * column L l g)
    (hf : f p=0 ∨ g p=0) :
    lin p^(L.count p) ∣ column (L+L) (j+l) c := by
  rw [eq_sub_of_add_eq eq.symm]
  apply dvd_sub (dvd_mul_of_dvd_left factor_dvd _)
  rcases hf with h|h
  · exact dvd_mul_of_dvd_left (inactive_dvd h) _
  · exact dvd_mul_of_dvd_right (inactive_dvd h) _

lemma short_total {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (eq : base L*T=column (L+L) (j+l) c + column L j f * column L l g)
    (hc : supported (L+L) (j+l) c) (lt : L.count p < j+l)
    (hf : f p=0 ∨ g p=0) : c p=0 := by
  rcases lt_or_ge ((L+L).count p) (j+l) with h|h
  · exact hc p h
  apply excess_zero h _ (by omega)
  apply dvd_trans _ (double_total_dvd eq hf)
  apply pow_dvd_pow
  rw [Multiset.count_add] at h ⊢
  omega

end D7.RowRec
end

-- Original module D7.RowRecInteraction
/-!
# The first change of an unordered pair

Use the exact identity a(a+b-u-v)=(ab-uv)+(a-u)(a-v), first before
and then after the linear operator. This avoids formal logarithms and
keeps both alignments in one common coefficient domain.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure EqualData (A B U V : Side) : Prop where
  equalB : profile A=profile B
  equalU : profile A=profile U
  equalV : profile A=profile V
  positive : ∀ p ∈ profile A, 0<p
  mixed : Mixed (profile A)
  singles : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p
  productEq : G labels A*G labels B=G labels U*G labels V

def sumChange (z : ℕ → ℚ) (A B U V : Side) :=
  (input z A+input z B)-(input z U+input z V)

variable {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}

lemma EqualData.total (e : EqualData A B U V) : profile (A+B)=profile (U+V) := by
  rw [profile_add,profile_add,←e.equalB,←e.equalU,←e.equalV]

lemma EqualData.swap (e : EqualData A B U V) : EqualData A B V U where
  equalB := e.equalB
  equalU := e.equalV
  equalV := e.equalU
  positive := e.positive
  mixed := e.mixed
  singles := by rw [add_comm V U]; exact e.singles
  productEq := e.productEq.trans (mul_comm _ _)

lemma before_identity (z : ℕ → ℚ) (A B U V : Side) :
    input z A * sumChange z A B U V =
      (input z (A+B)-input z (U+V)) + (input z A-input z U)*(input z A-input z V) := by
  rw [sumChange,input_add,input_add]
  ring

lemma after_identity (z : ℕ → ℚ) (e : EqualData A B U V) :
    trim z (input z A) * trim z (sumChange z A B U V) =
      trim z (input z A-input z U)*trim z (input z A-input z V) := by
  rw [sumChange,trim_sub,trim_add,trim_add,trim_sub,trim_sub]
  linear_combination trim_product z e.productEq

lemma start_sum (z : ℕ → ℚ) (e : EqualData A B U V) :
    jet 0 (sumChange z A B U V)=0 := by
  rw [sumChange,jet_sub,jet_add,jet_add,jet_base,jet_base,jet_base,jet_base,
    ←e.equalB,←e.equalU,←e.equalV,sub_self]

lemma before_low (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l)
    {i : ℕ} (hi : 0 < i) (lt : i<j+l)
    (hs : Before i (sumChange z A B U V)) (low : earlier z (A+B) (U+V) i) :
    jet i (sumChange z A B U V)=0 ∧ ∀ p, change z (A+B) (U+V) i p=0 := by
  have hu := jet_before e.equalU hj.2.1
  have hv := jet_before e.equalV hl.2.1
  have b := congrArg (jet i) (before_identity z A B U V)
  rw [jet_start hs,jet_base,jet_add,jet_mul_lt hu hv lt,add_zero,
    normalized_jet e.total hi low,profile_add,←e.equalB] at b
  have a := congrArg (jet i) (after_identity z e)
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_lt (trim_before z hu) (trim_before z hv) lt] at a
  have hsup := entries_support e.total low
  rw [profile_add,←e.equalB] at hsup
  obtain ⟨hz,hw⟩ := early_total e.mixed hi hsup b
    ((mul_eq_zero.mp a).resolve_left (base_trim_ne e.mixed.pos))
  exact ⟨hz,fun p => (mul_eq_zero.mp (hw p)).resolve_left (scalar_ne hi)⟩

lemma all_low (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    Before (j+l) (sumChange z A B U V) ∧ earlier z (A+B) (U+V) (j+l) := by
  have h (i : ℕ) : i<j+l → jet i (sumChange z A B U V)=0 ∧
      (0 < i → ∀ p, change z (A+B) (U+V) i p=0) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      rcases eq_zero_or_pos i with rfl|hi
      · exact ⟨start_sum z e,fun h => False.elim (lt_irrefl _ h)⟩
      have hh := before_low e hj hl hi lt
        (fun n hn => (ih n hn (hn.trans lt)).1)
        (fun n h₁ hn => (ih n hn (hn.trans lt)).2 h₁)
      exact ⟨hh.1,fun _ => hh.2⟩
  exact ⟨fun i hi => (h i hi).1,fun i hi lt => (h i lt).2 hi⟩

def leadSum (z : ℕ → ℚ) (A B U V : Side) (k : ℕ) :=
  jet k (sumChange z A B U V)

theorem initial_identity (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    base (profile A) * leadSum z A B U V (j+l) =
      column (profile A+profile A) (j+l) (entries z (A+B) (U+V) (j+l)) +
      column (profile A) j (entries z A U j)*column (profile A) l (entries z A V l) := by
  obtain ⟨hs,low⟩ := all_low e hj hl
  have b := congrArg (jet (j+l)) (before_identity z A B U V)
  rw [jet_start hs,jet_base,jet_add,
    jet_mul_eq (jet_before e.equalU hj.2.1) (jet_before e.equalV hl.2.1),
    normalized_jet e.total (add_pos hj.1 hl.1) low,profile_add,←e.equalB,
    normalized_jet e.equalU hj.1 hj.2.1,normalized_jet e.equalV hl.1 hl.2.1] at b
  exact b

theorem initial_cross (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    (base (profile A)).divX * (leadSum z A B U V (j+l)).divX =
      (column (profile A) j (entries z A U j)).divX *
        (column (profile A) l (entries z A V l)).divX := by
  have hs := (all_low e hj hl).1
  have hu := jet_before e.equalU hj.2.1
  have hv := jet_before e.equalV hl.2.1
  have a := congrArg (jet (j+l)) (after_identity z e)
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_eq (trim_before z hu) (trim_before z hv),trim_first z hu,trim_first z hv,
    normalized_jet e.equalU hj.1 hj.2.1,normalized_jet e.equalV hl.1 hl.2.1] at a
  exact a

theorem interaction_order (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    j+l < (profile A).card := by
  by_contra! le
  have high {W : Side} (hw : profile A=profile W) :
      (jet (j+l) (input z W)).divX=0 :=
    high_div_zero z W (by rw [hw,profile_card] at le; exact le)
  have h := initial_cross e hj hl
  rw [leadSum,sumChange,jet_sub,jet_add,jet_add,div_sub,divX_add,divX_add,
    high rfl,high e.equalB,high e.equalU,high e.equalV,sub_self,mul_zero] at h
  exact mul_ne_zero (first_visible e.equalU e.mixed hj)
    (first_visible e.equalV e.mixed hl) h.symm

end D7.RowRec
end

-- Original module D7.RowRecObstruction
/-!
# The algebraic obstruction obtained from two pairs of actual sides

The arrays f and g describe the first two alignments. The array c
belongs to the combined profile. T denotes the first changing sum.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Obstruction (L : Multiset ℕ) (j l : ℕ) (f g c : ℕ → ℚ) (T : Poly) : Prop where
  positive : ∀ p ∈ L, 0<p
  mixed : Mixed L
  start : 0<j
  order : j≤l
  limit : j+l<L.card
  left : supported L j f
  right : supported L l g
  both : supported (L+L) (j+l) c
  single : ∀ p, L.count p=1 → c p=0
  visibleF : (column L j f).divX ≠ 0
  visibleG : (column L l g).divX ≠ 0
  total : base L*T = column (L+L) (j+l) c + column L j f * column L l g
  cross : (base L).divX*T.divX = (column L j f).divX * (column L l g).divX

theorem obstruction_of_rows {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}
    (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) (le : j≤l) :
    Obstruction (profile A) j l (entries z A U j) (entries z A V l)
      (entries z (A+B) (U+V) (j+l)) (leadSum z A B U V (j+l)) where
  positive := e.positive
  mixed := e.mixed
  start := hj.1
  order := le
  limit := interaction_order e hj hl
  left := entries_support e.equalU hj.2.1
  right := entries_support e.equalV hl.2.1
  both := by
    have h := entries_support e.total (all_low e hj hl).2
    rw [profile_add,←e.equalB] at h
    exact h
  single := by
    intro p hp
    rw [entries,change,values,values,e.singles p hp,sub_self,mul_zero]
  visibleF := first_visible e.equalU e.mixed hj
  visibleG := first_visible e.equalV e.mixed hl
  total := initial_identity e hj hl
  cross := initial_cross e hj hl

lemma include_zero (z : ℕ → ℚ) (A : Side) :
    (input z A).map (evalRingHom 1) = full (fun i => 1+z i) A := by
  rw [input,specialize_full]
  congr 1
  funext i
  change eval 1 (direction z i)=_
  simp [direction,displacement,eval_mul]

lemma curve_detects {A U V : Side} (left : A≠U) (right : A≠V) :
    ∃ z : ℕ → ℚ, input z A ≠ input z U ∧ input z A ≠ input z V := by
  by_contra! bad
  have vanish (r : ℚ) :
      ((full curve A-full curve U)*(full curve A-full curve V)).map (evalRingHom r)=0 := by
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,full_curve_at,full_curve_at,
      full_curve_at]
    let z := fun i : ℕ => r^i-1
    have change (W : Side) : (input z W).map (evalRingHom 1) = full (fun i => r^i) W := by
      rw [include_zero,show (fun i => 1+z i)=(fun i => r^i) by funext i; unfold z; ring]
    rw [←change,←change,←change]
    by_cases h : input z A=input z U
    · rw [h,sub_self,zero_mul]
    · rw [bad z h,sub_self,mul_zero]
  have hz : (full curve A-full curve U)*(full curve A-full curve V)=0 := by
    ext1
    apply Finsupp.ext
    intro i
    apply Polynomial.funext
    intro r
    change evalRingHom r (((full curve A-full curve U)*(full curve A-full curve V)).coeff i) =
      evalRingHom r ((0 : Bi).coeff i)
    rw [←coeff_map,vanish,coeff_zero,coeff_zero,map_zero]
  have inj : Function.Injective (full curve) := product_injective.comp
    (Multiset.map_injective curve_injective)
  exact mul_ne_zero (sub_ne_zero.mpr (inj.ne left)) (sub_ne_zero.mpr (inj.ne right)) hz

theorem obstruction_exists {A B U V : Side} (e : EqualData A B U V) (left : A≠U) (right : A≠V) :
    ∃ j l f g c T, Obstruction (profile A) j l f g c T := by
  obtain ⟨z,hu,hv⟩ := curve_detects left right
  obtain ⟨j,hj⟩ := input_diff e.equalU hu
  obtain ⟨l,hl⟩ := input_diff e.equalV hv
  rcases le_total j l with le|le
  · exact ⟨_,_,_,_,_,_,obstruction_of_rows e hj hl le⟩
  · exact ⟨_,_,_,_,_,_,obstruction_of_rows e.swap hl hj le⟩

end D7.RowRec
end

-- Original module D7.RowRecCross
/-!
# The combined column is nonzero and has degree at most m

All constants below are actual evaluations at zero. Clearing X from
the two divided columns gives an identity without poles.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma undiv (P : Poly) : P.divX*X=P-C (eval 0 P) := by
  rw [←coeff_zero_eq_eval_zero]
  exact eq_sub_of_add_eq (divX_mul_X_add P)

lemma cross_raw {P T U V : Poly} (h : P.divX*T.divX=U.divX*V.divX) :
    (P-C (eval 0 P))*(T-C (eval 0 T))=(U-C (eval 0 U))*(V-C (eval 0 V)) := by
  rw [←undiv,←undiv,←undiv,←undiv]
  linear_combination X^2*h

lemma cross_reduced {P T U V W : Poly} (h : P.divX*T.divX=U.divX*V.divX)
    (eq : P*T=W+U*V) :
    W = C (eval 0 T)*P + C (eval 0 P)*T - C (eval 0 V)*U - C (eval 0 U)*V - C (eval 0 W) := by
  have hz : C (eval 0 P)*C (eval 0 T) = C (eval 0 W) + C (eval 0 U)*C (eval 0 V) := by
    rw [←map_mul,←map_mul,←map_add,←eval_mul,←eval_mul,←eval_add,eq]
  linear_combination cross_raw h - eq - hz

lemma cross_factor {P T U V : Poly} (h : P.divX*T.divX=U.divX*V.divX)
    (eq : P*T=U*V) :
    (C (eval 0 P)*U-C (eval 0 U)*P)*(C (eval 0 P)*V-C (eval 0 V)*P)=0 := by
  have hz : C (eval 0 P)*C (eval 0 T) = C (eval 0 U)*C (eval 0 V) := by
    rw [←map_mul,←map_mul,←eval_mul,←eval_mul,eq]
  linear_combination -C (eval 0 P)*P*(cross_raw h-eq-hz) - P^2*hz - C (eval 0 P)^2*eq

lemma base_at_zero {L : Multiset ℕ} (pos : ∀ p ∈ L, 0<p) : eval 0 (base L)≠0 := by
  simpa using absent_nonzero 0 L (fun h => lt_irrefl _ (pos 0 h))

lemma no_constant_factor {P U : Poly} (hp : eval 0 P ≠ 0) (hu : U.divX≠0)
    (less : U.natDegree < P.natDegree) :
    C (eval 0 P)*U-C (eval 0 U)*P ≠ 0 := by
  intro h
  have h0 : C (eval 0 P)*U=0 := eq_zero_of_dvd_of_natDegree_lt
    (show P ∣ C (eval 0 P)*U by rw [sub_eq_zero.mp h]; exact dvd_mul_left _ _)
    ((natDegree_C_mul_le _ _).trans_lt less)
  have hh := (mul_eq_zero.mp h0).resolve_left (C_eq_zero.not.mpr hp)
  exact hu (by rw [hh,divX_zero])

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

theorem Obstruction.nonzero (e : Obstruction L j l f g c T) :
    column (L+L) (j+l) c ≠ 0 := by
  intro hz
  have h := e.total
  rw [hz,zero_add] at h
  have hp := base_at_zero e.positive
  exact mul_ne_zero
    (no_constant_factor hp e.visibleF (column_strict e.mixed.pos e.start e.left))
    (no_constant_factor hp e.visibleG (column_strict e.mixed.pos (e.start.trans_le e.order) e.right))
    (cross_factor e.cross h)

lemma sub_degree {P Q : Poly} {d : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (P-Q).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)

theorem Obstruction.bound (e : Obstruction L j l f g c T) :
    (column (L+L) (j+l) c).natDegree ≤ L.card := by
  have hU := (natDegree_column L j f e.left).trans (Nat.sub_le _ _)
  have hV := (natDegree_column L l g e.right).trans (Nat.sub_le _ _)
  have hT : T.natDegree ≤ L.card := by
    by_cases hz : T=0
    · simp [hz]
    have h : (base L*T).natDegree ≤ L.card+L.card := by
      rw [e.total]
      apply natDegree_add_le_of_degree_le
      · have hw := natDegree_column _ _ _ e.both
        rw [Multiset.card_add] at hw
        exact hw.trans (Nat.sub_le _ _)
      · exact natDegree_mul_le.trans (Nat.add_le_add hU hV)
    rw [natDegree_mul (base_monic L).ne_zero hz,base_degree] at h
    omega
  rw [cross_reduced e.cross e.total]
  apply sub_degree _ (by simp)
  apply sub_degree _ ((natDegree_C_mul_le _ _).trans hV)
  apply sub_degree _ ((natDegree_C_mul_le _ _).trans hU)
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (base_degree L).le)
    ((natDegree_C_mul_le _ _).trans hT)

end D7.RowRec
end

-- Original module D7.RowRecInfinity
/-!
# Moments at infinity for any polynomial column

Removing a denominator one factor at a time gives a recurrence for
the descending coefficients. It proves the signed multichoose factor
without Laurent series and works for both equal and unequal profiles.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def atInfinity (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :=
  ∑ p ∈ L.toFinset, (p:ℚ)^i * f p

def weighted (f : ℕ → ℚ) (p : ℕ) := (p:ℚ)*f p

lemma weighted_moment (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :
    atInfinity L (weighted f) i = atInfinity L f (i+1) := by
  simp only [atInfinity,weighted,pow_succ,mul_assoc]

variable {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}

lemma supported_lower (h : supported L (k+1) f) : supported L k f :=
  fun p hp => h p (by omega)

lemma supported_weighted (h : supported L k f) : supported L k (weighted f) := by
  intro p hp
  rw [weighted,h p hp,mul_zero]

lemma column_step (h : supported L (k+1) f) :
    column L k f = X*column L (k+1) f + column L (k+1) (weighted f) := by
  rw [column,column,column,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) (k+1) with lt|ge
  · simp [weighted,h p lt]
  · have e : kernel L k p = lin p*kernel L (k+1) p := by
      rw [kernel,kernel,show L.count p-k=L.count p-(k+1)+1 by omega,pow_succ]
      ring
    rw [e,lin,weighted,map_mul]
    ring

lemma column_start (L : Multiset ℕ) (f : ℕ → ℚ) :
    column L 0 f=C (atInfinity L f 0)*base L := by
  have hk (p : ℕ) : kernel L 0 p=base L := by
    simpa using kernel_clear L 0 p (Nat.zero_le _)
  simp only [column,atInfinity,pow_zero,one_mul,hk,map_sum,Finset.sum_mul]

lemma column_top (h : supported L k f) (hk : k≤L.card) :
    (column L k f).coeff (L.card-k)=atInfinity L f 0 := by
  induction k with
  | zero =>
    have he := (base_monic L).coeff_natDegree
    rw [base_degree] at he
    rw [column_start,Nat.sub_zero,coeff_C_mul,he,mul_one]
  | succ k ih =>
    have e := ih (supported_lower h) (by omega)
    rw [column_step h,show L.card-k=L.card-(k+1)+1 by omega,coeff_add,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le
        (natDegree_column _ _ _ (supported_weighted h))),add_zero] at e
    exact e

lemma descending (k i : ℕ) (f : ℕ → ℚ) (h : supported L k f)
    (hi : k+i≤L.card) (low : ∀ n, n < i → atInfinity L f n=0) :
    (column L k f).coeff (L.card-k-i) =
      (-1:ℚ)^i * (k.multichoose i:ℚ) * atInfinity L f i := by
  induction i generalizing k f with
  | zero =>
    rw [Nat.sub_zero,column_top h (by omega),Nat.multichoose_eq]
    simp
  | succ i ih =>
    induction k with
    | zero =>
      rw [column_start,low 0 (by omega),map_zero,zero_mul,coeff_zero,Nat.multichoose_zero_succ]
      simp
    | succ k ihk =>
      have a := ihk (supported_lower h) (by omega)
      have b := ih (k+1) (weighted f) (supported_weighted h) (by omega)
        (fun n hn => by rw [weighted_moment,low _ (by omega)])
      rw [weighted_moment] at b
      rw [column_step h,show L.card-k-(i+1)=L.card-(k+1)-(i+1)+1 by omega,coeff_add,
        coeff_X_mul,show L.card-(k+1)-(i+1)+1=L.card-(k+1)-i by omega,b] at a
      rw [Nat.multichoose_succ_succ,Nat.cast_add,pow_succ]
      rw [pow_succ] at a
      linear_combination a

theorem moments_at_infinity {d : ℕ} (hk : 0<k) (h : supported L k f)
    (bound : (column L k f).natDegree + k + d ≤ L.card) :
    ∀ i, i<d → atInfinity L f i=0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hh := descending k i f h (by omega) (fun n hn => ih n hn (hn.trans hi))
    rw [coeff_eq_zero_of_natDegree_lt (by omega),Nat.multichoose_eq] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))

theorem Obstruction.moments {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) :
    ∀ i, i<L.card-(j+l) → atInfinity L c i=0 := by
  have h := moments_at_infinity (d:=L.card-(j+l)) (add_pos e.start (e.start.trans_le e.order))
    e.both (by rw [Multiset.card_add]; have := e.bound; have := e.limit; omega)
  simpa only [atInfinity,Multiset.toFinset_add,Finset.union_idempotent] using h

end D7.RowRec
end

-- Original module D7.RowRecCount
/-!
# Counting the support of the combined change

Moments at infinity give the lower bound by a finite Vandermonde
matrix. Every occupied size accounts for at least l rows, and a
singleton can never be occupied because its whole pair was supplied.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def active (L : Multiset ℕ) (f : ℕ → ℚ) := L.toFinset.filter fun p => f p ≠ 0

lemma active_mem {L : Multiset ℕ} {f : ℕ → ℚ} {p : ℕ} :
    p ∈ active L f ↔ p∈L ∧ f p ≠ 0 := by simp [active]

lemma active_sum (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :
    ∑ p ∈ active L f, (p:ℚ)^i * f p = atInfinity L f i := by
  apply Finset.sum_filter_of_ne
  intro p _ h he
  exact h (by rw [he,mul_zero])

lemma active_counts (L : Multiset ℕ) (f : ℕ → ℚ) :
    ∑ p ∈ active L f, L.count p ≤ L.card := by
  have hs := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hs.le

lemma vandermonde_at (S : Finset ℕ) (f : ℕ → ℚ)
    (mom : ∀ i, i<S.card → ∑ p ∈ S, (p:ℚ)^i*f p=0) :
    ∀ p ∈ S, f p=0 := by
  let e := S.equivFin.symm
  let x : Fin S.card → ℚ := fun i => ((e i).val:ℚ)
  let w : Fin S.card → ℚ := fun i => f (e i).val
  have inj : Function.Injective x :=
    Nat.cast_injective.comp (Subtype.val_injective.comp e.injective)
  have he : w=0 := by
    apply D7.Rank.vandermonde_zero x w inj
    intro i
    rw [←mom i.val i.isLt,←Finset.sum_attach S]
    exact e.sum_comp (fun p : S => (p.val:ℚ)^i.val*f p.val)
  intro p hp
  obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
  have h := congrFun he i
  simpa [w,hi] using h

lemma support_lower {L : Multiset ℕ} {f : ℕ → ℚ} {d : ℕ}
    (ne : ∃ p ∈ L, f p≠0) (mom : ∀ i, i<d → atInfinity L f i=0) :
    d+1 ≤ (active L f).card := by
  by_contra! h
  obtain ⟨p,hp,nz⟩ := ne
  apply nz
  apply vandermonde_at (active L f) f _ p (active_mem.mpr ⟨hp,nz⟩)
  intro i hi
  rw [active_sum,mom i (by omega)]

lemma active_cost {L : Multiset ℕ} {f : ℕ → ℚ} {l : ℕ}
    (cost : ∀ p ∈ active L f, l≤L.count p) :
    (active L f).card*l ≤ L.card := by
  have h := Finset.sum_le_sum cost
  rw [Finset.sum_const,smul_eq_mul] at h
  exact h.trans (active_counts L f)

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.many (e : Obstruction L j l f g c T) :
    L.card-(j+l)+1≤(active L c).card := by
  apply support_lower _ e.moments
  by_contra! hz
  apply e.nonzero
  rw [column]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Multiset.toFinset_add,Finset.union_idempotent] at hp
  rw [hz p (Multiset.mem_toFinset.mp hp),map_zero,zero_mul]

lemma Obstruction.cost (e : Obstruction L j l f g c T) (p : ℕ) (hp : p ∈ active L c) :
    l≤L.count p := by
  by_contra! lt
  exact (active_mem.mp hp).2 (short_total e.total e.both (by omega) (Or.inr (e.right _ lt)))

lemma Obstruction.at_least_two (e : Obstruction L j l f g c T) : 2≤l := by
  have h (p : ℕ) (hp : p∈active L c) : 2≤L.count p := by
    obtain ⟨hm,ne⟩ := active_mem.mp hp
    have hpos := Multiset.count_pos.mpr hm
    have hne : L.count p≠1 := fun h => ne (e.single p h)
    omega
  have hc := active_cost h
  have he := e.many
  have hl := e.limit
  have hj := e.start
  have hjl := e.order
  omega

theorem Obstruction.cases (e : Obstruction L j l f g c T) :
    (L.card=j+l+1 ∧ l-1≤j ∧ (active L c).card=2) ∨
    (L.card=6 ∧ j=2 ∧ l=2 ∧ (active L c).card=3) := by
  have h := e.limit
  have res := D7.Bounds.equal_profiles (d:=L.card-(j+l)) (by omega)
    e.at_least_two e.order e.many ((active_cost e.cost).trans (by omega))
  omega

end D7.RowRec
end

-- Original module D7.RowRecResidue
/-!
# Local cancellation at a size of multiplicity strictly below j+l

Factor out the common power of the linear form. At the root, the
combined coefficient cancels the diagonal product. The next-order
divisibility detects a spare copy without a Laurent expansion.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l k p : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma local_column (hp : p ∈ L) (hk : k≤L.count p) (f : ℕ → ℚ) :
    ∃ R : Poly, column L k f =
      lin p^(L.count p-k)*(C (f p)*base (others L p)+lin p^k*R) := by
  obtain ⟨R,hR⟩ := remainder_dvd k f hp
  refine ⟨R,?_⟩
  rw [kernel] at hR
  rw [mul_add,←mul_assoc _ (lin p^k),←pow_add,Nat.sub_add_cancel hk]
  linear_combination hR

lemma double_other (L : Multiset ℕ) (p : ℕ) :
    base (others (L+L) p) = base (others L p)^2 := by
  rw [others,Multiset.filter_add,base_add,sq]; rfl

lemma Obstruction.local_form (e : Obstruction L j l f g c T)
    (hl : l≤L.count p) (lt : L.count p<j+l) :
    ∃ R : Poly, lin p^(j+l-L.count p)*(base (others L p)*T) =
      C (c p+f p*g p)*base (others L p)^2 + lin p^j*R := by
  have hj := e.start
  have le := e.order
  have hp := Multiset.count_pos.mp (hj.trans_le (le.trans hl))
  obtain ⟨F,hF⟩ := local_column hp (le.trans hl) f
  obtain ⟨G,hG⟩ := local_column hp hl g
  obtain ⟨W,hW⟩ := local_column (k:=j+l) (Multiset.mem_add.mpr (Or.inl hp : p ∈ L ∨ p ∈ L))
    (by rw [Multiset.count_add]; omega) c
  rw [Multiset.count_add,double_other] at hW
  let B := base (others L p)
  refine ⟨lin p^l*W + C (f p)*B*lin p^(l-j)*G + C (g p)*B*F + lin p^l*F*G,?_⟩
  let r := L.count p+L.count p-(j+l)
  apply mul_left_cancel₀ (pow_ne_zero r (show lin p≠0 from X_add_C_ne_zero _))
  rw [←mul_assoc,←pow_add,show r+(j+l-L.count p)=L.count p by unfold r; omega,
    ←mul_assoc,←base_split,e.total,hW,hF,hG]
  rw [show L.count p+L.count p-(j+l)=r by rfl, mul_mul_mul_comm (lin p ^ (L.count p-j)),
    ←pow_add,show L.count p-j+(L.count p-l)=r by unfold r; omega,←mul_add]
  congr 1
  rw [map_add,map_mul,pow_add]
  unfold B
  rw [show lin p^l=lin p^j*lin p^(l-j) by rw [←pow_add,Nat.add_sub_of_le le]]
  ring

theorem Obstruction.cancel (e : Obstruction L j l f g c T) (lt : L.count p<j+l) :
    c p+f p*g p=0 := by
  rcases lt_or_ge (L.count p) l with h|h
  · rw [short_total e.total e.both lt (Or.inr (e.right _ h)),e.right _ h,mul_zero,zero_add]
  obtain ⟨R,hR⟩ := e.local_form h lt
  have he := congrArg (eval (-(p:ℚ))) hR
  simp only [eval_mul,eval_add,eval_C,eval_pow,lin_zero,zero_pow e.start.ne',
    zero_pow (by omega : j+l-L.count p≠0),zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ (others_nonzero _ _))

lemma Obstruction.spare_zero (e : Obstruction L j l f g c T)
    (hl : l<L.count p) (lt : L.count p<j+l) :
    eval (-(p:ℚ)) T=0 := by
  obtain ⟨R,hR⟩ := e.local_form hl.le lt
  rw [e.cancel lt,map_zero,zero_mul,zero_add] at hR
  have d : lin p ∣ base (others L p)*T := by
    have h := dvd_trans (pow_dvd_pow (lin p)
      (show j+l-L.count p+1≤j by omega)) (dvd_mul_right (lin p^j) R)
    rw [←hR,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _
      (show lin p≠0 from X_add_C_ne_zero _))] at h
    exact h
  have he := at_root d
  rw [eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (others_nonzero _ _)

end D7.RowRec
end

-- Original module D7.RowRecSpare
/-!
# Excluding spare positions when there are two occupied sizes

The zeroth moment makes the two coefficients opposite. Positivity of
the sizes makes the value of their combined column at v=0 nonzero.
An extra singleton or an extra occurrence would force the opposite.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l p x y : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma fractions_active (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (v : ℚ) :
    fractions L k f v = ∑ p ∈ active L f, f p/(v+p)^k := by
  symm
  apply Finset.sum_filter_of_ne
  intro p _ h he
  exact h (by rw [he,zero_div])

lemma Obstruction.opposite (e : Obstruction L j l f g c T)
    (hxy : x ≠ y) (ha : active L c={x,y}) : c y = -c x := by
  have ht := e.limit
  have h := e.moments 0 (by omega)
  rw [←active_sum,ha,Finset.sum_pair hxy] at h
  exact eq_neg_of_add_eq_zero_right (by simpa using h)

theorem Obstruction.nonzero_constant (e : Obstruction L j l f g c T)
    (hxy : x ≠ y) (ha : active L c={x,y}) : eval 0 (column (L+L) (j+l) c) ≠ 0 := by
  obtain ⟨hxm,hxc⟩ := active_mem.mp (show x ∈ active L c by rw [ha]; simp)
  have hym := (active_mem.mp (show y ∈ active L c by rw [ha]; simp)).1
  have pos : ∀ p ∈ L+L, 0<p := fun p hp =>
    e.positive p ((Multiset.mem_add.mp hp).elim id id)
  have hv : regular (L+L) 0 := fun p hp => by rw [zero_add]; exact (Nat.cast_pos.mpr (pos p hp)).ne'
  have hs : active (L+L) c = {x,y} := by simpa [active] using ha
  rw [column_eval _ _ _ e.both 0 hv,fractions_active,hs,Finset.sum_pair hxy,
    e.opposite hxy ha,zero_add,zero_add,neg_div,←sub_eq_add_neg]
  apply mul_ne_zero (base_at_zero pos)
  have hx := (Nat.cast_pos.mpr (e.positive x hxm) : 0 < (x:ℚ))
  have hy := (Nat.cast_pos.mpr (e.positive y hym) : 0 < (y:ℚ))
  intro hz
  have he := (div_eq_div_iff (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne')).mp
    (sub_eq_zero.mp hz)
  exact hxy (Nat.cast_injective ((pow_left_inj₀ hx.le hy.le
    (add_pos e.start (e.start.trans_le e.order)).ne').mp (mul_left_cancel₀ hxc he).symm))

lemma Obstruction.silent (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (left : eval (-(p:ℚ)) (column L j f)=0)
    (right : eval (-(p:ℚ)) (column L l g)=0) (sum : eval (-(p:ℚ)) T=0) :
    eval 0 (column (L+L) (j+l) c)=0 := by
  have hP := at_root ((dvd_pow_self (lin p) (Multiset.count_ne_zero.mpr hp)).trans factor_dvd)
  have hT := congrArg (eval (-(p:ℚ))) e.total
  have he := congrArg (eval (-(p:ℚ))) (cross_reduced e.cross e.total)
  simp only [eval_add,eval_mul,eval_sub,eval_C,hP,left,right,sum,mul_zero, add_zero,sub_zero,zero_sub] at hT he
  linear_combination hT + he

lemma Obstruction.no_small (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (h0 : eval 0 (column (L+L) (j+l) c) ≠ 0) : j ≤ L.count p := by
  by_contra! lt
  have hf := e.left p lt
  have hg := e.right p (lt.trans_le e.order)
  have hc := short_total e.total e.both (lt.trans_le (Nat.le_add_right _ _)) (Or.inl hf)
  apply h0
  apply e.silent hp
  · rw [read_root _ _ hp,hf,zero_mul]
  · rw [read_root _ _ hp,hg,zero_mul]
  have hw : lin p^(L.count p + L.count p) ∣ column (L+L) (j+l) c := by
    rw [←Multiset.count_add]
    exact inactive_dvd hc
  have he : lin p^(L.count p + L.count p) ∣ base L*T := by
    rw [e.total]
    apply dvd_add hw
    rw [pow_add]
    exact mul_dvd_mul (inactive_dvd hf) (inactive_dvd hg)
  rw [base_split L p,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _
    (show lin p≠0 from X_add_C_ne_zero _))] at he
  have hz := at_root ((dvd_pow_self _ (Multiset.count_ne_zero.mpr hp)).trans he)
  rw [eval_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (others_nonzero _ _)

lemma Obstruction.no_spare (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (h0 : eval 0 (column (L+L) (j+l) c) ≠ 0) (lt : L.count p < j+l) : L.count p≤l := by
  by_contra! hl
  apply h0
  apply e.silent hp _ _ (e.spare_zero hl lt)
  · rw [read_root _ _ hp,kernel,eval_mul,eval_pow,lin_zero,
      zero_pow (Nat.sub_pos_of_lt (e.order.trans_lt hl)).ne',zero_mul,mul_zero]
  · rw [read_root _ _ hp,kernel,eval_mul,eval_pow,lin_zero,
      zero_pow (Nat.sub_pos_of_lt hl).ne',zero_mul,mul_zero]

end D7.RowRec
end

-- Original module D7.RowRecProfiles
/-!
# The exact remaining profiles

Both lists contain exactly the indicated sizes. There is no uncounted
common size in either case.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma count_upper {S : Finset ℕ} (hs : ∀ p ∈ S, p ∈ L) :
    ∑ p ∈ S, L.count p ≤ L.card := by
  have he := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  exact (Finset.sum_le_sum_of_subset
    (show S ⊆ L.toFinset from fun p hp => Multiset.mem_toFinset.mpr (hs p hp))).trans he.le

lemma full_support {S : Finset ℕ} (hs : ∀ p ∈ S, p ∈ L)
    (h : ∑ p ∈ S, L.count p = L.card) : L.toFinset = S := by
  apply Finset.Subset.antisymm _ (fun p hp => Multiset.mem_toFinset.mpr (hs p hp))
  intro p hp
  by_contra he
  have hm := Multiset.mem_toFinset.mp hp
  have hu : ∀ q ∈ insert p S, q ∈ L := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · exact hm
    · exact hs _ h'
  have h' := count_upper hu
  rw [Finset.sum_insert he,h] at h'
  have hp' := Multiset.count_pos.mpr hm
  omega

def PairShape (L : Multiset ℕ) (j l : ℕ) (c : ℕ → ℚ) :=
  ∃ x y, x≠y ∧ active L c={x,y} ∧ L.toFinset={x,y} ∧
    L.count x=l ∧ L.count y=l ∧ j+1=l

def TripleShape (L : Multiset ℕ) (j l : ℕ) (c : ℕ → ℚ) :=
  ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ active L c={x,y,z} ∧ L.toFinset={x,y,z} ∧
    L.count x=2 ∧ L.count y=2 ∧ L.count z=2 ∧ j=2 ∧ l=2

lemma Obstruction.pair_shape (e : Obstruction L j l f g c T) (len : L.card=j+l+1)
    (count : (active L c).card=2) : PairShape L j l c := by
  obtain ⟨x,y,hxy,ha⟩ := Finset.card_eq_two.mp count
  have hx : x ∈ active L c := by rw [ha]; simp
  have hy : y ∈ active L c := by rw [ha]; simp
  have h0 := e.nonzero_constant hxy ha
  have hxc := e.cost x hx
  have hyc := e.cost y hy
  have hx' := (active_mem.mp hx).1
  have hy' := (active_mem.mp hy).1
  have hc := active_counts L c
  rw [ha,Finset.sum_pair hxy] at hc
  have hl := e.at_least_two
  have he := e.no_spare hx' h0 (by omega)
  have hf := e.no_spare hy' h0 (by omega)
  have all : L.toFinset={x,y} := by
    rw [←ha]
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    intro p hp
    by_contra bad
    change p ∉ active L c at bad
    have hm := Multiset.mem_toFinset.mp hp
    have hj := e.no_small hm h0
    have hu : ∀ q ∈ insert p (active L c), q∈L := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|h
      · exact hm
      · exact (active_mem.mp h).1
    have h := count_upper hu
    rw [Finset.sum_insert bad,ha,Finset.sum_pair hxy] at h
    omega
  have h := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [all,Finset.sum_pair hxy] at h
  exact ⟨x,y,hxy,ha,all,by omega,by omega,by omega⟩

lemma Obstruction.triple_shape (e : Obstruction L j l f g c T) (len : L.card=6)
    (hj : j=2) (hl : l=2) (count : (active L c).card=3) : TripleShape L j l c := by
  obtain ⟨x,y,z,hxy,hxz,hyz,ha⟩ := Finset.card_eq_three.mp count
  have hx := e.cost x (by rw [ha]; simp)
  have hy := e.cost y (by rw [ha]; simp)
  have hz := e.cost z (by rw [ha]; simp)
  have hc := active_counts L c
  have hu : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  rw [ha,Finset.sum_insert hu,Finset.sum_pair hyz] at hc
  refine ⟨x,y,z,hxy,hxz,hyz,ha,?_,by omega,by omega,by omega,hj,hl⟩
  rw [←ha]
  apply full_support (fun _ h => (active_mem.mp h).1)
  rw [ha,Finset.sum_insert hu,Finset.sum_pair hyz]
  omega

theorem Obstruction.shape (e : Obstruction L j l f g c T) :
    PairShape L j l c ∨ TripleShape L j l c := by
  rcases e.cases with ⟨len,_,count⟩|⟨len,hj,hl,count⟩
  · exact Or.inl (e.pair_shape len count)
  · exact Or.inr (e.triple_shape len hj hl count)

end D7.RowRec
end

-- Original module D7.RowRecShape
/-!
# Expanding the columns of the two exact profiles

The factorization of the size product is valid with arbitrary repeated
sizes. Clearing the indicated power then identifies each kernel.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma base_on (L : Multiset ℕ) (S : Finset ℕ) (hs : ∀ p ∈ L, p ∈ S) :
    base L=∏ p ∈ S, lin p^L.count p := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons p L ih =>
    have hp := hs p (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [base_cons,ih (fun q h => hs q (Multiset.mem_cons.mpr (Or.inr h)))]
    have eq (q : ℕ) : lin q^(if q=p then 1 else 0) = if q=p then lin q else 1 := by
      split <;> simp
    simp only [Multiset.count_cons,pow_add,eq,Finset.prod_mul_distrib,Finset.prod_ite_eq',
      ite_eq_left hp]
    rw [mul_comm,lin]

lemma base_product (L : Multiset ℕ) :
    base L=∏ p ∈ L.toFinset, lin p^L.count p :=
  base_on L _ (fun _ => Multiset.mem_toFinset.mpr)

lemma kernel_top {L : Multiset ℕ} {k p : ℕ} {Q : Poly} (hk : k≤L.count p)
    (e : base L = lin p^k*Q) : kernel L k p = Q := by
  apply mul_left_cancel₀ (pow_ne_zero k (show lin p≠0 from X_add_C_ne_zero _))
  rw [kernel_clear L k p hk,e]

variable {L : Multiset ℕ} {k l x y z : ℕ}

lemma pair_base (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l) (hy : L.count y=l) :
    base L=lin x^l * lin y^l := by
  rw [base_product,hs,Finset.prod_pair ne,hx,hy]

lemma pair_column (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l)
    (hy : L.count y=l) (hk : k≤l) (f : ℕ → ℚ) :
    column L k f =
      C (f x)*(lin x^(l-k)*lin y^l) + C (f y)*(lin y^(l-k)*lin x^l) := by
  have hP := pair_base ne hs hx hy
  have hu : kernel L k x=lin x^(l-k)*lin y^l := by
    apply kernel_top (by omega)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hP]
  have hv : kernel L k y=lin y^(l-k)*lin x^l := by
    apply kernel_top (by omega)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hP,mul_comm]
  rw [column,hs,Finset.sum_pair ne,hu,hv]

lemma triple_base (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hs : L.toFinset={x,y,z}) (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    base L=lin x^2 * lin y^2 * lin z^2 := by
  rw [base_product,hs,Finset.prod_insert (by simp [hxy,hxz] : x ∉ ({y,z} : Finset ℕ)),
    Finset.prod_pair hyz,hx,hy,hz,mul_assoc]

lemma triple_column (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=k) (hy : L.count y=k) (hz : L.count z=k) (f : ℕ → ℚ) :
    column L k f = C (f x)*(lin y^k*lin z^k) + C (f y)*(lin x^k*lin z^k)
      + C (f z)*(lin x^k*lin y^k) := by
  have hn : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  have hp : base L=lin x^k*(lin y^k*lin z^k) := by
    rw [base_product,hs,Finset.prod_insert hn,Finset.prod_pair hyz,hx,hy,hz]
  have hu : kernel L k x=lin y^k*lin z^k := kernel_top hx.ge hp
  have hv : kernel L k y=lin x^k*lin z^k := kernel_top hy.ge (by rw [hp]; ring)
  have hw : kernel L k z=lin x^k*lin y^k := kernel_top hz.ge (by rw [hp]; ring)
  rw [column,hs,Finset.sum_insert hn,Finset.sum_pair hyz,hu,hv,hw,add_assoc]

end D7.RowRec
end
