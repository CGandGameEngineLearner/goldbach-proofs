import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Uniform density spectrum of maximal square-order Paley cliques

This is a uniform finite answer to the square case of Greg Martin and
Chi Hoi Yip, Distribution of power residues over shifted subfields and
maximal cliques in generalized Paley graphs, arXiv:2403.04312v2, Conjecture
6.4. Their fixed-level constructions provide the existence direction
asymptotically. Both directions are proved below without assuming their
numerical cutoffs. The pole calculation was motivated by the prime-order
method of A. Cochrane, arXiv:2612.36673, and our earlier PaleyCliqueGap
proof. We use that verified module for the top interval, quartic estimates,
moving determinant, geometric concentration and interpolation lemmas.

* PairRank reduces the support of the moving coefficient space. A Hasse
  derivative of varying order controls the cost in small characteristic.
* Pole isolates the last nonzero row. Sizes gives uniform parameter bounds.
* Fiber extends the descent to higher powers. A separable projection gives
  a fractional linear correspondence without a degree bound in terms of p.
* Character proves uniform cancellation for bounded products directly.
* Plane handles the reciprocal chart, maximality and all dyadic levels.
  The last step transfers the result back to an arbitrary finite field.

The density statement uses Nat.dist, so the error bound has no rounding.
The threshold is deliberately coarse and independent of the field model.
-/

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

namespace PairRank
open PaleyMove PaleyDigits
variable {R : Type*}

/-! Control of the coefficient span via Hasse derivatives of varying orders.
Ordinary differentiation would leave one exceptional square of columns
for every multiple of the characteristic. -/

variable (V : Submodule K (R → K))

def weight (F : R → K[X]) (L : R → K) (r : ℕ) :=
  fun i => L i * (F i).coeff r

def attach (F : R → K[X]) (u : R → K) (a : ℕ) :=
  fun i => (X-C (u i))^a * F i

private theorem peel (F : R → K[X]) (L u : R → K) (r : ℕ)
    (h : ∀ k < r, weight F L k ∈ V) :
    weight (fun i => (X-C (u i))*F i) L r ∈ V ↔
      weight F (fun i => L i*u i) r ∈ V := by
  have he : weight (fun i => (X-C (u i))*F i) L r =
      weight (fun i => X*F i) L r - weight F (fun i => L i*u i) r := by
    funext i
    simp only [weight,sub_mul,coeff_sub,coeff_C_mul,Pi.sub_apply]
    ring
  have hm : weight (fun i => X*F i) L r ∈ V := by
    unfold weight
    cases r with
    | zero =>
      simp only [coeff_X_mul_zero,mul_zero]
      exact V.zero_mem
    | succ r =>
      simp only [coeff_X_mul]
      exact h r (by omega)
  rw [he]
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using V.sub_mem hm hx
  exact V.sub_mem hm

/-- Modulo earlier coefficients, a power of a linear polynomial acts by
its constant term, up to a harmless scalar. -/
theorem slide (F : R → K[X]) (L u : R → K) (a r : ℕ)
    (h : ∀ k < r, ∀ i ≤ a, weight F (fun z => L z*u z^i) k ∈ V) :
    weight (attach F u a) L r ∈ V ↔
      weight F (fun z => L z*u z^a) r ∈ V := by
  induction a generalizing r L with
  | zero => unfold attach; simp
  | succ a ih =>
    have hl (k : ℕ) (hk : k < r) : weight (attach F u a) L k ∈ V :=
      (ih L k (fun j hj i hi => h j (hj.trans hk) i (by omega))).mpr (h k hk a (by omega))
    have he : attach F u (a+1) = fun z => (X-C (u z))*attach F u a z := by
      funext z
      simp only [attach,pow_succ',mul_assoc]
    rw [he,peel V _ _ u r hl]
    have hs (k : ℕ) (hk : k < r) (i : ℕ) (hi : i ≤ a) :
        weight F (fun z => L z * u z * u z^i) k ∈ V := by
      simpa only [pow_succ',mul_assoc] using h k hk (i+1) (by omega)
    rw [ih _ _ hs]
    simp only [mul_assoc,pow_succ']

def item (F : R → K[X]) (L u v : R → K) (r a b : ℕ) :=
  weight F (fun i => L i * (u i ^ a * v i ^ b)) r

theorem slide_pair (F : R → K[X]) (L u v : R → K) (a b r : ℕ)
    (h : ∀ k < r, ∀ i ≤ a, ∀ j ≤ b, item F L u v k i j ∈ V) :
    weight (attach (attach F v b) u a) L r ∈ V ↔ item F L u v r a b ∈ V := by
  have hl (k : ℕ) (hk : k < r) (i : ℕ) (hi : i ≤ a) :
      weight (attach F v b) (fun z => L z * u z^i) k ∈ V := by
    apply (slide V F _ v _ k ?_).mpr
    · simpa only [item,mul_assoc] using h k hk i hi b le_rfl
    intro m hm j hj
    simpa only [item,mul_assoc] using h m (hm.trans hk) i hi j hj
  rw [slide V _ _ _ _ _ hl,slide V F _ v _ _ (fun k hk j hj => by
    simpa only [item,mul_assoc] using h k hk a le_rfl j hj)]
  simp only [item,mul_assoc]

theorem hasse_pair (u v : K) (d l : ℕ) :
    (X-C u)^l * ((X-C v)^l * hasseDeriv l (pair d u v)) =
      ∑ j ∈ range (l+1), C ((d.choose j:K) * (d.choose (l-j):K)) *
        ((X-C u)^(l-j) * ((X-C v)^j * pair d u v)) := by
  rw [pair,hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => hasseDeriv i ((X-C u)^d) * hasseDeriv j ((X-C v)^d)), mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hl : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [PaleyPole.hasse_shift_power,PaleyPole.hasse_shift_power, map_mul]
  by_cases h : j ≤ d
  · by_cases h' : l-j ≤ d
    · have hu : (X-C u)^l * (X-C u)^(d-j) = (X-C u)^(l-j)*(X-C u)^d := by
        rw [← pow_add,← pow_add,show l+(d-j) = l-j+d by omega]
      have hv : (X-C v)^l * (X-C v)^(d-(l-j)) = (X-C v)^j*(X-C v)^d := by
        rw [← pow_add,← pow_add,show l+(d-(l-j)) = j+d by omega]
      calc
        _ = ((X-C u)^l * (X-C u)^(d-j))*((X-C v)^l*(X-C v)^(d-(l-j))) *
            C (d.choose j:K) * C (d.choose (l-j):K) := by ring
        _ = _ := by rw [hu,hv]; ring
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h')]
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

def family (u v : R → K) (d : ℕ) := fun i => pair d (u i) (v i)

lemma jet_weight (F : R → K[X]) (L : R → K) (l k : ℕ) :
    weight (fun i => hasseDeriv l (F i)) L k =
      (Nat.choose (k+l) l:K) • weight F L (k+l) := by
  funext i
  simp only [weight,hasseDeriv_coeff,Pi.smul_apply,smul_eq_mul]
  ring

theorem recurrence (L u v : R → K) (d l r : ℕ)
    (hl : 0 < l) (hr : l ≤ r) (hne : (r.choose l:K) ≠ 0)
    (h : ∀ k < r, ∀ i ≤ l, ∀ j ≤ l, item (family u v d) L u v k i j ∈ V) :
    item (family u v d) L u v r l l ∈ V := by
  let F := family u v d
  let H := fun i => hasseDeriv l (F i)
  have h₁ (k : ℕ) (hk : k < r-l) (i : ℕ) (hi : i ≤ l) (j : ℕ) (hj : j ≤ l) :
      item H L u v k i j ∈ V := by
    unfold item H
    rw [jet_weight]
    exact V.smul_mem _ (h (k+l) (by omega) i hi j hj)
  have h₂ : weight (attach (attach H v l) u l) L (r-l) ∈ V := by
    let c := fun j => (d.choose j:K) * (d.choose (l-j):K)
    have he : weight (attach (attach H v l) u l) L (r-l) =
        ∑ j ∈ range (l+1), c j • weight (attach (attach F v j) u (l-j)) L (r-l) := by
      funext i
      simp only [weight,attach,H,F,family,hasse_pair,finsetSum_coeff,coeff_C_mul,mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c]
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    apply Submodule.sum_mem
    intro j hj
    have hjl := Nat.le_of_lt_succ (mem_range.mp hj)
    apply V.smul_mem
    apply (slide_pair V _ _ _ _ _ _ _ ?_).mpr
    · exact h _ (by omega) _ (by omega) _ hjl
    intro k hk i hi j' hj'
    exact h _ (by omega) _ (by omega) _ (by omega)
  have hz := (slide_pair V H L u v l l (r-l) h₁).mp h₂
  unfold item H at hz
  rw [jet_weight,Nat.sub_add_cancel hr] at hz
  exact (V.smul_mem_iff hne).mp hz

/-- Shift to lower rows unless the offset lies in one of the two strips
of width l along the edges of the exponent square. -/
theorem reduce (L u v : R → K) (d l r a b : ℕ)
    (hl : 0 < l) (hr : l ≤ r) (hne : (r.choose l:K) ≠ 0)
    (ha : l ≤ a) (hb : l ≤ b)
    (h : ∀ k < r, ∀ i ≤ a, ∀ j ≤ b, item (family u v d) L u v k i j ∈ V) :
    item (family u v d) L u v r a b ∈ V := by
  let L' := fun z => L z * (u z^(a-l) * v z^(b-l))
  have he (k i j : ℕ) : item (family u v d) L' u v k i j =
      item (family u v d) L u v k (a-l+i) (b-l+j) := by
    funext z
    simp only [item,weight,L',pow_add]
    ring
  rw [← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,← he]
  apply recurrence V _ _ _ _ _ _ hl hr hne
  intro k hk i hi j hj
  rw [he]
  exact h _ hk _ (by omega) _ (by omega)

end PairRank
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

namespace PairRank
open PaleyMove PaleyDigits
variable {R : Type*}

variable {p q e s r d h : ℕ}

lemma first_digit [Fact p.Prime] (hr : 0 < r) (hrp : r < p^(e+1)) :
    ∃ i : Fin (e+1), (p^i.val ∣ r) ∧ p^i.val ∈ J p r := by
  have hp := (Fact.out : p.Prime)
  by_cases hn : ¬ p ∣ r
  · refine ⟨0, ?_, ?_⟩
    · simp
    simp only [Fin.val_zero, pow_zero, mem_J, Nat.choose_one_right, hn, not_false_eq_true]
  have hd := not_not.mp hn
  induction e generalizing r with
  | zero =>
    rw [zero_add,pow_one] at hrp
    exact False.elim (hrp.not_ge (Nat.le_of_dvd hr hd))
  | succ e ih =>
    have hlt : r/p < p^(e+1) := (Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rw [pow_succ p (e+1)] at hrp; exact hrp)
    have hpos := Nat.div_pos (Nat.le_of_dvd hr hd) hp.pos
    have step : ∃ i : Fin (e+1), p^i.val ∣ r/p ∧ p^i.val ∈ J p (r/p) := by
      by_cases hx : p ∣ r/p
      · exact ih hpos hlt (not_not.mpr hx) hx
      exact ⟨0,by simp,by simp [mem_J,hx]⟩
    obtain ⟨i,hi,hs⟩ := step
    refine ⟨i.succ, ?_, ?_⟩
    · rw [Fin.val_succ,pow_succ]
      exact (mul_dvd_mul_right hi p).trans (dvd_of_eq (Nat.div_mul_cancel hd))
    rw [Fin.val_succ,pow_succ',J_split,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨Nat.zero_le _,hs⟩

/-- For each digit position, the two strips need only be stored at
multiples of the corresponding power of p. -/
abbrev Index (p e s d : ℕ) := (Fin s × Fin s) ⊕
  (Σ i : Fin (e+1), Fin (2*d / p^i.val) × Fin (p^i.val) × Fin s × Bool)

def listedAt (L u v : R → K) (p e s d : ℕ) : Index p e s d → (R → K)
  | .inl (a,b) => item (family u v d) L u v 0 a.val b.val
  | .inr ⟨i,j,a,b,f⟩ => item (family u v d) L u v ((j.val+1)*p^i.val)
      (if f then a.val else b.val) (if f then b.val else a.val)

lemma index_bound (hd : 2*d = q+1) (hs : s ≤ q) (p e : ℕ) :
    Fintype.card (Index p e s d) ≤ 4*s*(e+2)*q := by
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,
    Fintype.card_bool]
  have hle (i : Fin (e+1)) : 2*d / p^i.val * (p^i.val * (s*2)) ≤ 4*s*q := by
    rw [← mul_assoc]
    have h₁ := Nat.div_mul_le_self (2*d) (p^i.val)
    have h₂ : 2*d ≤ 2*q := by omega
    linarith only [Nat.mul_le_mul_right (s*2) (h₁.trans h₂)]
  have hm := Finset.sum_le_sum (s := (univ : Finset (Fin (e+1)))) (fun i _ => hle i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hm
  linarith only [hm,Nat.mul_le_mul_left s hs,Nat.zero_le (s*q)]

variable {ι : Type*}

def rows (L : ι → R → K) (u v : R → K) (p e s d : ℕ) :=
  Submodule.span K (Set.range fun t : ι × Index p e s d =>
    listedAt (L t.1) u v p e s d t.2)

lemma rows_bound [Fintype ι] (L : ι → R → K) (u v : R → K)
    (hd : 2*d = q+1) (hs : s ≤ q) (p e : ℕ) :
    Module.finrank K (rows L u v p e s d) ≤
      Fintype.card ι * (4*s*(e+2)*q) := by
  refine (finrank_range_le_card (R := K) (fun t : ι × Index p e s d =>
    listedAt (L t.1) u v p e s d t.2)).trans ?_
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (index_bound hd hs p e)

theorem item_mem [Fact p.Prime] (L : ι → R → K) (u v : R → K)
    [CharP K p] (hd : 2*d < p^(e+1)) (j : ι)
    {a b : ℕ} (hr : r ≤ 2*d) (ha : a < s) (hb : b < s) :
    item (family u v d) (L j) u v r a b ∈ rows L u v p e s d := by
  induction r using Nat.strong_induction_on generalizing a b with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with hz|hz
    · subst r
      exact Submodule.subset_span
        ⟨(j,Sum.inl (⟨a,ha⟩,⟨b,hb⟩)), rfl⟩
    obtain ⟨i,hi,hJ⟩ := first_digit hz (hr.trans_lt hd)
    have hp := (Fact.out : p.Prime).pos
    have hpos : 0 < p^i.val := by positivity
    have hle := Nat.le_of_dvd hz hi
    have hdv := Nat.div_pos hle hpos
    have hlow : r / p^i.val - 1 < 2*d / p^i.val := by
      have := Nat.div_le_div_right (c := p^i.val) hr
      omega
    let z : Fin (2*d / p^i.val) := ⟨_,hlow⟩
    have he : (z.val+1)*p^i.val = r := by
      dsimp [z]
      rw [Nat.sub_add_cancel hdv, Nat.div_mul_cancel hi]
    by_cases h₁ : a < p^i.val
    · apply Submodule.subset_span
      refine ⟨(j,.inr ⟨i,z,⟨a,h₁⟩,⟨b,hb⟩,true⟩),?_⟩
      simp only [listedAt,he,ite_true]
    by_cases h₂ : b < p^i.val
    · apply Submodule.subset_span
      refine ⟨(j,.inr ⟨i,z,⟨b,h₂⟩,⟨a,ha⟩,false⟩),?_⟩
      simp [listedAt,he]
    have hn : (Nat.choose r (p^i.val):K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff K p _).mp (mem_J.mp hJ)
    exact reduce _ _ _ _ _ _ _ _ _ hpos hle hn (le_of_not_gt h₁) (le_of_not_gt h₂)
      (fun k hk _ h₁ _ h₂ => ih k hk (hk.le.trans hr) (h₁.trans_lt ha) (h₂.trans_lt hb))

theorem evaluation [Fact p.Prime] (L : ι → R → K) (u v : R → K)
    [CharP K p] (hd : 2*d < p^(e+1)) (j : ι) (a b : Fin s) (t : K) :
    (fun i => L j i * (u i ^ a.val * v i ^ b.val) * ((t-u i)^d * (t-v i)^d)) ∈
      rows L u v p e s d := by
  have he : (fun i => L j i * (u i ^ a.val * v i ^ b.val) * ((t-u i)^d * (t-v i)^d)) =
      ∑ r ∈ range (2*d+1), t^r • item (family u v d) (L j) u v r a.val b.val := by
    funext i
    rw [← pair_eval, eval_eq_sum_range, pair_natDegree, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [item,weight,family,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _
    (item_mem L u v hd j (by simpa using hr) a.isLt b.isLt)

end PairRank
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

namespace PairRank
open PaleyMove PaleyDigits
variable {R : Type*}

variable {p e q h d n s : ℕ} {S : Finset K}

/-- A coefficient-space version of Hermite interpolation at arbitrary
multiplicity. A separating functional would yield too many roots. -/
theorem hermite [Fintype R] (hc : n < S.card * h)
    (F : R → K[X]) (V : Submodule K (R → K)) (hF : ∀ i, (F i).natDegree ≤ n)
    (hv : ∀ t ∈ S, ∀ j < h, (fun i => eval t (hasseDeriv j (F i))) ∈ V)
    (k : ℕ) : (fun i => (F i).coeff k) ∈ V := by
  classical
  by_contra hm
  obtain ⟨f, hf, hV⟩ := Submodule.exists_le_ker_of_notMem hm
  let c : R → K := fun i => f (Pi.single i 1)
  have rep : ∀ u : R → K, f u = ∑ i, c i * u i := by
    intro u
    have hu : u = ∑ i, u i • (Pi.single i (1 : K) : R → K) := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  let P : K[X] := ∑ i, C (c i) * F i
  have hP : P ≠ 0 := by
    intro hz
    have hco : P.coeff k = f (fun i => (F i).coeff k) := by
      simp only [P,finsetSum_coeff,coeff_C_mul,rep]
    exact hf (by rw [← hco,hz,coeff_zero])
  have hd : P.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (hF i)
  apply hc.not_ge
  refine (PaleyPole.multiplicity_count hP ?_).trans hd
  intro t ht
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro j hj
  have hz : f (fun i => eval t (hasseDeriv j (F i))) = 0 := hV (hv t ht j hj)
  have hlin (u : K) (g : K[X]) :
      hasseDeriv j (C u * g) = C u * hasseDeriv j g := by
    rw [C_mul', C_mul', map_smul]
  rw [taylor_coeff]
  simpa only [P,map_sum,hlin,eval_finsetSum,eval_mul,eval_C,rep] using hz

def mono (x z : R → K) (h : ℕ) (j : Fin h × Fin h) :=
  fun i => x i ^ j.1.val * z i ^ j.2.val

lemma shifted (V : Submodule K (R → K)) (x L : R → K) (t : K) (j : ℕ)
    (h : ∀ i ≤ j, (fun r => x r ^ i * L r) ∈ V) :
    (fun r => (t-x r)^j * L r) ∈ V := by
  induction j generalizing L with
  | zero => simpa using h 0 le_rfl
  | succ j ih =>
    have h₁ := ih L (fun i hi => h i (by omega))
    have h₂ := ih (fun r => x r * L r) (fun i hi => by
      simpa only [pow_succ,mul_assoc] using h (i+1) (by omega))
    convert V.sub_mem (V.smul_mem t h₁) h₂ using 1
    funext r
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

lemma shifted_pair (V : Submodule K (R → K)) (x z L : R → K) (t : K)
    {i j : ℕ} (hi : i < h) (hj : j < h)
    (hm : ∀ a : Fin h × Fin h, (fun r => mono x z h a r * L r) ∈ V) :
    (fun r => (t-x r)^i * ((t-z r)^j * L r)) ∈ V := by
  apply shifted
  intro a ha
  have he : (fun r => x r^a * ((t-z r)^j * L r)) =
      fun r => (t-z r)^j * (x r^a * L r) := by funext;ring
  rw [he]
  apply shifted
  intro b hb
  convert hm (⟨a,by omega⟩,⟨b,by omega⟩) using 1
  funext r
  simp only [mono]
  ring

lemma local_jet (V : Submodule K (R → K)) (x z L : R → K) (t : K)
    (hn : n+1 = d+h) {r : ℕ} (hr : r < h)
    (hm : ∀ a : Fin h × Fin h, (fun i =>
      mono x z h a i * L i * ((t-x i)^d*(t-z i)^d)) ∈ V) :
    (fun i => eval t (hasseDeriv r (C (L i) * pair n (x i) (z i)))) ∈ V := by
  let M := fun i => L i * ((t-x i)^d*(t-z i)^d)
  have hm' (a : Fin h × Fin h) : (fun i => mono x z h a i * M i) ∈ V := by
    simpa only [M,mul_assoc] using hm a
  have he : (fun i => eval t (hasseDeriv r (C (L i) * pair n (x i) (z i)))) =
      ∑ j ∈ range (r+1), ((n.choose j:K) * (n.choose (r-j):K)) •
        (fun i => (t-x i)^(h-1-j) * ((t-z i)^(h-1-(r-j))*M i)) := by
    funext i
    rw [C_mul',map_smul,← C_mul',eval_mul,eval_C,pair,hasseDeriv_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => hasseDeriv a ((X-C (x i))^n) * hasseDeriv b ((X-C (z i))^n)),
      eval_finsetSum,Finset.mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [PaleyPole.hasse_shift_power,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      Pi.smul_apply,smul_eq_mul,M]
    rw [show n-j = d+(h-1-j) by omega,
        show n-(r-j) = d+(h-1-(r-j)) by omega, pow_add,pow_add]
    ring
  rw [he]
  exact V.sum_mem fun j _ => V.smul_mem _ (shifted_pair V x z M t (by omega) (by omega) hm')

theorem transfer [Fintype R] [CharP K p] [Fact p.Prime] (hd : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hc : 2*n < S.card*h)
    (x z u v : R → K)
    (hx : ∀ i, ∀ t ∈ S, (t - x i)^d = (t^q - u i)^d)
    (hz : ∀ i, ∀ t ∈ S, (t - z i)^d = (t^q - v i)^d)
    (a b : Fin s) (k : ℕ) :
    (fun i => (C (u i^a.val * v i^b.val) * pair n (x i) (z i)).coeff k) ∈
      rows (mono x z h) u v p e s d := by
  apply hermite hc
  · intro i
    exact (natDegree_C_mul_le _ _).trans_eq (pair_natDegree ..)
  intro t ht j hj
  apply local_jet _ x z (fun i => u i^a.val * v i^b.val) _ hn hj
  intro l
  simp_rw [fun i => hx i t ht,fun i => hz i t ht]
  exact evaluation (mono x z h) u v hd l a b (t^q)

end PairRank
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

namespace PairRank
open PaleyMove PaleyDigits
variable {R : Type*}

variable {p e q h d n s : ℕ} {S : Finset K}

/-- A relation with an explicit set of allowed derivative orders. -/
def Supported (S : Finset K) (q n s : ℕ) (U : Finset ℕ) : Prop :=
  ∃ c : Fin n → Fin s → Fin s → K[X],
    c ≠ 0 ∧ (∀ r a b, (c r a b).natDegree < q) ∧
    (∀ r : Fin n, r.val ∉ U → ∀ a b, c r a b = 0) ∧
    ∀ z ∈ S, ∀ w ∈ S,
      ∑ r : Fin n, ∑ a : Fin s, ∑ b : Fin s,
        c r a b * C ((z^q)^a.val * (w^q)^b.val) *
          hasseDeriv r.val ((X-C z)^n * (X-C w)^n) = 0

private lemma room {A t : ℕ} (hn : n ≤ q) (hs : 0 < s) (hq : 0 < q)
    (ha : A ≤ h*h*(4*s*(e+2)*q))
    (hbig : 12*h*h*(e+2)*q < t*s) :
    (q+2*n)*A < t*(s*s)*q := by
  calc
    _ ≤ (3*q)*(h*h*(4*s*(e+2)*q)) := Nat.mul_le_mul (by omega) ha
    _ = (12*h*h*(e+2)*q)*(s*q) := by ring
    _ < (t*s)*(s*q) := Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos hs hq)
    _ = _ := by ring

theorem relation [Fact p.Prime] [CharP K p]
    (hd : 2*d = q+1) (hpow : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hnq : n ≤ q) (hc : 2*n < S.card*h)
    (hs : 0 < s) (hsq : s ≤ q) {U : Finset ℕ} (hu : ∀ r ∈ U, r < n)
    (hbig : 12*h*h*(e+2)*q < U.card*s)
    (he : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^q-z^q)^d) :
    Supported S q n s U := by
  classical
  let x : S × S → K := fun i => i.1.val
  let z : S × S → K := fun i => i.2.val
  let Y : S × S → K := fun i => (x i)^q
  let Z : S × S → K := fun i => (z i)^q
  let W := rows (mono x z h) Y Z p e s d
  let A : U × Fin s × Fin s → S × S → K[X] :=
    fun j i => C (Y i ^ j.2.1.val * Z i ^ j.2.2.val) *
      hasseDeriv j.1.val (pair n (x i) (z i))
  have hm : ∀ j k, (fun i => (A j i).coeff k) ∈ W := by
    intro j k
    have ht := transfer hpow hn hc x z Y Z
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
    apply room hnq hs hq0 _ hbig
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      rows_bound (mono x z h) Y Z hd hsq p e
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

end PairRank
end PaleyLimit

end

/-!
# Lifting pole columns without a full binomial row

We adapt our earlier PaleyCliqueGap.Rows arguments to arbitrary q and
arbitrary characteristic. Moving the binomial factor into the unknown
keeps the lifting valid even when many of its values vanish.
-/

noncomputable section
namespace PaleyLimit.Pole

open Finset Polynomial PaleyPair PaleyPole PaleyDigits

variable {K : Type*} [Field K]

lemma column_values {S : Finset K} {q n J s : ℕ} (hJ : J ≤ n)
    (hi : PaleyPair.PoleIndependent S q J s) {z : K} (hz : z ∈ S)
    (B : ℕ → Fin s → K) (hbig : ∀ j, J ≤ j → ∀ b, B j b = 0)
    (h : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
       B j b * ((z-w)^(n-j) * (w^q)^b.val) = 0) :
    ∀ j b, B j b = 0 := by
  let f := fun (j : Fin J) (b : Fin s) => B j.val b
  have hf : f = 0 := by
    apply hi z hz
    intro w hw hwz
    have hw' : z-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
    apply mul_left_cancel₀ (pow_ne_zero n hw')
    rw [mul_zero]
    refine Eq.trans ?_ (h w hw)
    let g := fun j : ℕ => ∑ b : Fin s,
      B j b * ((z-w)⁻¹^j * (w^q)^b.val)
    change (z-w)^n * (∑ j : Fin J, g j.val) = _
    rw [Fin.sum_univ_eq_sum_range g, mul_sum]
    rw [← sum_subset (range_mono hJ)
      (f := fun j => ∑ b : Fin s, B j b * ((z-w)^(n-j) *
        (w^q)^b.val)) (by
          intro j _ hj
          have hjJ : J ≤ j := Nat.le_of_not_lt (fun hlt => hj (mem_range.mpr hlt))
          simp [hbig j hjJ])]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := (mem_range.mp hj).le.trans hJ
    dsimp only [g]
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [pow_sub₀ _ hw' hjn, inv_pow]
    ring
  intro j b
  by_cases hj : j < J
  · exact congrFun (congrFun hf ⟨j,hj⟩) b
  exact hbig j (by omega) b

theorem lift {S : Finset K} {q n J s : ℕ} (hJ : J ≤ n)
    (hi : PaleyPair.PoleIndependent S q J s) {z : K} (hz : z ∈ S)
    (A : ℕ → Fin s → K[X]) (hpow : ∀ j b, (X-C z)^j ∣ A j b)
    (h : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
       A j b * ((X-C w)^(n-j) * C (w^q)^b.val) = 0) :
    ∀ t ≤ J, ∀ j b, (X-C z)^t ∣ A j b := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have hd : ∀ j b, ∃ B, A j b = (X-C z)^t * B := ih (by omega)
    choose B hB using hd
    have hne := pow_ne_zero t (X_sub_C_ne_zero z)
    have hbig : ∀ j, J ≤ j → ∀ b, (B j b).eval z = 0 := by
      intro j hj b
      have hhigh : (X-C z)^(t+1) ∣ A j b :=
        dvd_trans (pow_dvd_pow _ (by omega : t+1 ≤ j)) (hpow j b)
      rw [pow_succ, hB, mul_dvd_mul_iff_left hne] at hhigh
      exact dvd_iff_isRoot.mp hhigh
    have hval : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
        (B j b).eval z * ((z-w)^(n-j) * (w^q)^b.val) = 0 := by
      intro w hw
      have hpoly : ∑ j ∈ range n, ∑ b : Fin s,
          B j b * ((X-C w)^(n-j) * C (w^q)^b.val) = 0 := by
        apply mul_left_cancel₀ hne
        rw [mul_zero]
        refine Eq.trans ?_ (h w hw)
        simp only [mul_sum, hB, mul_assoc]
      simpa only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_zero]
        using congrArg (eval z) hpoly
    have hout := column_values hJ hi hz (fun j b => (B j b).eval z) hbig hval
    intro j b
    rw [pow_succ, hB, mul_dvd_mul_iff_left hne]
    exact dvd_iff_isRoot.mpr (hout j b)

/-- The elimination needs only the final pivot and the short integer differences. -/
theorem short_band {p n : ℕ} [CharP K p] (m : Fin n)
    (D : K[X]) (k u : ℕ) (A : Fin n → K[X]) (hku : k ≤ m.val) (hm : m.val ≤ u)
    (hu : k < p) (hnz : ((u+k).choose m.val : K) ≠ 0)
    (haway : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A r)
    (hrow : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K u j r.val) * A r) :
    D ∣ A m := by
  induction k generalizing u A with
  | zero =>
    have h := hrow 0 le_rfl
    rw [← add_sum_erase _ _ (mem_univ m)] at h
    have hrest : D ∣ ∑ r ∈ univ.erase m, C (band K u 0 r.val) * A r := by
      apply dvd_sum
      intro r hr
      have hne : r.val ≠ m.val := fun e => (mem_erase.mp hr).1 (Fin.ext e)
      exact dvd_mul_of_dvd_right (haway r (by omega)) _
    have htop := dvd_sub h hrest
    rw [add_sub_cancel_right, band, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at htop
    exact remove_scalar (by simpa using hnz) htop
  | succ k ih =>
    let l := m.val-(k+1)
    let A' : Fin n → K[X] := fun r => C ((r.val:K)-l) * A r
    have haw : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A' r := by
      intro r hr
      by_cases he : r.val = l
      · simp [A', he]
      · exact dvd_mul_of_dvd_right (haway r (by dsimp [l] at he; omega)) _
    have hrow' : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K (u+1) j r.val) * A' r := by
      intro j hj
      have h1 := hrow j (by omega)
      have h2 := hrow (j+1) (by omega)
      have h3 := dvd_add (dvd_mul_of_dvd_right h2 (C ((u:K)+1)))
        (dvd_mul_of_dvd_right (dvd_add h1 h2) (C ((j:K)-l)))
      convert h3 using 1
      simp only [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro r _
      dsimp [A']
      rw [← mul_assoc, ← map_mul, ← band_step]
      simp only [map_add, map_mul]
      ring
    have htop := ih (u+1) A' (by omega) (by omega) (by omega)
      (by rw [show u+1+k = u+(k+1) by omega];exact hnz) haw hrow'
    have hml : (m.val:K) - l ≠ 0 := by
      rw [← Nat.cast_sub (by dsimp [l]; omega), Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by dsimp [l]; omega) (by omega)
    exact remove_scalar hml htop

lemma frobenius_at {p e q N s : ℕ} [Fact p.Prime] [CharP K p] (hq : q = p^e) (hNq : N ≤ q)
    (z : K) (A : Fin s → K[X])
    (h : (X - C z) ^ N ∣ ∑ i : Fin s, A i * C ((z ^ q) ^ i.val)) :
    (X - C z) ^ N ∣ ∑ i : Fin s, A i * X ^ (q * i.val) := by
  have hbase : (X - C z) ^ N ∣ X ^ q - C (z ^ q) := by
    rw [map_pow, hq,← sub_pow_char_pow]
    exact pow_dvd_pow _ (hNq.trans_eq hq)
  have hdiff : (X - C z) ^ N ∣
      (∑ i : Fin s, A i * X ^ (q * i.val)) -
      (∑ i : Fin s, A i * C ((z ^ q) ^ i.val)) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← mul_sub, pow_mul, map_pow]
    exact dvd_mul_of_dvd_right (dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)) _
  simpa only [sub_add_cancel] using dvd_add hdiff h

theorem degree {p e q N s : ℕ} [Fact p.Prime] [CharP K p] (hq : q = p^e) (hNq : N ≤ q)
    {S : Finset K} (hsize : q * s ≤ S.card * N)
    (A : Fin s → K[X]) (hA : ∀ i, (A i).natDegree < q)
    (i : Fin s) (hi : A i ≠ 0)
    (h : ∀ z ∈ S, (X-C z)^N ∣ ∑ j : Fin s, A j * C ((z^q)^j.val)) : False := by
  let f := ∑ j : Fin s, A j * X ^ (q * j.val)
  have hf : f ≠ 0 := by
    intro e
    have hcoeff := block_coeff A hA i (hA i)
    change f.coeff _ = _ at hcoeff
    rw [e, coeff_zero, coeff_natDegree] at hcoeff
    exact hi (leadingCoeff_eq_zero.mp hcoeff.symm)
  have hdeg : f.natDegree ≤ q*s-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have hj := Nat.mul_le_mul_left q (show j.val+1 ≤ s from j.isLt)
    rw [Nat.mul_add, Nat.mul_one] at hj
    have := hA j
    omega
  have hroots : S.card * N ≤ f.natDegree :=
    multiplicity_count hf (fun z hz => frobenius_at hq hNq z A (h z hz))
  have hpos : 0 < q*s := Nat.mul_pos (by rw [hq];exact pow_pos (Fact.out : p.Prime).pos _) (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  omega

theorem isolate {S : Finset K} {q n J N s : ℕ} (hJ : J ≤ n)
    (hi : PoleIndependent S q J s) {z : K} (hz : z ∈ S)
    (c : Fin n → Fin s → Fin s → K[X]) (m : Fin n)
    (htop : ∀ r : Fin n, m < r → ∀ a b, c r a b = 0)
    (h : ∀ w ∈ S, ∑ r : Fin n, ∑ a : Fin s, ∑ b : Fin s,
        c r a b * C ((z ^ q) ^ a.val * (w ^ q) ^ b.val) *
          hasseDeriv r.val ((X - C z) ^ n * (X - C w) ^ n) = 0)
    {j : ℕ} (hj : j+N ≤ J) (hc : (n.choose j:K) ≠ 0) (b : Fin s) :
    (X-C z)^N ∣ jetSum q c z m j b := by
  let A := fun j b => (X-C z)^j * (C (n.choose j:K)*jetSum q c z m j b)
  have hz' : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
       A j b * ((X-C w)^(n-j) * C (w^q)^b.val) = 0 := by
    intro w hw
    refine Eq.trans ?_ (pole_identity q c z w m htop (h w hw))
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro a _
    simp only [map_mul,map_pow]
    unfold A
    ring
  have hd := lift hJ hi hz A (fun _ _ => dvd_mul_right _ _) hz' J le_rfl j b
  have he := dvd_trans (pow_dvd_pow (X-C z) hj) hd
  unfold A at he
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero z))] at he
  exact remove_scalar hc he

end PaleyLimit.Pole

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

namespace Pole

open PaleyPair PaleyPole PaleyDigits PairRank

variable {p q e n s N W : ℕ}

/-- Two ways to recover a top row. The first eliminates a short band in
the prime digit. The second takes just one column at a longer gap. -/
def Access (p n N W : ℕ) : Prop :=
  (2*N ≤ W ∧ N ≤ n % p ∧ n % p+N ≤ p) ∨
    ∃ i : ℕ, p^i+N ≤ W ∧ n % (p^i)+N ≤ p^i

lemma low_high [Fact p.Prime] {m : ℕ} (hm : m ∈ J p n) (i : ℕ) :
    m % (p^i) ∈ J p n ∧ m-m % (p^i) ∈ J p n := by
  have hp := (Fact.out : p.Prime).pos
  have hzero (n : ℕ) : 0 ∈ J p n := by
    rw [mem_J,Nat.choose_zero_right]
    exact (Fact.out : p.Prime).not_dvd_one
  have hj : m % (p^i) ∈ J p n ∧ p^i*(m/p^i) ∈ J p n := by
    induction i generalizing n m with
    | zero => simpa [Nat.mod_one] using And.intro (hzero n) hm
    | succ i ih =>
      obtain ⟨hl,hh⟩ := J_split.mp hm
      obtain ⟨hc,hd⟩ := ih hh
      rw [pow_succ',J_split,Nat.mod_mod_of_dvd _ (dvd_mul_right ..),
        Nat.mod_mul_right_div_self,J_split (i := p*p^i*(m/(p*p^i))),
        mul_assoc, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp,← Nat.div_div_eq_div_mul]
      exact ⟨⟨hl,hc⟩,Nat.zero_le _,hd⟩
  rw [show m-m % (p^i) = p^i*(m/p^i) by have := Nat.mod_add_div m (p^i);omega]
  exact hj

lemma zero_before [Fact p.Prime] [CharP K p] {m r i : ℕ}
    (hg : n % (p^i)+N ≤ p^i) (hr : r < m) (hn : m < r+N) :
    band K n (m % (p^i)) r = 0 := by
  unfold band
  split
  next hj =>
    rw [CharP.cast_eq_zero_iff K p]
    by_contra h
    have h₁ := J_mod_pow_le (mem_J.mpr h) i
    have h₂ : (r-m % (p^i))+(m-r) = p^i*(m/p^i) := by
      have := Nat.mod_add_div m (p^i)
      omega
    have h₃ := congrArg (· % p^i) h₂
    rw [Nat.mul_mod_right, ← Nat.mod_add_mod, Nat.mod_eq_of_lt
      (show (r-m % (p^i)) % (p^i)+(m-r) < p^i by omega)] at h₃
    exact (Nat.ne_of_gt ((Nat.sub_pos_of_lt hr).trans_le (Nat.le_add_left ..))) h₃
  rfl

lemma short_pivot [Fact p.Prime] {m k : ℕ} (hm : m ∈ J p n)
    (hk : n % p + k < p) : m ∈ J p (n+k) := by
  obtain ⟨hx,hy⟩ := J_split.mp hm
  have he : n+k = (n % p+k)+p*(n/p) := by have := Nat.mod_add_div n p;omega
  rw [he,J_block hk]
  exact ⟨by omega,hy⟩

lemma support_cast [CharP K p] {j : ℕ} (hj : j ∈ J p n) :
    (n.choose j : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp (mem_J.mp hj)

/-- The access condition depends only on the binomial row. No sparsity
or digit separation condition on the chosen supported orders is needed. -/
theorem recover [Fact p.Prime] [CharP K p] (hN : 0 < N)
    (hA : Access p n N W) (m : Fin n) (hm : m.val ∈ J p n)
    (D : K[X]) (A : Fin n → K[X])
    (haway : ∀ r : Fin n, r.val+N ≤ m.val ∨ m.val < r.val → D ∣ A r)
    (hrow : ∀ j, j+N ≤ W → j ∈ J p n →
      D ∣ ∑ r : Fin n, C (band K n j r.val)*A r) :
    D ∣ A m := by
  rcases hA with ⟨hw,h₁,h₂⟩|⟨i,hw,h₂⟩
  · let k := min m.val (N-1)
    have hk : k < N := by dsimp [k];omega
    refine short_band (p := p) m D k n A (min_le_left ..) m.isLt.le (by omega)
      (support_cast (p := p) (short_pivot hm (by omega))) ?_ ?_
    · intro r hr
      exact haway r (by dsimp [k] at hr; omega)
    intro j hj
    apply hrow j (by omega)
    rw [J_split,Nat.mod_eq_of_lt (show j < p by omega),Nat.div_eq_of_lt (show j < p by omega)]
    exact ⟨by omega,mem_J.mpr (by rw [Nat.choose_zero_right];exact
      (Fact.out : p.Prime).not_dvd_one)⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hj := Nat.mod_lt m.val (show 0 < p^i by positivity)
  obtain ⟨hl,hh⟩ := low_high hm i
  have hd := hrow _ (by exact (Nat.add_le_add_right hj.le N).trans hw) hl
  rw [← add_sum_erase _ _ (mem_univ m)] at hd
  have hr : D ∣ ∑ r ∈ univ.erase m, C (band K n (m.val % (p^i)) r.val)*A r := by
    apply dvd_sum
    intro r h
    have hne : r.val ≠ m.val := fun ht => (mem_erase.mp h).1 (Fin.ext ht)
    by_cases hc : r.val+N ≤ m.val ∨ m.val < r.val
    · exact dvd_mul_of_dvd_right (haway r hc) _
    rw [zero_before h₂ (by omega) (by omega), map_zero, zero_mul]
    exact dvd_zero _
  have he := dvd_sub hd hr
  rw [add_sub_cancel_right,band,ite_eq_left (Nat.mod_le ..)] at he
  exact remove_scalar (support_cast hh) he

theorem obstruction [Fact p.Prime] [CharP K p] (hq : q = p^e) {S : Finset K}
    (hN : 0 < N) (hNq : N ≤ q) (hW : W ≤ n)
    (hA : Access p n N W) (hsize : q*s ≤ S.card*N)
    {U : Finset ℕ} (hu : U ⊆ J p n)
    (hr : Supported S q n s U) (hi : PoleIndependent S q W s) : False := by
  obtain ⟨c,hc,hdeg,hsub,he⟩ := hr
  obtain ⟨m,a,b,hm,htop⟩ := highest_row c hc
  have hmu : m.val ∈ U := by
    by_contra hn
    exact hm (hsub _ hn a b)
  refine degree hq hNq hsize (fun j => c m j b) (fun j => hdeg m j b) a hm ?_
  intro z hz
  have hs : (X-C z)^N ∣ jetTerm q c z m m b := by
    apply recover hN hA m (hu hmu) _ (fun r => jetTerm q c z m r b)
    · intro r hr
      rcases hr with hl|hl
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show N ≤ m.val-r.val by omega)) _
      simp [jetTerm,atMark,htop r hl]
    intro j hj hj'
    exact isolate hW hi hz c m htop (he _ hz) hj (support_cast hj') b
  simpa only [jetTerm,Nat.sub_self,pow_zero,one_mul,atMark] using hs

/-- On a clique, sufficient available orders force a short bivariate
relation through every mark. -/
theorem curve [Fact p.Prime] [CharP K p] (hq : q = p^e)
    {d h : ℕ} (hd : 2*d = q+1) (hpow : 2*d < p^(e+1))
    (hn : n+1 = d+h) (hnq : n ≤ q) {S : Finset K} (hc : 2*n < S.card*h)
    (hs : 0 < s) (hsq : s ≤ q) {U : Finset ℕ} (ht : ∀ r ∈ U, r < n)
    (hu : U ⊆ J p n) (hbig : 12*h*h*(e+2)*q < U.card*s)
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
    (relation hd hpow hn hnq hc hs hsq ht hbig he) hi

end Pole
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset


namespace Sizes
open PaleyDigits

variable {p e q k h n b s N W : ℕ}

/-- The cost of the power-of-p block is only needed above exponent two. -/
def loss (p e : ℕ) := if e ≤ 2 then 1 else p

def digit (p : ℕ) := (p+1)/2

lemma digit_bound (p : ℕ) : p ≤ 2*digit p := by unfold digit; omega

lemma digit_square (hp : 3 ≤ p) (hodd : Odd p) : 4*p ≤ 3*(digit p)^2 := by
  have ht : 2*digit p ≤ p+1 := by unfold digit;omega
  have hu : p+1 ≤ 2*digit p := by
    obtain ⟨r,hr⟩ := hodd
    unfold digit
    omega
  nlinarith

/-- Three powers of the exponent can be absorbed at bounded characteristic. -/
theorem absorb (h₂ : 4*p ≤ 3*(digit p)^2) (i : ℕ) :
    (i+12)^3 * p^i ≤ 1728 * (digit p ^ i)^2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs : 3*(i+1+12)^3 ≤ 4*(i+12)^3 := by ring_nf; omega
    have hstep : (i+1+12)^3*p ≤ (i+12)^3*(digit p)^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
      linarith only [Nat.mul_le_mul_right p hs, Nat.mul_le_mul_left ((i+12)^3) h₂]
    calc
      _ = ((i+1+12)^3*p) * p^i := by rw [pow_succ p]; ring
      _ ≤ ((i+12)^3*(digit p)^2) * p^i := Nat.mul_le_mul_right _ hstep
      _ = ((i+12)^3*p^i) * (digit p)^2 := by ring
      _ ≤ _ := by
        rw [pow_succ (digit p) i,mul_pow,← mul_assoc 1728]
        exact Nat.mul_le_mul_right _ ih

lemma growth_long (h₂ : 4*p ≤ 3*(digit p)^2) (i : ℕ) :
    (i+3+2)^3 * p^2 * p^(i+3) * p ≤ 110592 * (digit p ^ (i+3))^2 := by
  have hbase : p^6 ≤ 64*((digit p)^3)^2 := by
    apply (Nat.pow_le_pow_left (digit_bound p) 6).trans
    exact le_of_eq (by ring)
  calc
    _ = ((i+3+2)^3*p^i)*p^6 := by ring
    _ ≤ ((i+12)^3*p^i)*p^6 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ ≤ 1728*(digit p^i)^2*(64*((digit p)^3)^2) :=
        Nat.mul_le_mul (absorb h₂ i) hbase
    _ = _ := by ring

lemma growth_short (he' : e ≤ 2) :
    (p^e)^2 ≤ 16*(digit p^e)^2 := by
  have ht : 2^e ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) he'
  have h := Nat.pow_le_pow_left (digit_bound p) e
  rw [mul_pow] at h
  have hb := h.trans (Nat.mul_le_mul_right (digit p^e) ht)
  exact (Nat.pow_le_pow_left hb 2).trans_eq (by ring)

def growthCut (A : ℕ) := (110592*A+2)^(110592*A+2)

/-- The squared gain in binomial support beats every fixed constant.
This elementary bound is intended for existence, not threshold estimates. -/
theorem growth (hp : 3 ≤ p) (hodd : Odd p) (he : 1 ≤ e)
    (A : ℕ) (hlarge : growthCut A ≤ p^e) :
    A * loss p e ^ 2 * (e+2)^2 * p^e ≤ (digit p ^ e)^2 := by
  let B := 110592*A+2
  have hbig : 110592*A ≤ p*(e+2) := by
    by_contra! h
    have hp' : p < B := by dsimp [B]; nlinarith
    have he' : e < B := by dsimp [B]; nlinarith
    have hc : p^e < B^B := (Nat.pow_lt_pow_left hp' (by omega : e ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega) he'.le)
    exact hc.not_ge hlarge
  by_cases h : e ≤ 2
  · rw [loss,ite_eq_left h,one_pow,mul_one]
    have ht : 16 * A * (e+2)^2 ≤ p^e := by
      have hlo : p ≤ p^e := Nat.le_self_pow (by omega) p
      have hq : 110592*A ≤ p*4 := hbig.trans (Nat.mul_le_mul_left p (by omega))
      have hx := Nat.mul_le_mul_left (16*A) (Nat.pow_le_pow_left (show e+2 ≤ 4 by omega) 2)
      linarith only [hlo,hq,hx,Nat.zero_le A]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
    linarith only [Nat.mul_le_mul_right (p^e) ht, growth_short (p := p) h]
  rw [loss,ite_eq_right h]
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ e by omega)
  rw [add_comm] at hi
  subst e
  have hl := growth_long (digit_square hp hodd) i
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 110592 by decide)
  calc
    _ = (110592*A) * (p^2*(i+3+2)^2*p^(i+3)) := by ring
    _ ≤ (p*(i+3+2)) * (p^2*(i+3+2)^2*p^(i+3)) := Nat.mul_le_mul_right _ hbig
    _ = (i+3+2)^3 * p^2 * p^(i+3) * p := by ring
    _ ≤ _ := hl

end Sizes
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset


namespace Sizes
open PaleyDigits

variable {p e q k h n b s N W : ℕ}

variable [Fact p.Prime]

omit [Fact p.Prime] in
lemma block_size {u : ℕ} (hp : 3 ≤ p) (hu : 1 < u) (hb : u ≤ p^e) :
    ∃ i ≤ e, u ≤ p^i ∧ p^i ≤ u*p := by
  let i := Nat.clog p u
  have hp' : 1 < p := by omega
  have hi : 0 < i := Nat.clog_pos hp' hu
  refine ⟨i,(Nat.clog_le_iff_le_pow hp').mpr hb,Nat.le_pow_clog hp' u,?_⟩
  calc
    p^i = p^i.pred * p := by rw [← pow_succ, show i.pred+1 = i from Nat.succ_pred_eq_of_pos hi]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self p hu).le

lemma offset_block (hp : 3 ≤ p) {i : ℕ} (hi : i ≤ e) (hh : 2*h+1 ≤ p^i)
    (hn : n = (p^e-1)/2+h) :
    n = ((p^i-1)/2+h)+p^i*((p^(e-i)-1)/2) ∧ (p^i-1)/2+h < p^i := by
  have ha := twice_half hp i
  have hb := twice_half hp e
  have hc := twice_half hp (e-i)
  have ht : p^i * (2*((p^(e-i)-1)/2)+1) = p^e := by
    rw [hc,← pow_add,Nat.add_sub_of_le hi]
  constructor
  · linarith only [ha,hb,ht,hn]
  omega

lemma shrink (p n i : ℕ) [Fact p.Prime] : (J p (n/p^i)).card ≤ (J p n).card := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    apply (ih (n/p)).trans
    have he : (J p n).card = (n % p+1)*(J p (n/p)).card := by
      simpa only [Nat.mod_add_div] using J_card_block (m := n/p)
        (Nat.mod_lt n (Fact.out : p.Prime).pos)
    rw [he]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

def fee (h : ℕ) := (2*h+1)^2

/-- An offset of fixed size in the half-order binomial row costs a
bounded factor, even when it propagates through several digits. -/
lemma available (hp : 3 ≤ p) (he : 1 ≤ e) (hh : 1 ≤ h) (hbig : 2*h+1 ≤ p^e)
    (hn : n = (p^e-1)/2+h) :
    digit p ^ e ≤ fee h * (J p n).card := by
  by_cases hhigh : 2*h+1 ≤ p
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [hn,add_comm 1,half_step hp]
    rw [show (p-1)/2 + p*((p^i-1)/2)+h = ((p-1)/2+h)+p*((p^i-1)/2) by omega]
    rw [J_card_block (by omega),J_half_card hp,pow_succ']
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < fee h by unfold fee;positivity))
    exact Nat.mul_le_mul_right _ (by unfold digit;omega)
  obtain ⟨i,hi,hb,hb'⟩ := block_size hp (by omega : 1 < 2*h+1) hbig
  obtain ⟨hn',ha⟩ := offset_block hp hi hb hn
  have hs : digit p^(e-i) ≤ (J p n).card := by
    apply le_trans _ (shrink p n i)
    rw [hn', Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _),
      Nat.div_eq_of_lt ha,zero_add,J_half_card hp]
    exact le_rfl
  have ht : digit p ^ i ≤ fee h :=
    (Nat.pow_le_pow_left (show digit p ≤ p by unfold digit;omega) i).trans
      (hb'.trans (by rw [fee,sq]; exact Nat.mul_le_mul_left _ (by omega)))
  exact le_trans (le_of_eq (by rw [← pow_add, Nat.add_sub_of_le hi]))
    (Nat.mul_le_mul ht hs)

def orders (p n : ℕ) := (J p n).erase n

omit [Fact p.Prime] in
lemma orders_lt {i} (hi : i ∈ orders p n) : i < n :=
  lt_of_le_of_ne (J_le (mem_erase.mp hi).2) (mem_erase.mp hi).1

lemma orders_le (p n : ℕ) : (orders p n).card ≤ n := by
  exact le_trans (card_le_card (show orders p n ⊆ range n from
    fun i hi => mem_range.mpr (orders_lt hi))) (card_range _).le

lemma orders_pos (hn : 0 < n) : 0 < (orders p n).card := by
  exact card_pos.mpr ⟨0,mem_erase.mpr ⟨hn.ne,mem_J.mpr
    (by rw [Nat.choose_zero_right]; exact (Fact.out : p.Prime).not_dvd_one)⟩⟩

lemma orders_lb (hn : 0 < n) : (J p n).card ≤ 2*(orders p n).card := by
  have he : (orders p n).card+1 = (J p n).card := card_erase_add_one
    (mem_J.mpr (by rw [Nat.choose_self];exact (Fact.out : p.Prime).not_dvd_one))
  have := orders_pos (p := p) hn
  omega

end Sizes
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset


namespace Sizes
open PaleyDigits

variable {p e q k h n b s N W : ℕ}

def price (h : ℕ) := 2*fee h*(12*h*h+1)

def precision (k h : ℕ) := 500*k*h

def cutoff (k h : ℕ) := growthCut ((precision k h * price h)^2)

/-- Divide the constraint count by the number of supported orders. -/
theorem widths [Fact p.Prime] (hp : 3 ≤ p) (he : 1 ≤ e)
    (hh : 1 ≤ h) (hbig : 2*h+1 ≤ q) (hpq : q = p^e)
    (hn : n = (q-1)/2+h) (hlarge : cutoff k h ≤ q) :
    ∃ s : ℕ, 0 < s ∧ 12*h*h*(e+2)*q < (orders p n).card*s ∧
      precision k h * loss p e * s ≤ q.sqrt := by
  let t := (orders p n).card
  let A := 12*h*h*(e+2)*q
  let s := A/t+1
  have ht : 0 < t := orders_pos (by omega)
  refine ⟨s,Nat.succ_pos _,Nat.lt_mul_div_succ _ ht,?_⟩
  have htl : t ≤ q := (orders_le p n).trans (by omega)
  have hs : s*t ≤ (12*h*h+1)*(e+2)*q := by
    have hsq : t ≤ (e+2)*q := htl.trans (Nat.le_mul_of_pos_left _ (by omega))
    calc
      _ = A/t*t + t := by unfold s;ring
      _ ≤ A+(e+2)*q := Nat.add_le_add (Nat.div_mul_le_self _ t) hsq
      _ = _ := by unfold A;ring
  have hsv : digit p^e ≤ 2*fee h*t := by
    refine (available hp he hh (hbig.trans_eq hpq)
      (show n = (p^e-1)/2+h by rwa [← hpq])).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (orders_lb (by omega))
  have hlim : s*digit p^e ≤ price h*(e+2)*q := calc
    _ ≤ s*(2*fee h*t) := Nat.mul_le_mul_left _ hsv
    _ = (2*fee h)*(s*t) := by ring
    _ ≤ (2*fee h)*((12*h*h+1)*(e+2)*q) := Nat.mul_le_mul_left _ hs
    _ = _ := by unfold price;ring
  have hgr := growth hp ((Fact.out : p.Prime).odd_of_ne_two (by omega)) he
    ((precision k h * price h)^2) (hlarge.trans_eq hpq)
  rw [← hpq] at hgr
  have hθ : 0 < digit p := by unfold digit;omega
  apply Nat.le_sqrt.mpr
  rw [← sq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (digit p^e)^2 by positivity)
  calc
    _ = (precision k h * loss p e)^2 * (s*digit p^e)^2 := by ring
    _ ≤ (precision k h * loss p e)^2 * (price h*(e+2)*q)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlim 2)
    _ = q*((precision k h*price h)^2 * loss p e^2 * (e+2)^2 * q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hgr

lemma loss_pos (hp : 3 ≤ p) (e : ℕ) : 1 ≤ loss p e := by
  unfold loss
  split <;> omega

lemma cost [Fact p.Prime] (hp : 3 ≤ p) (he : 1 ≤ e) (hpq : q = p^e)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hn : n = (q-1)/2+h)
    (hb : precision k h * loss p e * s ≤ q.sqrt) :
    ∃ W, Pole.Access p n (h*s) W ∧ 100*k*W ≤ q.sqrt := by
  have hl := loss_pos hp e
  have h₁ := Nat.le_mul_of_pos_right h hs
  have h₂ := Nat.le_mul_of_pos_left s hh
  have hhs : 4*(h*s) ≤ q.sqrt := calc
    _ ≤ (500*k)*(h*s) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (500*k*loss p e)*(h*s) := Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ hl)
    _ = precision k h * loss p e * s := by unfold precision;ring
    _ ≤ _ := hb
  by_cases ht : e ≤ 2
  · have hroot : q.sqrt ≤ p := by
      have ha := Nat.pow_le_pow_right (show 0 < p by omega) ht
      have hc := Nat.sqrt_le q
      rw [← hpq] at ha
      nlinarith
    have hblock : n % p = (p-1)/2+h := by
      obtain ⟨heq,hs'⟩ := offset_block hp he
        (by rw [pow_one];omega) (show n = (p^e-1)/2+h by rwa [←hpq])
      rw [pow_one] at heq hs'
      rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs']
    refine ⟨2*(h*s),Or.inl ⟨le_rfl,by omega,by omega⟩,?_⟩
    rw [loss,ite_eq_left ht,mul_one] at hb
    unfold precision at hb
    linarith only [hb,Nat.zero_le q.sqrt]
  obtain ⟨i,hi,hlo,hhi⟩ := block_size hp (by omega : 1 < 2*(h*s+h))
    (le_trans (by omega : 2*(h*s+h) ≤ q.sqrt) ((Nat.sqrt_le_self q).trans_eq hpq))
  obtain ⟨hc,hm⟩ := offset_block hp hi (by omega : 2*h+1 ≤ p^i)
    (show n = (p^e-1)/2+h by rwa [← hpq])
  have hmod : n % (p^i) = (p^i-1)/2+h := by
    rw [hc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  refine ⟨p^i+h*s,Or.inr ⟨i,le_rfl,?_⟩,?_⟩
  · have := twice_half hp i
    omega
  have hw : p^i+h*s ≤ 5*p*(h*s) := by
    linarith only [hhi,Nat.mul_le_mul_right p h₁,Nat.le_mul_of_pos_left (h*s)
      (show 0 < p by omega)]
  rw [loss,ite_eq_right ht] at hb
  unfold precision at hb
  linarith only [hb,Nat.mul_le_mul_left (100*k) hw]

lemma expenses (hk : 1 ≤ k) (hW : 100*k*W ≤ q.sqrt) (hs : 100*k*s ≤ q.sqrt) :
    k*(W*W+10*q.sqrt*(s-1)) ≤ q := by
  have hw := (Nat.le_mul_of_pos_left W (show 0 < 100*k by omega)).trans hW
  have h₁ := (Nat.mul_le_mul hW hw).trans (Nat.sqrt_le _)
  have h₂ := (Nat.mul_le_mul_right q.sqrt
    ((Nat.mul_le_mul_left (100*k) (Nat.sub_le s 1)).trans hs)).trans (Nat.sqrt_le _)
  linarith only [h₁,h₂,Nat.zero_le q]

/-- A uniform low-degree equation for all cliques of fixed positive
relative size. The bound holds for every characteristic and extension
degree simultaneously. -/
theorem incidence {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    (hp : 3 ≤ p) (he : 1 ≤ e) (hq : q = p^e)
    (hk : 1 ≤ k) (hbig : 16*k ≤ q) (hlarge : cutoff k (2*k) ≤ q)
    {S : Finset K} (hS : q < k*S.card)
    {d : ℕ} (hd : 2*d = q+1)
    (heq : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^q-z^q)^d) :
    ∃ (b c : ℕ) (F : K[X][X]), c ≤ q.sqrt ∧ b*b+10*q.sqrt*c < S.card ∧
      F ≠ 0 ∧ PaleyCurve.xdeg F ≤ b ∧ F.natDegree ≤ c ∧
      ∀ z ∈ S, F.evalEval z (z^q) = 0 := by
  let h := 2*k
  let n := (q-1)/2+h
  have hh : 1 ≤ h := by unfold h;omega
  have hn : n+1 = d+h := by unfold n; omega
  have hnq : n ≤ q := by unfold h at hn;omega
  obtain ⟨s,hs,hu,hb⟩ := widths hp he hh
    (show 2*h+1 ≤ q by unfold h; omega) hq (rfl : n = _) hlarge
  obtain ⟨W,hA,hw⟩ := cost hp he hq hk hh hs (rfl : n = _) hb
  have hh' : 100*k*(h*s) ≤ q.sqrt := calc
    _ ≤ 500*k*(h*s) := Nat.mul_le_mul_right _ (by omega)
    _ = precision k h*s := by unfold precision;ring
    _ ≤ precision k h*loss p e*s :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (loss_pos hp e))
    _ ≤ _ := hb
  have hs' := (Nat.mul_le_mul_left (100*k) (Nat.le_mul_of_pos_left s hh)).trans hh'
  have hsc : s ≤ q.sqrt :=
    (Nat.le_mul_of_pos_left s (show 0 < 100*k by omega)).trans hs'
  have hsq := Nat.sqrt_le_self q
  have hWn : W ≤ n := by
    have hm := Nat.mul_le_mul_right W (show 2 ≤ 100*k by omega)
    omega
  have hNq : h*s ≤ q :=
    (Nat.le_mul_of_pos_left (h*s) (show 0 < 100*k by omega)).trans (hh'.trans hsq)
  have hpow : 2*d < p^(e+1) := by
    rw [pow_succ,← hq]
    have ht := Nat.mul_le_mul_left q hp
    omega
  have hc : 2*n < S.card*h := by
    dsimp [h,n]
    linarith only [hS,hbig, hk, Nat.div_mul_le_self (q-1) 2,Nat.sub_le q 1]
  have hl : q*s ≤ S.card*(h*s) := by
    have hv : q ≤ S.card*h := by unfold h;linarith only [hS,Nat.zero_le q]
    exact (Nat.mul_le_mul_right s hv).trans_eq (mul_assoc _ _ _)
  obtain ⟨F,hF,hx,hy,hm⟩ := Pole.curve hq hd hpow hn hnq hc hs (hsc.trans hsq)
    (U := orders p n) (fun _ ht => orders_lt ht) (erase_subset ..) hu heq
    (Nat.mul_pos hh hs) hNq hWn hA hl
  have hv := (expenses hk hw hs').trans_lt hS
  exact ⟨W,s-1,F,(Nat.sub_le ..).trans hsc,lt_of_mul_lt_mul_left' hv,hF,hx,hy,hm⟩

end Sizes
end PaleyLimit

end

/-!
# Descent at a separable fiber

The private descent and specialization arguments of our verified
PaleyCliqueGap.Norm are adapted here with two changes. A power of
arbitrary order at least two can be used in the descent, and a
nonzero derivative replaces the characteristic bound. We use the public
resultant, specialization and transcendence lemmas directly.
-/

noncomputable section

namespace PaleyLimit.Fiber
open Polynomial Polynomial.Bivariate PaleyClass

section Descent

variable {S Q R : Type*} [CommRing S] [CommRing Q] [IsDomain Q] [CommRing R]
  [DecompositionMonoid R]
  (π : S →+* Q) (ρ : S →+* R) (D T W J : S)
  (hπ : ∀ Z, π Z = 0 ↔ D ∣ Z) (hρ : ∀ Z, ρ Z = 0 ↔ T ∣ Z)

omit [IsDomain Q] [DecompositionMonoid R] in
include hπ hρ in
private theorem transferFactor (hs : Function.Surjective ρ) {A : S}
    (ha : ρ D ∣ ρ A) : ∃ A₁, π A = π T * π A₁ := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨C, rfl⟩ := hs c
  have h : T ∣ A - D * C := (hρ _).mp (by rw [map_sub, map_mul, hc, sub_self])
  obtain ⟨A₁, hA₁⟩ := h
  have hD : π D = 0 := (hπ _).mpr dvd_rfl
  refine ⟨A₁, ?_⟩
  have hh := congrArg π hA₁
  simpa only [map_sub, map_mul, hD, zero_mul, sub_zero] using hh

include hπ hρ in
private theorem forcePowers {n : ℕ} (hn : 2 ≤ n) (hs : Function.Surjective ρ)
    (ht : π T ≠ 0) (hd : Squarefree (ρ D)) (hj : IsCoprime (ρ D) (ρ J))
    (A B : S) (h : π T * π W * π B ^ n = π J * π A ^ n) (k : ℕ) :
    π T ^ k ∣ π W ^ k * π A := by
  induction k generalizing A B with
  | zero => simp
  | succ k ih =>
    have hreduce (Z : S) (hz : π Z = 0) : ρ D ∣ ρ Z :=
      map_dvd ρ ((hπ _).mp hz)
    have hT : ρ T = 0 := (hρ _).mpr dvd_rfl
    have ha : ρ D ∣ ρ A := by
      have hv := hreduce (T * W * B ^ n - J * A ^ n) (by
        rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, h, sub_self])
      simp only [map_sub, map_mul, map_pow, hT, zero_mul, zero_sub, dvd_neg] at hv
      exact (hd.dvd_pow_iff_dvd (show n ≠ 0 by omega)).mp (hj.dvd_of_dvd_mul_left hv)
    obtain ⟨A₁, hA⟩ := transferFactor π ρ D T hπ hρ hs ha
    have hb : π W * π B ^ n = π T ^ (n-1) * π J * π A₁ ^ n := by
      apply mul_left_cancel₀ ht
      calc
        _ = π T * π W * π B ^ n := by ring
        _ = π J * (π T * π A₁) ^ n := by rw [h, hA]
        _ = _ := by
          rw [mul_pow,show π T^n = π T * π T^(n-1) by
            rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
          ring
    have hw : ρ D ∣ ρ (W * B) := by
      have hv := hreduce (W * B ^ n - T ^ (n-1) * J * A₁ ^ n) (by
        simp only [map_sub, map_mul, map_pow, hb, sub_self])
      simp only [map_sub, map_mul, map_pow, hT, zero_pow (show n-1 ≠ 0 by omega),
        zero_mul, sub_zero] at hv
      apply (hd.dvd_pow_iff_dvd (show n ≠ 0 by omega)).mp
      rw [map_mul, mul_pow]
      exact hv.trans (mul_dvd_mul_right (dvd_pow_self _ (by omega)) _)
    obtain ⟨B₁, hB⟩ := transferFactor π ρ D T hπ hρ hs hw
    rw [map_mul] at hB
    have hnext : π T * π W * π B₁ ^ n = π J * π (W * A₁) ^ n := by
      apply mul_left_cancel₀ (pow_ne_zero n ht)
      calc
        _ = π T * π W * (π T * π B₁) ^ n := by rw [mul_pow];ring
        _ = π W ^ n * (π T * π W * π B ^ n) := by rw [← hB, mul_pow]; ring
        _ = _ := by rw [h,hA,map_mul,mul_pow,mul_pow]; ring
    obtain ⟨z, hz⟩ := ih (W * A₁) B₁ hnext
    refine ⟨z, ?_⟩
    calc
      _ = π T * (π W ^ k * π (W * A₁)) := by rw [hA, map_mul, pow_succ]; ring
      _ = _ := by rw [hz, pow_succ]; ring

include hπ hρ in
theorem descend {n : ℕ} (hn : 2 ≤ n) (hsurj : Function.Surjective π) (hs : Function.Surjective ρ)
    (ht : π T ≠ 0) (hd : Squarefree (ρ D)) (hj : IsCoprime (ρ D) (ρ J))
    (A B : S) (h : π T * π W * π B ^ n = π J * π A ^ n)
    (V : S) (hv : IsUnit (ρ V)) (m : ℕ) (hm : π A ∣ π T ^ m * π V) :
    ρ D ∣ ρ W := by
  obtain ⟨c, hc⟩ := forcePowers π ρ D T W J hπ hρ hn hs ht hd hj A B h (m+1)
  obtain ⟨b, hb⟩ := hm
  have hmul : π W ^ (m+1) * π V = π T * (c * b) := by
    apply mul_left_cancel₀ (pow_ne_zero m ht)
    calc
      _ = π W ^ (m+1) * (π T ^ m * π V) := by ring
      _ = π W ^ (m+1) * π A * b := by rw [hb, mul_assoc]
      _ = _ := by rw [hc, pow_succ]; ring
  obtain ⟨z, hz⟩ := hsurj (c * b)
  have hdiv : D ∣ W ^ (m+1) * V - T * z := (hπ _).mp (by
    rw [map_sub, map_mul, map_pow, map_mul, hz, hmul, sub_self])
  have hv' := map_dvd ρ hdiv
  rw [map_sub, map_mul, map_pow, map_mul, (hρ T).mpr dvd_rfl, zero_mul, sub_zero] at hv'
  apply (hd.dvd_pow_iff_dvd (Nat.succ_ne_zero m)).mp
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp hv
  have hh := dvd_mul_of_dvd_left hv' u
  rwa [mul_assoc, ← hu, mul_one] at hh

end Descent

section Fibers
variable {k : Type*} [Field k]

def cut (r : k) : k[X][Y] →+* k[X] := mapRingHom (evalRingHom r)

private lemma cut_C (r : k) (A : k[X]) : cut r (C A) = C (A.eval r) :=
  map_C (evalRingHom r)

private lemma cut_Y (r : k) : cut r Y = X := map_X (evalRingHom r)

private lemma cut_surjective (r : k) : Function.Surjective (cut r) := by
  intro P
  refine ⟨P.map C, ?_⟩
  change (P.map C).map (evalRingHom r) = P
  have he : (evalRingHom r).comp C = RingHom.id k := by ext x; simp
  rw [map_map, he, Polynomial.map_id]

private lemma cut_kernel (r : k) (A : k[X][Y]) :
    cut r A = 0 ↔ C (X - C r) ∣ A := by
  rw [C_dvd_iff_dvd_coeff]
  change A.map (evalRingHom r) = 0 ↔ _
  simp only [dvd_iff_isRoot, IsRoot.def]
  constructor
  · intro h i
    simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (·.coeff i) h
  · intro h
    ext i
    rw [coeff_map, coeff_zero, coe_evalRingHom, h]

theorem pureCut {n : ℕ} (hn : 2 ≤ n) {D A B J : k[X][Y]} (r s : k)
    (hD : Irreducible D) (hd : D.natDegree ≠ 0)
    (hf : Squarefree (cut r D)) (hj : IsCoprime (cut r D) (cut r J))
    (hA : ¬ D ∣ A)
    (h : D ∣ C (X - C r) * (Y - CC s) * B ^ n - J * A ^ n) :
    cut r D ∣ X - C s := by
  let I := Ideal.span ({D} : Set k[X][Y])
  let _ : I.IsPrime := (Ideal.span_singleton_prime hD.ne_zero).mpr hD.prime
  suffices hq : ∀ (Q : Type _) [CommRing Q] [IsDomain Q] (π : k[X][Y] →+* Q),
      Function.Surjective π → (∀ Z, π Z = 0 ↔ D ∣ Z) → cut r D ∣ X - C s by
    apply hq (k[X][Y] ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    intro Z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  intro Q _ _ π hs hπ
  have ht : π (C (X - C r)) ≠ 0 := by
    intro hz
    have ht' := (hπ _).mp hz
    have hn : (C (X - C r) : k[X][Y]) ≠ 0 :=
      (map_ne_zero_iff _ C_injective).mpr (X_sub_C_ne_zero r)
    have hh := natDegree_le_of_dvd ht' hn
    rw [natDegree_C] at hh
    exact hd (Nat.eq_zero_of_le_zero hh)
  have he := (hπ _).mpr h
  rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, sub_eq_zero] at he
  obtain ⟨U, V, _, _, hres⟩ :=
    exists_mul_add_mul_eq_C_resultant D A le_rfl le_rfl (Or.inl hd)
  obtain ⟨G, hg, hg'⟩ :=
    (resultant D A).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (res_ne hD hd hA) r
  have hnG : IsUnit (cut r (C G)) := by
    rw [cut_C, isUnit_C, isUnit_iff_ne_zero]
    exact mt dvd_iff_isRoot.mpr hg'
  have hm : π A ∣ π (C (X - C r)) ^ (resultant D A).rootMultiplicity r * π (C G) := by
    refine ⟨π V, ?_⟩
    have hh := congrArg π hres
    rw [hg, map_mul, map_pow, map_add, map_mul, (hπ D).mpr dvd_rfl, zero_mul, zero_add,
      map_mul, map_mul, map_pow] at hh
    exact hh.symm
  have hc := descend π (cut r) D (C (X - C r)) (Y - CC s) J hπ (cut_kernel r)
    hn hs (cut_surjective r) ht hf hj A B he (C G) hnG _ hm
  rw [map_sub, cut_Y, show CC s = (C (C s) : k[X][Y]) from rfl, cut_C, eval_C] at hc
  exact hc

end Fibers

section Classification

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {p f e : ℕ} {F D : K[X][Y]}

omit [Algebra K L] in
theorem genericSquarefree (hD : Irreducible D)
    (he : 0 < D.natDegree) (hderiv : derivative D ≠ 0)
    {φ : K[X] →+* L} (hi : Function.Injective φ) : Squarefree (D.map φ) := by
  let Fr := FractionRing K[X]
  let ι := algebraMap K[X] Fr
  have hι := IsFractionRing.injective K[X] Fr
  have hp := hD.isPrimitive he.ne'
  have hirr : Irreducible (D.map ι) := hp.irreducible_iff_irreducible_map_fraction_map.mp hD
  have hsep : (D.map ι).Separable := by
    rw [separable_iff_derivative_ne_zero hirr, derivative_map]
    exact (map_ne_zero_iff _ (mapPoly_injective hι)).mpr hderiv
  let ψ : Fr →+* L := IsFractionRing.lift hi
  have heq : ψ.comp ι = φ := RingHom.ext fun t => IsFractionRing.lift_algebraMap hi t
  have hh := (hsep.map (f := ψ)).squarefree
  rw [map_map, heq] at hh
  exact hh

private lemma avoidGraph (hD : D ≠ 0) (hep : (swap D).natDegree < p) :
    D.eval (X ^ p) ≠ 0 := by
  intro hz
  have hv : Y - C (X ^ p) ∣ D := dvd_iff_isRoot.mpr hz
  have hh := natDegree_le_of_dvd (map_dvd swap hv) (by simpa using hD)
  rw [map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hep.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hep

private lemma avoidInverseGraph (hF : Irreducible F) (hfp : F.natDegree < p)
    (r s : L) (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P) :
    s ^ p ≠ r := by
  intro hz
  have hv : F ∣ C X - Y ^ p := (hker _).mp (by
    rw [Polynomial.map_sub, map_C, Polynomial.map_pow, Polynomial.map_X, evalEval_sub,
      evalEval_C, evalEval_pow, evalEval_X]
    change (X.map (algebraMap K L)).eval r - s ^ p = 0
    rw [map_X, eval_X, hz, sub_self])
  have hs := map_dvd swap hv
  rw [map_sub, map_pow, swap_X, swap_Y, ← map_pow] at hs
  have hu := (Irreducible.map swap hF).dvd_symm (irreducible_X_sub_C (X ^ p)) hs
  have hh := natDegree_le_of_dvd (map_dvd swap hu) (by simpa using hF.ne_zero)
  rw [swap_swap_apply, map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hfp.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hfp

private lemma avoidNumerator (hD : D ≠ 0) (hep : (swap D).natDegree < p)
    (r s : L) (hs : s ^ p ≠ r)
    (hi : Function.Injective ((evalRingHom r).comp (mapRingHom (algebraMap K L)))) :
    IsCoprime (cut r (D.map (mapRingHom (algebraMap K L))))
      (cut r ((CC (r ^ p) - Y) * (CC (s ^ p) - C X))) := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  have hr : φ X = r := by
    change (X.map (algebraMap K L)).eval r = r
    rw [map_X, eval_X]
  have hv : cut r (D.map (mapRingHom (algebraMap K L))) = D.map φ := map_map _ _ _
  rw [hv, map_mul, map_sub, map_sub, cut_Y,
    show CC (r ^ p) = (C (C (r ^ p)) : L[X][Y]) from rfl,
    show CC (s ^ p) = (C (C (s ^ p)) : L[X][Y]) from rfl,
    cut_C, cut_C, cut_C, eval_C, eval_C, eval_X]
  apply IsCoprime.mul_right
  · rw [← neg_sub]
    apply IsCoprime.neg_right
    apply IsCoprime.symm
    apply (irreducible_X_sub_C (r ^ p)).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def, ← hr, ← map_pow, eval_map_apply]
    exact (map_ne_zero_iff _ hi).mpr (avoidGraph hD hep)
  · have hu : IsUnit (C (s ^ p) - C r : L[X]) := by
      rw [← map_sub, isUnit_C, isUnit_iff_ne_zero]
      exact sub_ne_zero.mpr hs
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
    exact ⟨0, u, by rw [zero_mul, zero_add, mul_comm]; exact hu.symm⟩

private lemma cut_eval (r s : L) (P : L[X][Y]) :
    (cut r P).eval s = P.evalEval r s := by
  change (P.map (evalRingHom r)).eval s = eval r (P.eval (C s))
  rw [eval_map]
  simpa only [coe_evalRingHom, eval_C] using eval₂_at_apply (p := P) (evalRingHom r) (C s)

theorem classify {q n : ℕ} (hn : 2 ≤ n)
    (hF : Irreducible F) (hD : Irreducible D)
    (hDL : Irreducible (D.map (mapRingHom (algebraMap K L))))
    (_hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfq : f < q) (heq : e < q) (hsep : derivative D ≠ 0)
    (r s : L)
    (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P)
    {A B : L[X][Y]}
    (hA : ¬ D.map (mapRingHom (algebraMap K L)) ∣ A)
    (hcongr : D.map (mapRingHom (algebraMap K L)) ∣
       (CC r - C X) * (CC s - Y) * B ^ n -
       (CC (r ^ q) - Y) * (CC (s ^ q) - C X) * A ^ n) :
    Associated F D ∧ f = 1 ∧ e = 1 := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  let E := D.map (mapRingHom (algebraMap K L))
  have hi : Function.Injective φ := transcendence (hFy.symm ▸ hf) r s hker
  have hcut : cut r E = D.map φ := map_map _ _ _
  have hd : E.natDegree = e :=
    (natDegree_map_eq_of_injective (mapPoly_injective (algebraMap K L).injective) D).trans hDy
  have hcd : (cut r E).natDegree = e := by
    rw [hcut, natDegree_map_eq_of_injective hi, hDy]
  have hsq : Squarefree (cut r E) := by
    rw [hcut]
    exact genericSquarefree hD (hDy.symm ▸ he) hsep hi
  have hs := avoidInverseGraph hF (hFy.symm ▸ hfq) r s hker
  have hj := avoidNumerator hD.ne_zero (hDx.symm ▸ heq) r s hs hi
  have hab : (CC r - C X) * (CC s - Y) = C (X - C r) * (Y - CC s) := by
    rw [map_sub, show CC r = (C (C r) : L[X][Y]) from rfl]
    ring
  rw [hab] at hcongr
  have hv : cut r E ∣ X - C s :=
    pureCut hn r s hDL (hd.symm ▸ he.ne') hsq hj hA hcongr
  have he1 : e = 1 := by
    have hh := natDegree_le_of_dvd hv (X_sub_C_ne_zero _)
    rw [hcd, natDegree_X_sub_C] at hh
    exact Nat.le_antisymm hh he
  have hnu : ¬ IsUnit (cut r E) := fun hu =>
    he.ne' (hcd.symm.trans (natDegree_eq_zero_of_isUnit hu))
  have hv' := ((irreducible_X_sub_C _).dvd_iff.mp hv).resolve_left hnu
  have hc : F ∣ D := (hker _).mp (by
    change E.evalEval r s = 0
    rw [← cut_eval]
    exact (dvd_iff_isRoot.mp hv'.dvd))
  have hf1 : f = 1 := by
    have hh := natDegree_le_of_dvd hc hD.ne_zero
    rw [hFy, hDy, he1] at hh
    exact Nat.le_antisymm hh hf
  exact ⟨hF.associated_of_dvd hD hc, hf1, he1⟩

end Classification
end PaleyLimit.Fiber

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

open Polynomial.Bivariate PaleyCurve PaleyCurve.Signed PaleyClass
variable {p q w e f : ℕ}

/-- A monomial-by-monomial p-th root, allowing a nonperfect coefficient
ring when the relevant coefficients have roots. -/
theorem pth_root {R : Type*} [CommRing R] [IsDomain R]
    [Fact p.Prime] [CharP R p] {D : R[X]} (h : derivative D = 0)
    (hcoeff : ∀ i, ∃ r, r^p = D.coeff i) : ∃ E : R[X], E^p = D := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let G := contract p D
  choose c hc using hcoeff
  refine ⟨∑ j ∈ range (G.natDegree+1), C (c (j*p))*X^j, ?_⟩
  calc
    _ = expand R p G := by
      rw [← frobenius_def, map_sum]
      conv_rhs => rw [G.as_sum_range_C_mul_X_pow, map_sum]
      apply sum_congr rfl
      intro j _
      rw [frobenius_def,mul_pow,← map_pow,hc,map_mul (expand R p),expand_C,map_pow (expand R p),expand_X,
        show G.coeff j = _ from coeff_contract hp D j, ← pow_mul, ← pow_mul, mul_comm j]
    _ = _ := expand_contract _ h hp

/-- At least one coordinate projection has a separable generic fiber.
In particular the bound on the degree need not be below p. -/
theorem one_projection [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {D : K[X][Y]} (hD : Irreducible D) :
    derivative D ≠ 0 ∨ derivative (swap D) ≠ 0 := by
  by_contra! hd
  have hf (j) : derivative (D.coeff j) = 0 := by
    ext i
    have hh : ((derivative (swap D)).coeff i).coeff j = 0 := by
      rw [hd.2,coeff_zero,coeff_zero]
    rw [coeff_derivative,← Nat.cast_succ,coeff_mul_natCast,coeff_swap] at hh
    rw [coeff_derivative,← Nat.cast_succ,coeff_zero]
    exact hh
  have hp := (Fact.out : p.Prime)
  obtain ⟨G,hG⟩ := pth_root (p := p) hd.1 (fun j => pth_root (p := p) (hf j)
    (fun _ => IsAlgClosed.exists_pow_nat_eq _ hp.pos))
  have hs := hD.isUnit_or_isUnit (show D = G^(p-1)*G by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos,hG])
  rw [isUnit_pow_iff (show p-1 ≠ 0 by have := hp.two_le;omega),or_self] at hs
  exact hD.not_isUnit (hG ▸ hs.pow p)

/-- Rigidity on one component with a separable projection, using the
signed determinant theorem with constant signs. -/
theorem component [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = f) (hDy : D.natDegree = f) (hf : 0 < f)
    (hfq : f < q) (hsep : derivative D ≠ 0)
    {x y : ι → K} (hx : Function.Injective x)
    (hm : ∀ i, D.evalEval (x i) (y i) = 0)
    (hq : q = p^e) (hp : 2*w+1 = q) (hxy : ∀ i, x i ^ q = y i)
    (hyx : ∀ i, y i ^ q = x i)
    (hsq : ∀ i j, (x i - x j) * (y i - y j) = 0 ∨
      ((x i - x j) * (y i - y j))^w = 1)
    (hwidth : Width f (Fintype.card ι) w) : f = 1 := by
  obtain ⟨k,d,hcount,hdense⟩ := hwidth
  apply atGeneric hD
  intro L _ _ r s hker
  let φ := algebraMap K L
  have hi : Function.Injective φ := φ.injective
  let _ : CharP L p := (φ.charP_iff hi p).mp inferInstance
  let _ : Infinite L :=
    Infinite.of_injective _ (transcendence (hDy.symm ▸ hf) r s hker)
  have hDL := liftIrreducible (L := L) hD
  have hdeg (P : K[X][Y]) : (P.map (mapRingHom φ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (mapPoly_injective hi) P
  have hs : (swap (D.map (mapRingHom φ))).natDegree = f := by
    rw [swap_mapHom,hdeg];exact hDx
  have hsqL (i j : ι) : (φ (x i) - φ (x j)) * (φ (y i) - φ (y j)) = 0 ∨
      1 * ((φ (x i) - φ (x j)) * (φ (y i) - φ (y j))) ^ w = 1 := by
    rcases hsq i j with hz|hz
    · left; simpa only [map_mul,map_sub,map_zero] using congrArg φ hz
    right
    simpa only [one_mul,map_pow,map_mul,map_sub,map_one] using congrArg φ hz
  have hv (i : ι) := (liftEval φ D (x i) (y i)).trans (by rw [hm i,map_zero])
  have huv (i : ι) := (map_pow φ (x i) q).symm.trans (congrArg φ (hxy i))
  obtain ⟨A,B,hA,hh⟩ := PaleyCurve.Signed.moving (x := φ ∘ x) (y := φ ∘ y)
    (u := φ ∘ x) (v := φ ∘ y) (δ := fun _ => 1) (ε := fun _ => 1)
    hDL hDL hs ((hdeg D).trans hDy) hs ((hdeg D).trans hDy) hf hf
    (hi.comp hx) (hi.comp hx) hv hv hq hp huv huv
    (fun i => (map_pow φ (y i) q).symm.trans (congrArg φ (hyx i)))
    (fun _ => one_pow _) hsqL hcount hdense r s ((hker D).mpr dvd_rfl)
  exact (Fiber.classify (n := 2) (by decide) hD hD hDL hDx hDy hDx hDy hf hf hfq hfq
    hsep r s hker hA hh).2.2

theorem balanced_component [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = f) (hDy : D.natDegree = f) (hf : 0 < f)
    (hfq : f < q) {x y : ι → K} (hx : Function.Injective x)
    (hm : ∀ i, D.evalEval (x i) (y i) = 0)
    (hq : q = p^e) (hp : 2*w+1 = q) (hxy : ∀ i, x i ^ q = y i)
    (hyx : ∀ i, y i ^ q = x i)
    (hsq : ∀ i j, (x i - x j) * (y i - y j) = 0 ∨
      ((x i - x j) * (y i - y j))^w = 1)
    (hwidth : Width f (Fintype.card ι) w) : f = 1 := by
  rcases one_projection (p := p) hD with hs|hs
  · exact component hD hDx hDy hf hfq hs hx hm hq hp hxy hyx hsq hwidth
  have hy : Function.Injective y :=
    fun i j he => hx (by rw [← hyx i,← hyx j,he])
  have hms (i) : (swap D).evalEval (y i) (x i) = 0 := by
    simpa using (PaleyDense.transpose_eval (RingHom.id K) (x i) (y i) D).trans
      (by rw [hm i,map_zero])
  refine component (Irreducible.map swap hD) (by rw [xdeg,swap_swap_apply,hDy])
    hDx hf hfq hs hy hms hq hp hyx hxy ?_ hwidth
  intro i j
  rw [mul_comm]
  exact hsq i j

/-- Concentration from a polynomial of small bidegree. No characteristic
restriction other than the oddness of q is needed. -/
theorem concentration [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hq : q = p^e) (hp : 2*w+1 = q) (hbig : 25 ≤ q)
    {S : Finset K} (hi : ∀ z ∈ S, (z^q)^q = z)
    (hsq : ∀ z ∈ S, ∀ u ∈ S, (z-u) * (z^q-u^q) = 0 ∨
      ((z-u)*(z^q-u^q))^w = 1)
    {b c : ℕ} (hc : c ≤ q.sqrt)
    (hb : b*b+10*q.sqrt*c < S.card)
    (F : K[X][Y]) (hF : F ≠ 0)
    (hX : xdeg F ≤ b) (hY : F.natDegree ≤ c)
    (hm : ∀ z ∈ S, F.evalEval z (z^q) = 0) :
    ∃ U ⊆ S, 4*q.sqrt+3 ≤ U.card ∧ PaleyMixed.HasMobius (fun i : U => i.val) q := by
  have hq' : 5 ≤ q.sqrt := Nat.le_sqrt.mpr hbig
  have hx := calc
    b*xdeg F + 10*q.sqrt*F.natDegree ≤ b*b+10*q.sqrt*c :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _ hY)
    _ < S.card := hb
  let σ := iterateFrobenius K p e
  have he (x : K) : σ x = x^q := by rw [hq]; exact iterateFrobenius_def _ _ x
  obtain ⟨D,U,hU,hd,hxy,hpos,hc',hsize,hvan⟩ :=
    PaleyDense.rich (s := S) (x := id) (y := (·^q)) (Set.injOn_id _)
      σ (fun i _ => he i) (fun i h => (he _).trans (hi _ h))
      (show c ≤ 10*q.sqrt by omega) F hF hX hY hm hx
  have hu : 4*q.sqrt+3 ≤ U.card := by
    have := Nat.le_mul_of_pos_right (10*q.sqrt) hpos
    omega
  have hwidth : Width D.natDegree (Fintype.card U) w := by
    rw [Fintype.card_coe]
    apply width_of_large hpos hp (C := 10*q.sqrt) _ (by omega) (by omega)
    rwa [mul_comm]
  have hlt : D.natDegree < q := by
    have := Nat.sqrt_le q
    nlinarith
  have hone := balanced_component hd hxy rfl hpos hlt (x := fun i : U => i.val)
    (y := fun i => i.val^q) Subtype.val_injective (fun i => hvan _ i.property)
    hq hp (fun _ => rfl) (fun i => hi _ (hU i.property))
    (fun i j => hsq _ (hU i.property) _ (hU j.property)) hwidth
  refine ⟨U,hU,hu,PaleyMixed.line_mobius (x := id) hd (hxy.trans hone) hone
    ?_ (by omega) hvan⟩
  intro i j heq
  exact σ.injective ((he i).trans (heq.trans (he j).symm))

end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]

/-! A polynomial auxiliary-function estimate for a prescribed quadratic character.
Only one simple root over the ambient field is needed. No restriction is imposed
on the characteristic relative to the number of conditions. -/

namespace Character

private theorem conditions {I : Type*} [Fintype I] {t l : ℕ}
    (A : I → Fin t → K[X]) (hd : ∀ i r, (A i r).natDegree < l)
    (hs : t * l < Fintype.card I) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ r, ∑ i, C (c i) * A i r = 0 := by
  classical
  let L : (I → K) →ₗ[K] (Fin t → Fin l → K) :=
    { toFun := fun c r j => ∑ i, c i * (A i r).coeff j
      map_add' := by
        intro c d
        funext r j
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro a c
        funext r j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc] }
  have hl : Module.finrank K (Fin t → Fin l → K) < Module.finrank K (I → K) := by
    simpa [Module.finrank_pi, Module.finrank_pi_fintype] using hs
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hl)
  refine ⟨c,hn,fun r => ?_⟩
  ext j
  rw [finsetSum_coeff, coeff_zero]
  simp only [coeff_C_mul]
  by_cases hj : j < l
  · exact congrFun (congrFun (LinearMap.mem_ker.mp hc) r) ⟨j,hj⟩
  exact sum_eq_zero fun i _ => by rw [coeff_eq_zero_of_natDegree_lt
    ((hd i r).trans_le (le_of_not_gt hj)), mul_zero]

private theorem clear_power (f g : K[X]) (n r : ℕ) :
    f^n ∣ f^r * hasseDeriv r (g*f^n) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, hasseDeriv_mul, mul_sum]
    apply dvd_sum
    rintro ⟨i,j⟩ hij
    have h : i+j = r := by simpa using hij
    subst r
    change f^n * f ∣ f^(i+j) * (hasseDeriv i (g*f^n) * hasseDeriv j f)
    rw [pow_add, mul_mul_mul_comm]
    apply mul_dvd_mul (ih i)
    cases j with
    | zero => simp [hasseDeriv_zero]
    | succ j => exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _

private theorem jet (f : K[X]) (hf : f ≠ 0) (a : K) (n i r : ℕ) :
    ∃ G : K[X], f^r * hasseDeriv r ((X-C a)^i*f^n) = f^n * G ∧
      G.natDegree ≤ i+r*f.natDegree := by
  obtain ⟨G,hG⟩ := clear_power f ((X-C a)^i) n r
  refine ⟨G,hG,?_⟩
  by_cases h : G = 0
  · simp [h]
  have hdeg := calc
    (f^n * G).natDegree = (f^r * hasseDeriv r ((X-C a)^i*f^n)).natDegree := by rw [hG]
    _ ≤ (f^r).natDegree + (((X-C a)^i).natDegree + (f^n).natDegree) :=
        natDegree_mul_le.trans (Nat.add_le_add_left
          ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le ..).trans natDegree_mul_le)) _)
  rw [natDegree_mul (pow_ne_zero _ hf) h] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  omega

theorem vanishing_criterion (a : K) (g : K[X]) (n : ℕ) :
    (X-C a)^n ∣ g ↔ ∀ j < n, eval a (hasseDeriv j g) = 0 := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  simp only [taylor_coeff]

theorem same_jet {a : K} {f g : K[X]} {q r : ℕ} (hr : r < q)
    (h : (X-C a)^q ∣ f-g) :
    eval a (hasseDeriv r f) = eval a (hasseDeriv r g) := by
  simpa only [map_sub, eval_sub, sub_eq_zero] using
    (vanishing_criterion _ _ _).mp h r hr

/-- A family with different initial orders stays independent, even when the
degree of the common polynomial factor varies with the column. -/
theorem distinct_orders {I : Type*} [Fintype I] (a : K) (h : I → K[X])
    (n : I → ℕ) (inj : Function.Injective n) (ha : ∀ i, eval a (h i) ≠ 0)
    (c : I → K) (hc : c ≠ 0) :
    (∑ i, C (c i) * ((X-C a)^(n i) * h i)) ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  have hn : (univ.filter (fun z => c z ≠ 0)).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨z,hz,hm⟩ := exists_min_image _ n hn
  have hc' : c z ≠ 0 := (mem_filter.mp hz).2
  intro he
  apply_fun fun P : K[X] => (taylor a P).coeff (n z) at he
  simp only [map_sum, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_C,
    finsetSum_coeff, coeff_C_mul, coeff_X_pow_mul', map_zero, coeff_zero] at he
  rw [sum_eq_single_of_mem z (mem_univ z)] at he
  · simp only [le_refl, ite_true, Nat.sub_self, coeff_zero_eq_eval_zero, taylor_eval,
      zero_add] at he
    exact mul_ne_zero hc' (ha z) he
  · intro j hj hne
    by_cases hj' : c j = 0
    · rw [hj', zero_mul]
    have hlt := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨hj,hj'⟩)) (inj.ne (Ne.symm hne))
    rw [ite_eq_right (not_le_of_gt hlt), mul_zero]

private abbrev Slots (u v : ℕ) := Fin 2 × Fin u × Fin v

private def orderAt (q w : ℕ) {u v : ℕ} (i : Slots u v) :=
  i.2.1.val + w*i.1.val + q*i.2.2.val

private theorem order_inj {q w u v : ℕ} (hq : q = 2*w+1) (hu : u ≤ w) :
    Function.Injective (orderAt q w (u := u) (v := v)) := by
  rintro ⟨b,i,j⟩ ⟨b',i',j'⟩ h
  have small (e : Fin 2) (a : Fin u) : a.val+w*e.val < q := by
    fin_cases e <;> simp <;> omega
  simp only [orderAt] at h
  have hr := congrArg (· % q) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small _ _)] at hr
  have hj : j.val = j'.val := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    omega
  obtain rfl := Fin.ext hj
  have hb : b.val = b'.val := by
    fin_cases b <;> fin_cases b' <;> simp at * <;> omega
  obtain rfl := Fin.ext hb
  obtain rfl := Fin.ext (show i.val = i'.val by omega)
  rfl

theorem hasse_scalar (r : ℕ) (c : K) (g : K[X]) :
    hasseDeriv r (C c * g) = C c * hasseDeriv r g := by
  rw [C_mul', C_mul', map_smul]

private theorem freeze {p e r q : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q = p^e) (a x : K) (hx : x^q = x) (j : ℕ) (hr : r < q) (g : K[X]) :
    eval x (hasseDeriv r ((X-C a)^(q*j) * g)) =
      (x-a^q)^j * eval x (hasseDeriv r g) := by
  have hz : (X-C x)^q ∣ (X-C a)^q - C (x-a^q) := by
    rw [show (X-C a)^q = X^q-C (a^q) by rw [hq, sub_pow_char_pow, map_pow],
      show (X-C x)^q = X^q-C x by
        rw [show (X-C x)^q = X^q-C (x^q) by rw [hq, sub_pow_char_pow, map_pow],hx],
      map_sub, sub_sub_sub_cancel_right]
  have hz' : (X-C x)^q ∣ (X-C a)^(q*j) * g - C ((x-a^q)^j) * g := by
    rw [← sub_mul, pow_mul, map_pow]
    exact dvd_mul_of_dvd_left (hz.trans (sub_dvd_pow_sub_pow _ _ _)) _
  rw [same_jet hr hz', hasse_scalar, eval_mul, eval_C]

private def basisColumn (f : K[X]) (a : K) (q w : ℕ) {u v : ℕ} (i : Slots u v) :=
  (X-C a)^(q*i.2.2.val) * ((X-C a)^i.2.1.val * f^(w*i.1.val))

private theorem independent {q w u v : ℕ} (hq : q = 2*w+1) (hu : u ≤ w)
    {a : K} {f g : K[X]} (hg : f = (X-C a)*g) (ha : eval a g ≠ 0)
    (c : Slots u v → K) (hc : c ≠ 0) :
    (∑ i, C (c i) * basisColumn f a q w i) ≠ 0 := by
  have he (i : Slots u v) :
      basisColumn f a q w i = (X-C a)^orderAt q w i * g^(w*i.1.val) := by
    rw [basisColumn, hg, mul_pow, orderAt, pow_add, pow_add]
    ring
  simp_rw [he]
  exact distinct_orders a _ _ (order_inj hq hu) (fun i => by
    rw [eval_pow]
    exact pow_ne_zero _ ha) c hc

private theorem degree_bound {q w u v : ℕ} {a : K} {f : K[X]} (c : Slots u v → K) :
    (∑ i, C (c i) * basisColumn f a q w i).natDegree ≤ u+q*(v-1)+w*f.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  unfold basisColumn
  apply (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)).trans
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hv := Nat.mul_le_mul_left q (show i.2.2.val ≤ v-1 by omega)
  have hw := Nat.mul_le_mul_right f.natDegree
    (show w * i.1.val ≤ w from (Nat.mul_le_mul_left w (show i.1.val ≤ 1 by omega)).trans_eq
      (Nat.mul_one w))
  omega

/-- An order-free Stepanov estimate. The two variable ranges have widths
u and v, and t is the multiplicity imposed at each counted point. -/
theorem auxiliary {p e q w u v t : ℕ} [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (hq : q = 2*w+1) (hu : u ≤ w) (ht : t ≤ q)
    {a σ : K} {f g : K[X]} (hg : f = (X-C a)*g) (ha : eval a g ≠ 0)
    (hs : t * (u+v+t*f.natDegree) < 2*(u*v))
    (hn : σ ≠ 0) {T : Finset K}
    (hT : ∀ x ∈ T, x^q = x ∧ (eval x f)^w = σ) :
    T.card * t ≤ u+q*(v-1)+w*f.natDegree := by
  have hf : f ≠ 0 := by
    rw [hg]
    exact mul_ne_zero (X_sub_C_ne_zero _) (fun h => ha (by rw [h,eval_zero]))
  choose G hG hd using fun (i : Slots u v) (r : Fin t) =>
    jet f hf a (w*i.1.val) i.2.1.val r.val
  let A := fun (i : Slots u v) (r : Fin t) =>
    C (σ^i.1.val) * ((X-C (a^q))^i.2.2.val * G i r)
  have hA (i : Slots u v) (r : Fin t) : (A i r).natDegree < u+v+t*f.natDegree := by
    apply lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_mul_le)
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    have := (hd i r).trans (Nat.add_le_add_left (Nat.mul_le_mul_right f.natDegree r.isLt.le) _)
    omega
  obtain ⟨c,hc,hr⟩ := conditions A hA (by simpa [Slots] using hs)
  refine (PaleyPole.multiplicity_count
    (independent hq hu hg ha c hc) (S := T) (N := t) ?_).trans (degree_bound c)
  intro x hx
  obtain ⟨hxq,hfx⟩ := hT x hx
  refine (vanishing_criterion _ _ _).mpr fun r hrt => ?_
  let d : Fin t := ⟨r,hrt⟩
  have hw : 0 < w := by
    have : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hs)
    omega
  have hne : eval x f ≠ 0 := fun h => hn (by rw [← hfx,h,zero_pow hw.ne'])
  apply mul_left_cancel₀ (pow_ne_zero r hne)
  rw [mul_zero, ← show eval x (0 : K[X]) = 0 from eval_zero, ← hr d]
  rw [map_sum, eval_finsetSum, eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro i _
  have hgx := congrArg (eval x) (hG i d)
  rw [eval_mul, eval_mul, eval_pow, eval_pow, pow_mul (eval x f), hfx] at hgx
  change eval x f ^ r * eval x (hasseDeriv r _) = _ at hgx
  simp only [basisColumn, hasse_scalar, eval_mul, eval_C,
    freeze hpow a x hxq _ (hrt.trans_le ht), A, eval_pow, eval_sub, eval_X]
  linear_combination c i * (x-a^q)^i.2.2.val * hgx

/-- A uniform threshold for correlation length M and relative error 1/k. -/
def threshold (k M : ℕ) :=
  let d := k * (M+1)
  2*(2*d * (d+1 + 2*d*M) + 1) + 1

private theorem bound_side {p e q w k M : ℕ} [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (hq : q = 2*w+1) (hlarge : threshold k M ≤ q)
    {a σ : K} {f g : K[X]} (hg : f = (X-C a)*g) (ha : eval a g ≠ 0)
    (hd : f.natDegree ≤ M) (hn : σ ≠ 0) {T : Finset K}
    (hT : ∀ x ∈ T, x^q = x ∧ (eval x f)^w = σ) :
    (k : ℤ) * (2*T.card - (q:ℤ)) ≤ q := by
  let d := k * (M+1)
  let u := 2*d * (d+1+2*d*M)+1
  have hu : u ≤ w := by
    change 2*u+1 ≤ q at hlarge
    omega
  have ht : 2*d ≤ u := by
    have h₁ : 1 ≤ d+1+2*d*M := by omega
    exact le_trans (Nat.le_mul_of_pos_right (2*d) h₁) (Nat.le_succ _)
  have hs : 2*d * (u+(d+1)+2*d*f.natDegree) < 2*(u*(d+1)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _))
    dsimp [u]
    ring_nf
    omega
  have hb := auxiliary hpow hq hu (show 2*d ≤ q by omega) hg ha hs hn hT
  rw [Nat.add_sub_cancel] at hb
  have he := calc
    T.card * (2*d) ≤ u + q*d + w*f.natDegree := hb
    _ ≤ q + q*d + q*M := Nat.add_le_add (Nat.add_le_add_right (by omega) _)
        (Nat.mul_le_mul (by omega) hd)
  dsimp [d] at he
  have hz : (T.card:ℤ)*(2*(k*(M+1:ℤ))) ≤ q+q*(k*(M+1:ℤ))+q*(M:ℤ) := by
    exact_mod_cast he
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < M+1 by omega)
  linarith only [hz]

/-- Uniform cancellation at any bounded degree for a lifted sign function. -/
theorem cancellation {p e q w k M : ℕ} [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (hq : q = 2*w+1) (hlarge : threshold k M ≤ q)
    {a : K} {f g : K[X]} (hg : f = (X-C a)*g) (ha : eval a g ≠ 0)
    (hd : f.natDegree ≤ M) {T : Finset K} (hcard : T.card = q)
    (hT : ∀ x ∈ T, x^q = x)
    (s : K → ℤ) (hc : ∀ x ∈ T, s x = 1 ∨ s x = -1)
    (he : ∀ x ∈ T, (eval x f)^w = (s x : K)) :
    |(k : ℤ) * ∑ x ∈ T, s x| ≤ q := by
  classical
  have hside (v : ℤ) (hv : v = 1 ∨ v = -1) :
      (k:ℤ) * (v * ∑ x ∈ T, s x) ≤ q := by
    have hn : (v:K) ≠ 0 := by rcases hv with rfl | rfl <;> simp
    have hb := bound_side hpow hq hlarge hg ha hd hn
      (T := T.filter fun x => s x = v) (fun x hx => by
        obtain ⟨ht,hv'⟩ := mem_filter.mp hx
        exact ⟨hT _ ht, by rw [he x ht,hv']⟩)
    have heq (x) (h : x ∈ T) : v * s x = (if s x = v then (2:ℤ) else 0) - 1 := by
      rcases hv with rfl | rfl <;> rcases hc _ h with hs | hs <;> norm_num [hs]
    rw [mul_sum, sum_congr rfl heq, sum_sub_distrib, ← sum_filter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard, mul_comm _ (2:ℤ)]
    exact hb
  have h₁ := hside 1 (Or.inl rfl)
  have h₂ := hside (-1) (Or.inr rfl)
  rw [one_mul] at h₁
  rw [neg_one_mul, mul_neg] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Character
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]
open PaleyNeighbors

variable {T V W : Finset K} {p e q w k l : ℕ}

/-- One representative from each of several nontrivial conjugacy classes. -/
structure Reps (q : ℕ) (V : Finset K) : Prop where
  period : ∀ v ∈ V, (v^q)^q = v
  apart : ∀ v ∈ V, ∀ w ∈ V, v ≠ w^q

theorem Reps.sub (h : Reps q V) (hw : W ⊆ V) : Reps q W :=
  ⟨fun v hv => h.period v (hw hv), fun v hv w hw' => h.apart v (hw hv) w (hw hw')⟩

theorem Reps.free (h : Reps q V) {v : K} (hv : v ∈ V) : v ≠ v^q := h.apart v hv v hv

/-- Simultaneous neighbors in the distinguished subfield. -/
def common (T V : Finset K) (q w : ℕ) : Finset K := by
  classical
  exact T.filter fun x => ∀ v ∈ V, positive q w v x

@[simp] theorem mem_common {x : K} :
    x ∈ common T V q w ↔ x ∈ T ∧ ∀ v ∈ V, positive q w v x := by
  classical
  exact mem_filter

theorem common_anti (h : W ⊆ V) : common T V q w ⊆ common T W q w := by
  intro x hx
  obtain ⟨ht,h⟩ := mem_common.mp hx
  exact mem_common.mpr ⟨ht, fun v hv => h v (‹W ⊆ V› hv)⟩

namespace Character

private theorem orbit_sum [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (B : Base T q w) (hlarge : threshold k (2*l) ≤ q)
    (hV : Reps q V) (hc : V.card ≤ l) (hn : V.Nonempty) :
    |(k:ℤ) * ∑ x ∈ T, ∏ v ∈ V, sign q w v x| ≤ q := by
  classical
  let P := fun v : K => (X-C v)*(X-C (v^q))
  obtain ⟨a,ha⟩ := hn
  let g := (X-C (a^q)) * ∏ v ∈ V.erase a, P v
  have hf : ∏ v ∈ V, P v = (X-C a)*g := by
    rw [← mul_prod_erase _ _ ha]
    exact mul_assoc _ _ _
  have hg : eval a g ≠ 0 := by
    simp only [g,eval_mul,eval_sub,eval_X,eval_C,eval_prod]
    apply mul_ne_zero (sub_ne_zero.mpr (hV.free ha))
    apply prod_ne_zero_iff.mpr
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    simp only [P,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      (sub_ne_zero.mpr (hV.apart a ha v hv))
  have hd : (∏ v ∈ V, P v).natDegree ≤ 2*l := by
    apply (natDegree_prod_le ..).trans
    calc
      _ ≤ ∑ _v ∈ V, 2 := sum_le_sum fun v _ => natDegree_mul_le.trans (by
        simp only [natDegree_X_sub_C]; decide)
      _ = 2*V.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  refine cancellation hpow B.half.symm hlarge hf hg hd B.size
    (fun x hx => (B.fix x).mp hx) _ ?_ ?_
  · intro x _
    apply sq_eq_one_iff.mp
    rw [← Finset.prod_pow]
    exact prod_eq_one fun v _ => sq_eq_one_iff.mpr (sign_cases q w v x)
  · intro x hx
    rw [eval_prod, ← Finset.prod_pow, Int.cast_prod]
    apply prod_congr rfl
    intro v hv
    simp only [P,eval_mul,eval_sub,eval_X,eval_C]
    exact norm_sign B hx (hV.free hv) (hV.period v hv)

private theorem expand (T V : Finset K) (q w : ℕ) :
    (2:ℤ)^V.card * (common T V q w).card =
      ∑ W ∈ V.powerset, ∑ x ∈ T, ∏ v ∈ W, sign q w v x := by
  classical
  rw [sum_comm]
  have he (x : K) : (∑ W ∈ V.powerset, ∏ v ∈ W, sign q w v x) =
      if ∀ v ∈ V, positive q w v x then (2:ℤ)^V.card else 0 := by
    rw [← prod_one_add (f := fun v => sign q w v x)]
    split
    next h =>
      rw [prod_congr rfl (show ∀ v ∈ V, 1+sign q w v x = (2:ℤ) from
        fun v hv => by rw [sign_one (h v hv)]; decide), prod_const]
    next h =>
      push Not at h
      obtain ⟨v,hv,h⟩ := h
      exact prod_eq_zero hv (by simp [sign,h])
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul, common, mul_comm]

/-- Uniformity over the choice of at most l distinct orbits. -/
theorem common_error [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (B : Base T q w) (hlarge : threshold k (2*l) ≤ q)
    (hV : Reps q V) (hc : V.card ≤ l) :
    |(k:ℤ)*((2:ℤ)^V.card*(common T V q w).card-q)| ≤ (2:ℤ)^V.card*q := by
  classical
  rw [expand]
  have he : (∅ : Finset K) ∈ V.powerset := mem_powerset.mpr (empty_subset _)
  rw [← add_sum_erase _ _ he]
  simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one,B.size,add_sub_cancel_left]
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ V.powerset.erase ∅, (q:ℤ) := by
      apply sum_le_sum
      intro W hW
      obtain ⟨hn,hW⟩ := mem_erase.mp hW
      have hs := mem_powerset.mp hW
      exact orbit_sum hpow B hlarge (hV.sub hs) ((card_le_card hs).trans hc)
        (nonempty_iff_ne_empty.mpr hn)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_le_card (erase_subset ∅ V.powerset)).trans_eq (card_powerset V)

end Character

/-- Mutual approximation to a reciprocal power of two, cleared of
denominators. -/
def Near (k q t n : ℕ) : Prop :=
  k * (2^t * n) ≤ k*q+2^t*q ∧ k*q ≤ k*(2^t*n)+2^t*q

theorem common_near [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (B : Base T q w) (hlarge : Character.threshold k (2*l) ≤ q)
    (hV : Reps q V) (hc : V.card ≤ l) :
    Near k q V.card (common T V q w).card := by
  obtain ⟨hl,hu⟩ := abs_le.mp (Character.common_error hpow B hlarge hV hc)
  rw [mul_sub, sub_le_iff_le_add'] at hu
  rw [mul_sub, le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add] at hl
  constructor
  · exact_mod_cast hu
  · exact_mod_cast hl

section Representatives

open scoped Classical

/-- Saturation under conjugation. -/
def sat (q : ℕ) (V : Finset K) := V ∪ V.image (·^q)

theorem card_sat : (sat q V).card ≤ 2*V.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)

theorem sat_contains : V ⊆ sat q V := subset_union_left

theorem Reps.grow (h : Reps q V) {v : K} (hfree : v ≠ v^q)
    (hfix : (v^q)^q = v) (hn : v ∉ sat q V) :
    Reps q (insert v V) := by
  have hap (u : K) (hu : u ∈ V) : v ≠ u^q :=
    fun he => hn (mem_union_right _ (mem_image.mpr ⟨u,hu,he.symm⟩))
  refine ⟨fun u hu => ?_,fun u hu y hy => ?_⟩
  · rcases mem_insert.mp hu with rfl | ha
    · exact hfix
    exact h.period _ ha
  rcases mem_insert.mp hu with rfl | huu <;> rcases mem_insert.mp hy with rfl | hyy
  · exact hfree
  · exact hap _ hyy
  · exact fun he => hap _ huu (by rw [he,hfix])
  exact h.apart _ huu _ hyy

theorem representatives (hfree : ∀ v ∈ W, v ≠ v^q) (hfix : ∀ v ∈ W, (v^q)^q = v) :
    ∃ V ⊆ W, Reps q V ∧ W ⊆ sat q V := by
  have h0 : (W.powerset.filter (Reps q)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      ⟨by simp,by simp⟩⟩⟩
  obtain ⟨V,hV,hmax⟩ := exists_maximal h0
  obtain ⟨hs,h⟩ := mem_filter.mp hV
  have hsub := mem_powerset.mp hs
  refine ⟨V,hsub,h,fun v hv => ?_⟩
  by_contra hn
  have hi : insert v V ∈ W.powerset.filter (Reps q) := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hv hsub), h.grow (hfree _ hv) (hfix _ hv) hn⟩
  have hi' : insert v V ⊆ V := hmax hi (subset_insert _ _)
  exact hn (sat_contains (hi' (mem_insert_self ..)))

theorem common_sat (hV : Reps q V) (h : W ⊆ sat q V) :
    common T V q w ⊆ common T W q w := by
  intro x hx
  obtain ⟨ht,hall⟩ := mem_common.mp hx
  refine mem_common.mpr ⟨ht, fun v hv => ?_⟩
  rcases mem_union.mp (show v ∈ V ∪ V.image (·^q) from h hv) with hi|hi
  · exact hall _ hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  unfold positive
  rw [hV.period u hu]
  exact (hall u hu).symm

end Representatives

/-- The quartic bound controls the number of different exterior pairs
without a prior degree bound on the simultaneous character expansion. -/
theorem second_moment [Fact p.Prime] [CharP K p]
    (hpow : q = p^e) (B : Base T q w) (h2 : (2:K) ≠ 0)
    (hq : 4 ≤ q) (hV : Reps q V) :
    (common T V q w).card * V.card ≤ 2*q.sqrt*V.card+q := by
  classical
  by_cases hn : V.Nonempty
  · have hsq := Nat.sqrt_le q
    have hs : 2*q.sqrt ≤ q := by nlinarith
    let R := (2:ℤ)*q.sqrt
    have hp (x : K) : (X-C x)^q = X^q-C (x^q) := by
      rw [hpow, sub_pow_char_pow,map_pow]
    have hb (v : K) (hv : v ∈ V) :
        ∑ u ∈ V, ∑ x ∈ T, sign q w v x * sign q w u x ≤ (V.card:ℤ)*R+q := by
      refine le_trans (PaleyMoment.row (U := {v}) (a := 1) (H := R) (q := q)
        (by simp) (by unfold R; exact_mod_cast hs) ?_ ?_) ?_
      · intro u _
        calc
          _ ≤ ∑ _x ∈ T, (1:ℤ) := by
            apply sum_le_sum
            intro x _
            rcases sign_cases q w v x with hv'|hv' <;>
              rcases sign_cases q w u x with hu'|hu' <;> rw [hv',hu'] <;> norm_num
          _ = q := by simp [B.size]
      · intro u hu hne
        have he := correlation B h2 (by omega) hp (hV.free hv) (hV.period v hv)
          (hV.free hu) (hV.period u hu)
          (Ne.symm (mt mem_singleton.mpr hne)) (hV.apart v hv u hu)
        exact he.trans (sub_le_self _ (by decide))
      · have : 0 ≤ R := by unfold R; positivity
        simp only [Nat.cast_one, one_mul]
        omega
    have he := PaleyMoment.estimate (g := sign q w) hn
      (show common T V q w ⊆ T from fun x hx => (mem_common.mp hx).1)
      (fun v hv x hx => sign_one ((mem_common.mp hx).2 v hv))
      (fun v hv => sign_sum B (hV.free hv)) hb 1 0 (by decide) (by decide)
    simp only [R,add_zero,one_pow,mul_one,one_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_mul,mul_zero,sub_zero,add_zero] at he
    rw [mul_comm (V.card:ℤ) _] at he
    exact_mod_cast he
  simp [not_nonempty_iff_eq_empty.mp hn]

end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]
open PaleyNeighbors

variable {T V W : Finset K} {p e q w k l : ℕ}

variable {t n r b : ℕ}

/-- Tolerance can be relaxed. -/
lemma Near.weaken (hn : Near b q t n) (hk : k ≤ b) : Near k q t n := by
  obtain ⟨h₁,h₂⟩ := hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  constructor
  · rcases le_total (2^t*n) q with h|h
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right ..)
    linarith only [h₁, Nat.mul_le_mul_left d h]
  · rcases le_total q (2^t*n) with h|h
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right ..)
    linarith only [h₂, Nat.mul_le_mul_left d h]

lemma Near.add (h : Near b q t r) (hb : 2*k ≤ b)
    (hr : r ≤ n) (hn : 2*k*n ≤ 2*k*r+q) : Near k q t n := by
  obtain ⟨h₁,h₂⟩ := h.weaken hb
  constructor
  · linarith only [h₁, Nat.mul_le_mul_left (2^t) hn]
  · have he := Nat.mul_le_mul_left (2*k) (Nat.mul_le_mul_left (2^t) hr)
    linarith only [h₂, he, Nat.zero_le (2^t*q)]

lemma Near.small (h : Near b q t n) (hb : 2*k ≤ b) (ht : 2*k ≤ 2^t) :
    k*n ≤ q := by
  have h₁ := (h.weaken hb).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^t by positivity)
  linarith only [h₁, Nat.mul_le_mul_right q ht]

lemma near_tail (h : k*n ≤ q) (ht : k ≤ 2^t) : Near k q t n := by
  constructor
  · linarith only [Nat.mul_le_mul_left (2^t) h, Nat.zero_le (k*q)]
  · exact (Nat.mul_le_mul_right q ht).trans (Nat.le_add_left ..)

lemma Near.separation (h : Near b q t n) (h' : Near b q (t+1) r)
    (hq : 0 < q) (hb : 8*2^t ≤ b) : r < n := by
  have h₁ := (h.weaken hb).2
  have h₂ := (h'.weaken hb).1
  rw [pow_succ] at h₂
  by_contra! hnr
  have hp : 0 < 2^t*q := by positivity
  have hm := Nat.mul_le_mul_left (8*2^t) (Nat.mul_le_mul_left (2^t) hnr)
  linarith only [h₁,h₂,hp,hm]

/-- The subfield and all bounded lists of exterior orbits are considered
simultaneously. Both thresholds depend only on the requested tolerance. -/
structure Window (k q : ℕ) : Prop where
  pos : 1 ≤ k
  size : (16*k)^2 ≤ q
  error : Character.threshold (8*2^(4*k)) (2*(4*k+1)) ≤ q

lemma Window.root (h : Window k q) : 16*k ≤ q.sqrt :=
  Nat.le_sqrt.mpr (by rw [← sq]; exact h.size)

lemma Window.large (h : Window k q) : 16*k ≤ q := h.root.trans (Nat.sqrt_le_self _)

lemma Window.base (h : Window k q) : 4 ≤ q := by
  have := h.pos
  have := h.large
  omega

lemma Window.budget (h : Window k q) (h₂ : n ≤ r+2*q.sqrt) :
    2*k*n ≤ 2*k*r+q := by
  have h₃ := (Nat.mul_le_mul_right q.sqrt (show 4*k ≤ q.sqrt from
    le_trans (by omega) h.root)).trans (Nat.sqrt_le _)
  linarith only [Nat.mul_le_mul_left (2*k) h₂,h₃]

lemma dyadic_scale (k : ℕ) : 4*k ≤ 2^(4*k) := Nat.lt_two_pow_self.le

lemma Window.cover (h : Window k q) {i : ℕ}
    (hn : Near (8*2^(4*k)) q i r) (hr : r ≤ n) (hnr : n ≤ r+2*q.sqrt) :
    Near k q i n := by
  exact hn.add (by have := dyadic_scale k; omega) hr (h.budget hnr)

lemma Window.short (h : Window k q) (hr : Near (8*2^(4*k)) q (4*k) r)
    (hnr : n ≤ r+2*q.sqrt) : k*n ≤ q := by
  have hs := dyadic_scale k
  have he := hr.small (k := 2*k) (by omega) (by omega)
  have hb := h.budget (n := r+2*q.sqrt) (r := r) le_rfl
  linarith only [hb,he,Nat.mul_le_mul_left k hnr]

lemma Window.few [Fact p.Prime] [CharP K p] (h : Window k q)
    (hpow : q = p^e) (B : Base T q w) (h2 : (2:K) ≠ 0)
    (hV : Reps q V) (hr : 4*q.sqrt < (common T V q w).card) :
    V.card ≤ q.sqrt := by
  have hx := second_moment hpow B h2 h.base hV
  by_contra! ht
  have hb := Nat.mul_le_mul_right V.card (show 4*q.sqrt+1 ≤ _ from hr)
  have hc := Nat.mul_le_mul_left (2*q.sqrt+1) ht
  linarith only [hx,hb,hc,Nat.lt_succ_sqrt q,Nat.zero_le (q.sqrt*q.sqrt),Nat.zero_le q.sqrt]

/-- Once a subline contains enough points, the spectrum conclusion uses
only maximality and the two different correlation estimates. -/
theorem Window.exclusion [Fact p.Prime] [CharP K p] (h : Window k q)
    (hpow : q = p^e) (B : Base T q w) (h2 : (2:K) ≠ 0) (hV : Reps q V)
    (hr : 4*q.sqrt < (common T V q w).card)
    (hn₁ : (common T V q w).card ≤ n)
    (hn₂ : n ≤ (common T V q w).card+2*V.card) :
    ∃ t, Near k q t n := by
  have hf := h.few hpow B h2 hV hr
  have hn : n ≤ (common T V q w).card+2*q.sqrt := by omega
  by_cases hc : V.card ≤ 4*k
  · exact ⟨V.card,h.cover (common_near hpow B h.error hV (by omega)) hn₁ hn⟩
  obtain ⟨W,hs,he⟩ := exists_subset_card_eq (le_of_not_ge hc)
  have hm := common_near hpow B h.error (hV.sub hs) (by omega)
  rw [he] at hm
  have hsub := card_le_card (common_anti (T := T) (q := q) (w := w) hs)
  exact ⟨4*k,near_tail (h.short hm (by omega)) (by have := dyadic_scale k; omega)⟩

end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]
open PaleyNeighbors

variable {T V W : Finset K} {p e q w k l : ℕ}

/-- The diagonal causes no exceptions in the algebraic adjacency test. -/
def Clique (S : Finset K) := ∀ x ∈ S, ∀ y ∈ S, IsSquare (x-y)

structure Full (S : Finset K) : Prop where
  clique : Clique S
  closed : ∀ x, (∀ y ∈ S, IsSquare (x-y)) → x ∈ S

variable {S : Finset K}

theorem Full.maximal (hS : Full S) (V : Finset K) (hV : Clique V)
    (hs : S ⊆ V) : V = S :=
  Subset.antisymm (fun x hx => hS.closed _ (fun y hy => hV x hx y (hs hy))) hs

lemma clique_insert (hs : IsSquare (-1:K)) (hS : Clique S) {x : K}
    (hx : ∀ y ∈ S, IsSquare (x-y)) [DecidableEq K] : Clique (insert x S) := by
  intro u hu v hv
  rcases mem_insert.mp hu with rfl | ha <;> rcases mem_insert.mp hv with rfl | hb
  · rw [sub_self]; exact IsSquare.zero
  · exact hx v hb
  · simpa using hs.mul (hx u ha)
  exact hS u ha v hb

theorem full_of_maximal (hs : IsSquare (-1:K)) (hS : Clique S)
    (hm : ∀ V, Clique V → S ⊆ V → V = S) : Full S := by
  classical
  refine ⟨hS,fun x hx => ?_⟩
  have he := hm (insert x S) (clique_insert hs hS hx) (subset_insert ..)
  simpa only [he] using mem_insert_self x S

variable [Fintype K]

theorem extend_full (hs : IsSquare (-1:K)) (hS : Clique S) :
    ∃ V, Full V ∧ S ⊆ V := by
  classical
  have hn : (univ.filter fun V => Clique V ∧ S ⊆ V).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_univ _,hS,Subset.rfl⟩⟩
  obtain ⟨V,hv,hm⟩ := exists_maximal hn
  obtain ⟨_,hV,hs'⟩ := mem_filter.mp hv
  exact ⟨V, full_of_maximal hs hV (fun U hU hu =>
    Subset.antisymm (hm (mem_filter.mpr ⟨mem_univ _,hU,hs'.trans hu⟩) hu) hu),hs'⟩

/-- Quadratic extension and fixed subfield, in the coordinates of the graph. -/
structure Plane (T : Finset K) (q w : ℕ) : Prop extends Base T q w where
  order : Fintype.card K = q^2
  odd : ringChar K ≠ 2
  two : (2:K) ≠ 0

namespace Plane

theorem period (D : Plane T q w) (x : K) : (x^q)^q = x := by
  rw [← pow_mul, ← sq, ← D.order]
  exact FiniteField.pow_card _

theorem square (D : Plane T q w) (u : K) :
    IsSquare u ↔ u^(w+1) = (u^q)^(w+1) := by
  by_cases hn : u = 0
  · have hq : 0 < q := by have := D.half; omega
    simp [hn,zero_pow hq.ne']
  have hq : Fintype.card K/2 = w*(q+1) := by
    rw [D.order,← D.half,show (2*w+1)^2 = 2*(w*(2*w+1+1))+1 by ring]
    omega
  have he : q*(w+1) = w*(q+1)+(w+1) := by rw [← D.half];ring
  rw [FiniteField.isSquare_iff D.odd hn, hq, ← pow_mul, he, pow_add u (w*(q+1))]
  exact ⟨fun h => by rw [h,one_mul],fun h => mul_right_cancel₀ (pow_ne_zero (w+1) hn)
    (by rw [one_mul];exact h.symm)⟩

theorem fixed_square (D : Plane T q w) {u : K} (hu : u^q = u) : IsSquare u :=
  (D.square u).mpr (by rw [hu])

theorem line (D : Plane T q w) : Clique T := by
  intro u hu v hv
  exact D.fixed_square (by rw [D.sub,(D.fix u).mp hu,(D.fix v).mp hv])

theorem negative (D : Plane T q w) : IsSquare (-1:K) := by
  apply D.fixed_square
  simpa [zero_pow (show q ≠ 0 by have := D.half; omega)] using D.sub 0 1

theorem test (D : Plane T q w) {x : K} (hx : x ∈ T) (v : K) :
    IsSquare (x-v) ↔ positive q w v x := by
  rw [D.square, D.sub, (D.fix x).mp hx]
  rfl

theorem bound (D : Plane T q w) (hS : Clique S) : S.card ≤ q := by
  classical
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare D.odd
  let f : K × K → K := fun z => z.1+a*z.2
  have hi : Set.InjOn f ↑(S ×ˢ S) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    change x+a*y = u+a*v at he
    have hyv : y = v := by
      by_contra hn
      apply ha
      rw [show a = (u-x)/(y-v) from (eq_div_iff (sub_ne_zero.mpr hn)).mpr
        (by linear_combination he)]
      exact (hS _ hu _ hx).div (hS _ hy _ hv)
    subst v
    exact Prod.ext (add_right_cancel he) rfl
  have hc := card_le_univ ((S ×ˢ S).image f)
  rw [D.order,card_image_iff.mpr hi,card_product] at hc
  nlinarith

section Intersection

open scoped Classical

theorem intersection (D : Plane T q w) (hS : Full S) :
    S ∩ T = common T (S \ T) q w := by
  ext x
  rw [mem_inter,mem_common]
  refine ⟨fun hx => ⟨hx.2, fun v hv => (D.test hx.2 v).mp
    (hS.clique x hx.1 _ (mem_sdiff.mp hv).1)⟩, fun hx => ⟨hS.closed x ?_,hx.1⟩⟩
  intro v hv
  by_cases ht : v ∈ T
  · exact D.line _ hx.1 _ ht
  exact (D.test hx.1 v).mpr (hx.2 v (mem_sdiff.mpr ⟨hv,ht⟩))

/-- A large intersection forces the entire size near a dyadic level. -/
theorem exclusion [Fact p.Prime] [CharP K p] (D : Plane T q w)
    (hpow : q = p^e) (h : Window k q) (hS : Full S)
    (hr : 4*q.sqrt < (S ∩ T).card) : ∃ t, Near k q t S.card := by
  obtain ⟨V,hs,hV,hc⟩ := representatives (q := q) (W := S \ T)
    (fun v hv he => (mem_sdiff.mp hv).2 ((D.fix _).mpr he.symm)) (fun v _ => D.period _)
  have he := calc
    S ∩ T = common T (S \ T) q w := D.intersection hS
    _ = common T V q w := Subset.antisymm (common_anti hs) (common_sat hV hc)
  apply h.exclusion hpow D.toBase D.two hV
  · rwa [← he]
  · rw [← he];exact card_le_card inter_subset_left
  rw [← he]
  have ho := (card_le_card hc).trans card_sat
  have := card_sdiff_add_card_inter S T
  omega

end Intersection

/-- An entire translate, or any subset, realizes distinct conjugacy classes. -/
lemma translate (D : Plane T q w) (hq : 1 < q) {t : ℕ} (ht : t ≤ q) :
    ∃ V : Finset K, Clique V ∧ Reps q V ∧ V.card = t := by
  classical
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (s := T) (t := univ) (by rw [card_univ,D.size,D.order]; nlinarith)
  obtain ⟨U,hs,hU⟩ := exists_subset_card_eq (ht.trans_eq D.size.symm)
  refine ⟨U.image (a-·), ?_, ⟨fun x _ => D.period x, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [sub_sub_sub_cancel_left]
    exact D.line _ (hs hv) _ (hs hu)
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have he' : (a-u)^q = a-v := by rw [he,D.period]
    rw [D.sub,(D.fix v).mp (hs hv)] at he
    rw [D.sub,(D.fix u).mp (hs hu)] at he'
    apply ha
    apply (D.fix a).mpr
    apply mul_left_cancel₀ D.two
    linear_combination he' - he
  rw [card_image_of_injective _ (fun _ _ h => sub_right_injective h),hU]

section Realization

open scoped Classical

theorem combine (D : Plane T q w) (hV : Clique V) : Clique (V ∪ common T V q w) := by
  intro x hx y hy
  rcases mem_union.mp hx with hu|hu <;> rcases mem_union.mp hy with hv|hv
  · exact hV _ hu _ hv
  · obtain ⟨ht,hs⟩ := mem_common.mp hv
    simpa using D.negative.mul ((D.test ht x).mpr (hs x hu))
  · obtain ⟨ht,hs⟩ := mem_common.mp hu
    exact (D.test ht y).mpr (hs y hv)
  exact D.line _ (mem_common.mp hu).1 _ (mem_common.mp hv).1

/-- No maximal extension can introduce a fresh exterior orbit. -/
theorem confined [Fact p.Prime] [CharP K p] (D : Plane T q w)
    (hpow : q = p^e) (h : Window k q) (hV : Reps q V) (hl : V.card ≤ 4*k)
    (hS : Clique S) (hs : V ∪ common T V q w ⊆ S) :
    S ⊆ common T V q w ∪ sat q V := by
  intro x hx
  have hv : V ⊆ S := subset_union_left.trans hs
  by_cases ht : x ∈ T
  · exact mem_union_left _ (mem_common.mpr ⟨ht, fun v hvm =>
      (D.test ht v).mp (hS _ hx _ (hv hvm))⟩)
  apply mem_union_right
  by_contra hn
  have hg := hV.grow (v := x) (fun he => ht ((D.fix x).mpr he.symm)) (D.period _) hn
  have he : (insert x V).card = V.card+1 := card_insert_of_notMem (fun hc => hn (sat_contains hc))
  have h₁ := common_near hpow D.toBase h.error hV (by omega)
  have h₂ := common_near hpow D.toBase h.error hg (by omega)
  rw [he] at h₂
  have hlt := h₁.separation h₂ (by have := h.base; omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))
  apply not_le.mpr hlt
  apply card_le_card
  intro y hy
  obtain ⟨ht',hb⟩ := mem_common.mp hy
  refine mem_common.mpr ⟨ht',fun v hv' => ?_⟩
  rcases mem_insert.mp hv' with rfl|hu
  · exact (D.test ht' _).mp (hS _ (hs (mem_union_right _ hy)) _ hx)
  exact hb _ hu

/-- Uniform existence for every exponent, also beyond the useful range
of the finite character expansion. -/
theorem realize [Fact p.Prime] [CharP K p] (D : Plane T q w)
    (hpow : q = p^e) (h : Window k q) (t : ℕ) :
    ∃ S : Finset K, Full S ∧ Near k q t S.card := by
  have hq := h.large
  obtain ⟨V,hc,hV,he⟩ := D.translate (by have := h.base; omega)
    (t := min t (4*k)) (by omega)
  obtain ⟨S,hS,hs⟩ := extend_full D.negative (D.combine hc)
  have hb := card_le_card (D.confined hpow h hV (by omega) hS.clique hs)
  have hr := (card_le_card (subset_union_right.trans hs :
    common T V q w ⊆ S))
  have hu : S.card ≤ (common T V q w).card+2*q.sqrt :=
    hb.trans ((card_union_le ..).trans (Nat.add_le_add_left
      (card_sat.trans (Nat.mul_le_mul_left _ (by have := h.root;omega))) _))
  refine ⟨S,hS,?_⟩
  have ha := common_near hpow D.toBase h.error hV (by omega)
  rw [he] at ha
  rcases le_total t (4*k) with ht|ht
  · rw [min_eq_left ht] at ha
    exact h.cover ha hr hu
  rw [min_eq_right ht] at ha
  apply near_tail (h.short ha hu)
  have := (dyadic_scale k).trans (Nat.pow_le_pow_right (by decide) ht)
  omega

end Realization
end Plane
end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]
open PaleyNeighbors

variable {T V W : Finset K} {p e q w k l : ℕ}

open PaleyChart PaleyMixed
open scoped Classical

variable {S : Finset K} {a u v : K}

/-- Inversion with the pole sent to zero replaces the point at infinity by
the pole. This preserves maximality when the pole is a clique vertex. -/
theorem Full.invert (hS : Full S) (ha : a ∈ S) (hneg : IsSquare (-1:K)) :
    Full (S.image (invAt a)) := by
  have hi : invAt a a = 0 := by simp [invAt]
  refine ⟨?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    by_cases h : z = a
    · rw [h,hi,zero_sub]
      simpa [invAt] using hneg.mul (hS.clique w hw a ha).inv
    by_cases h' : w = a
    · rw [h',hi,sub_zero]
      exact (hS.clique z hz a ha).inv
    rw [inv_diff a h h']
    exact (hS.clique w hw z hz).div ((hS.clique z hz a ha).mul (hS.clique w hw a ha))
  intro x hx
  let z := x⁻¹+a
  have he : invAt a z = x := by simp [invAt,z]
  refine mem_image.mpr ⟨z,hS.closed z ?_, he⟩
  have hs : IsSquare (z-a) := by
    have hr := hx _ (mem_image_of_mem (invAt a) ha)
    rw [hi,sub_zero] at hr
    simpa [z] using hr.inv
  intro y hy
  by_cases hz : z = a
  · rw [hz]; exact hS.clique _ ha _ hy
  by_cases h : y = a
  · rwa [h]
  have hd := hx _ (mem_image_of_mem (invAt a) hy)
  rw [← he,inv_diff a hz h] at hd
  have ht := hd.mul (hs.mul (hS.clique y hy a ha))
  rw [div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr h))] at ht
  simpa using hneg.mul ht

theorem Full.scale (hS : Full S) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    Full (S.image (rescale u v)) := by
  have ht := hS.clique v hv u hu
  have hn : v-u ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [rescale_diff]
    exact (hS.clique _ hz _ hw).div ht
  intro x hx
  let z := x*(v-u)+u
  have he : rescale u v z = x := by
    rw [rescale,show z-u = x*(v-u) by simp [z],mul_div_cancel_right₀ _ hn]
  refine mem_image.mpr ⟨z,hS.closed z ?_, he⟩
  intro y hy
  have hd := hx _ (mem_image_of_mem (rescale u v) hy)
  rw [← he,rescale_diff] at hd
  simpa only [div_mul_cancel₀ _ hn] using hd.mul ht

theorem Full.chart (hS : Full S) (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hneg : IsSquare (-1:K)) (hne : u ≠ v) :
    Full (S.image (coord a u v)) := by
  have hi := (hS.invert ha hneg).scale (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
    ((inv_injective a).ne hne)
  rw [image_image] at hi
  exact hi

variable {L : Type*} [Field L]

lemma map_coord (φ : K →+* L) (a u v z : K) :
    φ (coord a u v z) = coord (φ a) (φ u) (φ v) (φ z) := by
  simp only [coord,rescale,invAt,map_div₀,map_sub,map_inv₀]

/-- A Möbius correspondence over any overfield can be used on the
original field by taking ratios of differences in a reciprocal chart. -/
theorem chart_from_mobius {ι : Type*} [Fintype ι] (φ : K →+* L)
    (σ : L →+* L) (hσ : ∀ z, σ z = z^q) (B : Base T q w) (hneg : IsSquare (-1:K))
    (hS : Full S) (f : ι → K) (hf : Function.Injective f)
    (hs : ∀ i, f i ∈ S) (hsize : 4*q.sqrt+3 ≤ Fintype.card ι)
    (hm : HasMobius (fun i => φ (f i)) q) :
    ∃ S' : Finset K, Full S' ∧ S'.card = S.card ∧ 4*q.sqrt < (S' ∩ T).card := by
  obtain ⟨a,b,c,d,had,_,hm⟩ := hm
  obtain ⟨i,hi⟩ := (card_pos.mp (show 0 < (univ : Finset ι).card by rw [card_univ];omega))
  let U := (univ : Finset ι).erase i
  have he : U.card+1 = Fintype.card ι := (card_erase_add_one hi).trans (card_univ)
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hg (m : ι) : σ (φ (f m))*(c*φ (f m)+d) = a*φ (f m)+b := by
    rw [hσ];exact hm m
  let g := coord (f i) (f j) (f k)
  have hin : Function.Injective g := coord_injective _ (hf.ne hjk)
  refine ⟨_,hS.chart (hs i) (hs j) (hs k) hneg (hf.ne hjk),
    card_image_of_injective _ hin,?_⟩
  have ha : U.image (g ∘ f) ⊆ S.image g ∩ T := by
    intro x hx
    obtain ⟨m,hmu,rfl⟩ := mem_image.mp hx
    refine mem_inter.mpr ⟨mem_image_of_mem _ (hs m), (B.fix _).mpr ?_⟩
    apply φ.injective
    rw [map_pow,Function.comp_apply,map_coord,← hσ]
    have ff := φ.injective.comp hf
    exact (coord_fixed σ (hg i) had (hg j) (hg k)
      (ff.ne (mem_erase.mp hj).1) (ff.ne (mem_erase.mp hk).1) (ff.ne hjk.symm)
      (ff.ne (mem_erase.mp hmu).1)).mpr (hg m)
  have hb := card_le_card ha
  rw [card_image_of_injective _ (hin.comp hf)] at hb
  exact lt_of_lt_of_le (by omega) hb

end PaleyLimit

end

noncomputable section

namespace PaleyLimit

open Polynomial Finset

variable {K : Type*} [Field K]
open PaleyNeighbors

variable {T V W : Finset K} {p e q w k l : ℕ}

variable [Fintype K]

/-- The geometric step takes place over an algebraic closure. Only the
resulting reciprocal chart is needed back in the original graph. -/
theorem Plane.subline [Fact p.Prime] [CharP K p] (hp : 3 ≤ p) (he : 1 ≤ e)
    (hpow : q = p^e) (D : Plane T q w) (h : Window k q)
    (hc : Sizes.cutoff k (2*k) ≤ q)
    {S : Finset K} (hS : Full S) (hs : q < k*S.card) :
    ∃ t, Near k q t S.card := by
  classical
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let _ : CharP L p := charP_of_injective_ringHom φ.injective p
  let σ := iterateFrobenius L p e
  have hσ (z : L) : σ z = z^q := by rw [hpow];exact iterateFrobenius_def _ _ _
  let M := S.image φ
  have hm : M.card = S.card := card_image_of_injective S φ.injective
  have hM (z : L) (hz : z ∈ M) : (z^q)^q = z := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    rw [← map_pow,← map_pow,D.period]
  have hsquare (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (u-z)^(w+1) = (u^q-z^q)^(w+1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have ht := (D.square _).mp (hS.clique b hb a ha)
    rw [D.sub] at ht
    simpa only [map_pow,map_sub] using congrArg φ ht
  have hg (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (z-u)*(z^q-u^q) = 0 ∨ ((z-u)*(z^q-u^q))^w = 1 := by
    by_cases he' : z = u
    · left;rw [he',sub_self,zero_mul]
    have hsub (x y : L) : (x-y)^q = x^q-y^q := by rw [← hσ,map_sub,hσ,hσ]
    right
    exact (split_norm D.half (sub_ne_zero.mpr he') (hsub z u)
      (by rw [hsub,hM _ hz,hM _ hu])).2.mpr (hsquare _ hu _ hz)
  obtain ⟨b,c,F,hc',hb,hF,hx,hy,hvan⟩ := Sizes.incidence hp he hpow h.pos h.large hc
    (S := M) (by rwa [hm]) (d := w+1) (by have := D.half;omega) hsquare
  have hq := calc
    25 ≤ (16*k)^2 := by have := h.pos;nlinarith
    _ ≤ q := h.size
  obtain ⟨U,hU,hsize,hfrac⟩ := concentration hpow D.half hq hM hg hc' hb F hF hx hy hvan
  choose f hf hf' using fun i : U => mem_image.mp (hU i.property)
  have hi : Function.Injective f := by
    intro i j heq
    exact Subtype.ext (by rw [← hf' i,← hf' j,heq])
  have hfr : PaleyMixed.HasMobius (fun i => φ (f i)) q := by
    simp_rw [hf']
    exact hfrac
  obtain ⟨Z,hZ,hcard,hh⟩ := chart_from_mobius φ σ hσ D.toBase D.negative hS f hi hf
    (by rwa [Fintype.card_coe]) hfr
  rw [← hcard]
  exact D.exclusion hpow h hZ hh

def sizeCut (k : ℕ) := (16*k)^2 + Character.threshold (8*2^(4*k)) (2*(4*k+1)) +
  Sizes.cutoff k (2*k)

omit [Fintype K] in
lemma off_diagonal {S : Finset K} :
    Clique S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y) := by
  refine ⟨fun h x hx y hy _ => h _ hx _ hy,fun h x hx y hy => ?_⟩
  by_cases he : x = y
  · rw [he,sub_self];exact IsSquare.zero
  exact h x hx y hy he

theorem near_iff {t n : ℕ} : Near k q t n ↔ k * Nat.dist (2^t*n) q ≤ 2^t*q := by
  unfold Near
  rcases le_total (2^t*n) q with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.mul_sub]
    have := Nat.mul_le_mul_left k h
    omega
  rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.mul_sub]
  have := Nat.mul_le_mul_left k h
  omega

lemma upper {E : Type} [Field E] [Fintype E] {U : Finset E}
    [Fact p.Prime] [CharP E p] (hp : 3 ≤ p) (he : 1 ≤ e)
    (hpow : q = p^e) (D : Plane U q w) (h : Window k q)
    (hc : Sizes.cutoff k (2*k) ≤ q)
    (hprime : IsPrimePow q) (hodd : Odd q)
    {S : Finset E} (hS : Full S) :
    ∃ t, Near k q t S.card := by
  by_cases hb : (q+q % 4)/2 < S.card
  · have hg := Conjectures.ArxivProblems.PaleyCliqueGap E q hprime hodd D.order
      S (off_diagonal.mp hS.clique)
      (fun V hv => hS.maximal V (off_diagonal.mpr hv))
    have hn : S.card = q := le_antisymm (D.bound hS.clique)
      (le_of_not_gt (fun hlt => hg ⟨hb,hlt⟩))
    exact ⟨0,near_iff.mpr (by simp [hn,Nat.dist])⟩
  rcases le_or_gt (k*S.card) q with hs|hs
  · exact ⟨k,near_tail hs Nat.lt_two_pow_self.le⟩
  exact D.subline hp he hpow h hc hS hs

end PaleyLimit
end

open PaleyLimit

theorem Conjectures.ArxivProblems.PaleyDensitySpectrum : (by
  classical
  exact ∀ k : ℕ, 0 < k → ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Odd q → Q ≤ q →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q^2 →
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)
    let M := fun S : Finset E => C S ∧ ∀ T, C T → S ⊆ T → T = S
    let A := fun (S : Finset E) (t : ℕ) => k * Nat.dist (2^t * S.card) q ≤ 2^t * q
    (∀ S, M S → ∃ t, A S t) ∧ (∀ t, ∃ S, M S ∧ A S t)) := by
  classical
  intro k hk
  refine ⟨sizeCut k,?_⟩
  intro q hq hodd hlarge E _ _ hE
  have h : Window k q := ⟨hk,by unfold sizeCut at hlarge; omega,
    by unfold sizeCut at hlarge;omega⟩
  have hc : Sizes.cutoff k (2*k) ≤ q := by unfold sizeCut at hlarge;omega
  obtain ⟨p,e,hp,he,hpow⟩ := (isPrimePow_nat_iff _).mp hq
  have hp' : 3 ≤ p := by
    have hp₂ := hp.two_le
    by_contra! hlt
    have hpd : 2 ∣ q := by
      rw [← hpow,show p = 2 by omega]
      exact dvd_pow_self _ he.ne'
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP E p := SquareFields.characteristic (t := e*2) hp
    (by rw [Nat.card_eq_fintype_card,hE,←hpow,pow_mul])
  obtain ⟨w,hw⟩ := hodd
  have hodd' : Odd q := ⟨w,hw⟩
  obtain ⟨σ,hσ⟩ := SquareFields.conjugation hE hq
  obtain ⟨T,hT⟩ := PaleyChart.base_field (RingHom.id E) hE hq.one_lt w hw.symm σ hσ
  have h₂ : (2:E) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff E p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp'))
  have D : Plane T q w := ⟨hT,hE,by rw [ringChar.eq E p];omega,h₂⟩
  constructor
  · intro S hS
    have hs := full_of_maximal D.negative (off_diagonal.mpr hS.1)
      (fun V hv => hS.2 V (off_diagonal.mp hv))
    obtain ⟨t,ht⟩ := upper hp' he hpow.symm D h hc hq hodd' hs
    exact ⟨t,near_iff.mp ht⟩
  intro t
  obtain ⟨S,hs,ht⟩ := D.realize hpow.symm h t
  exact ⟨S,⟨off_diagonal.mp hs.clique,
    fun V hv => hs.maximal V (off_diagonal.mpr hv)⟩,near_iff.mp ht⟩
