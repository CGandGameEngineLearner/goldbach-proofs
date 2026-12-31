import Mathlib
import Conjectures.ArxivProblems.PaleyJointWeights.Lifting
import Conjectures.ArxivProblems.PaleyJointWeights.Counting
import Conjectures.ArxivProblems.PaleyJointWeights.Patterns
import Conjectures.ArxivProblems.PaleySupportGap
import Conjectures.ArxivProblems.PowerCliqueSpectrum

/-!
# Sharp joint weights of Paley eigenspaces

Goryainov, Masley and Shalaginov, arXiv:2102.03822v3, Problem 2, ask about
the affine minimizers. We formulate and prove a two-parameter extension
of the support problem. It concerns prime parameters tending to infinity.
The new extremum imposes a simultaneous generation constraint on top of
the rank requirement. For r = k only joint support remains. At r = 1 it
gives the scalar support threshold for escaping every shorter list.

For the classical norm circle modes see Goryainov, Kabanov, Shalaginov
and Valyuzhenich, arXiv:1801.00438, Theorem 2. For bases made up of
optimal eigenfunctions see De Bruyn et al., arXiv:2611.25727. Compare
Wei's generalized Hamming weights and Couvreur's bounds for dual codes
on quadrics, doi:10.5802/jtnb.752, Proposition 4.1(iii). We use a direct
argument here, including for the underlying rectangular rank growth.

The approved PaleySupportGap module supplies the affine minimum geometry,
norm circle modes, integer transfer, pairing and moment relation.
PowerCliqueSpectrum supplies simultaneous character estimates and access
to the intersection and evaluation results of PaleyCliqueGap.

* Components and Projective place every mark of a short reduced word on
  a circle containing almost its full complement of marks.
* Patterns supplies the sign tests. Lifting finds one common generating
  list for all sufficiently short complex words on a given support.
* Counting bounds the saving possible at intersections. Here we combine
  these results and construct sharp affine witnesses using one common
  radius for all centers. This version of the construction benefited
  from the independent reading of the initial mathematical proposal.

Infinity is represented by none. All competing modes are projective.
-/

/-!
# The universal lower bound

Every small spanning word requiring at least k modes has exactly k
distinct circles. Count all ordered pairs and the ones admitting an extra
cancellation separately.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k r : ℕ} {g : Fin k → Option E → ℤ} {a : Fin k → Fin r → ℂ}
    {f : Option E → Fin r → ℂ}

lemma target_eq (H : Plenty k p) (r : ℕ) :
    target k r p + (k*k-k) + (k-r)*(k-r+1) = k*(p+1) := by
  have hb := H.small
  have hk : 2*k < p := by nlinarith
  have ht : k ≤ p+2 := by omega
  have hu : k ≤ k*k := by nlinarith
  have h₁ : (k-r)*(k-r+1) ≤ k*(k+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : k*(k+1) ≤ k*(p+2-k) := Nat.mul_le_mul_left _ (by omega)
  have h₃ := Nat.sub_add_cancel (h₁.trans h₂)
  have h₄ := congrArg (k*·) (Nat.sub_add_cancel ht)
  unfold target
  nlinarith [Nat.sub_add_cancel hu]

lemma target_width (H : Plenty k p) (h : 0 < k) (r : ℕ) :
    (k-1)*(p+1) < target k r p := by
  have he : (k-r)*(k-r+1) ≤ k*(k+1) := Nat.mul_le_mul (by omega) (by omega)
  have hh : (k-1)*(p+1) + (p+1) = k*(p+1) := by
    rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  nlinarith [target_eq H r,H.small,Nat.sub_le (k*k) k]

lemma tally (hg : ∀ i, Mode p e (g i)) :
    ∑ x, 2*(hits g x).card = 2*(k*(p+1)) := by
  rw [← Finset.mul_sum,count_hits]
  simp [fun i => (hg i).size]

omit [Field E] [Fintype E] [DecidableEq E] in
lemma coefficients (ha : Submodule.span ℂ (Set.range (mix g a)) = ⊤) :
    Submodule.span ℂ (Set.range a) = ⊤ := by
  rw [eq_top_iff,← ha,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

lemma lower_mix (D : OrderData E p) (H : Plenty k p) (he : PM e)
    (hg : ∀ i, Mode p e (g i)) (hi : Function.Injective fun i => marks (g i))
    (ha : ∀ i, a i ≠ 0) (hb : Submodule.span ℂ (Set.range (mix g a)) = ⊤) :
    target k r p ≤ (marks (mix g a)).card := by
  have hm (i : Fin k) : Circle p (marks (g i)) := ⟨e,he,g i,hg i,rfl⟩
  have pairs (P : Finset (Fin k × Fin k)) (hp : ∀ t ∈ P, t.1 ≠ t.2) :
      ∑ t ∈ P, (marks (g t.1) ∩ marks (g t.2)).card ≤ 2*P.card := by
    refine (sum_le_sum (fun t ht => (hm t.1).bound D (hm t.2)
      (fun h => hp t ht (hi h)))).trans ?_
    simp [mul_comm]
  have ho (t : Fin k × Fin k) (ht : t ∈ (univ : Finset (Fin k)).offDiag) :
      t.1 ≠ t.2 := (mem_offDiag.mp ht).2.2
  have ht (t : Fin k × Fin k) (ht : t ∈ twins a) : t.1 ≠ t.2 := (twin.mp ht).1
  have hu := pairs _ ho
  rw [offDiag_card,card_univ,Fintype.card_fin] at hu
  have hv := pairs _ ht
  have hw := twin_bound (coefficients hb)
  rw [Fintype.card_fin] at hw
  have hs := sum_le_sum (s := univ) (fun x _ => lower_point hg ha x)
  rw [tally hg,total_charge _ _ _ ht] at hs
  have := target_eq H r
  omega

theorem lower [Fact p.Prime] [CharP E p] (D : OrderData E p) (H : Plenty k p)
    (he : PM e) (hf : Admissible p e k f) : target k r p ≤ (marks f).card := by
  by_cases hs : (marks f).card ≤ k*(p+1)
  · obtain ⟨g,a,hg,hi,ha,h⟩ := lifting D H hf.1 he hs hf.2.2
    rw [h]
    exact lower_mix D H he hg hi ha (h ▸ hf.2.1)
  have := target_eq H r
  omega

end PaleyJoint
end

/-!
# Varying a common radius

Place the centers at twice the chosen parameters along a fixed direction.
A single pattern of linear factors indexed by the distinct squared
differences suffices for all pair intersections, including the requirement
on the sign. The zero difference selects the sign of the radius.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k : ℕ} {u v w : E} [Fact p.Prime] [CharP E p]
    (D : OrderData E p)

include D

open Polynomial PowerLimit.Kummer

lemma choose_radius (H : Plenty k p) :
    ∃ (b : Fin k → E) (w : E), Function.Injective b ∧ (∀ i, (b i)^p = b i) ∧
      w^p = w ∧ w ≠ 0 ∧ w^((p-1)/2) = 1 ∧
      ∀ i j, i ≠ j → ∃ t : E, t ≠ 0 ∧ t^2 = w+(b i-b j)^2 ∧ t^p = -t := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (base E p) by
      rw [Fintype.card_fin,Fintype.card_coe,base_size D];nlinarith [H.small])
  let b (i : Fin k) := (φ i).val
  have hb : Function.Injective b := Subtype.val_injective.comp φ.injective
  have hf (i : Fin k) : (b i)^p = b i := fixed.mp (φ i).property
  let diff (t : Fin k × Fin k) := (b t.1-b t.2)^2
  let S := insert 0 (univ.image diff)
  have hs : Fintype.card S ≤ (k+1)^2 := by
    rw [Fintype.card_coe]
    have h := card_image_le (s := univ) (f := diff)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at h
    exact (card_insert_le _ _).trans (by nlinarith)
  have hfix (x : E) (hx : x ∈ S) : x^p = x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact zero_pow D.power.one_lt.ne_zero
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    change ((b i-b j)^2)^p = _
    rw [← pow_mul,mul_comm 2 p,pow_mul,D.sub,hf,hf]
  let F (d : S) : E[X] := X-C (-d.val)
  have hF : Exclusive F (fun d => -d.val) := by
    refine ⟨fun _ => X_sub_C_ne_zero _,fun _ => ?_,?_⟩
    · rw [rootMultiplicity_X_sub_C,ite_eq_left rfl]
    intro i j hn
    rw [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun he => hn (Subtype.ext (neg_injective he.symm))
  let e (d : S) : E := if d.val = 0 then 1 else -1
  have he (d : S) : e d = 1 ∨ e d = -1 := by unfold e;split <;> tauto
  have h₁ (x : E) (hx : x ∈ base E p) (d : S) : (F d).eval x ^ p = (F d).eval x := by
    rw [eval_sub,eval_X,eval_C,sub_neg_eq_add,add_pow_char _ _ p,fixed.mp hx,hfix _ d.property]
  obtain ⟨T,hT,ht⟩ := pattern D hF (fun i => by rw [natDegree_X_sub_C];decide)
    (H.patterns _ hs) h₁ e he
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hT)
  obtain ⟨hw₁,hw₂⟩ := ht w hw
  have h₀ := hw₂ ⟨0,mem_insert_self _ _⟩
  simp only [F,e,eval_sub,eval_X,eval_C,neg_zero,sub_zero,ite_true] at h₀
  refine ⟨b,w,hb,hf,hw₁,h₀.1,h₀.2,?_⟩
  intro i j hij
  have hn : (b i-b j)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hb.ne hij))
  have hd : (b i-b j)^2 ∈ S :=
    mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  have hh := hw₂ ⟨_,hd⟩
  simp only [F,e,eval_sub,eval_X,eval_C,sub_neg_eq_add,ite_eq_right hn] at hh
  exact skew D (by rw [add_pow_char _ _ p,hw₁,hfix _ hd]) hh.1 hh.2

omit [Fact p.Prime] in
lemma realize_radius (hw : w^p = w) (hn : w ≠ 0) (hs : w^((p-1)/2) = 1)
    (hv : v ≠ 0) (he : quadraticChar E v = -e) :
    ∃ u : E, u ≠ 0 ∧ u^(p+1) = -w ∧ parity p (-((v*u)^(p-1))) = e := by
  have h : (-w)^p = -w := by rw [← neg_one_mul w,mul_pow,hw,D.odd.neg_one_pow]
  obtain ⟨u,hu,h'⟩ := prescribe D h (neg_ne_zero.mpr hn)
  have hp := scaled_sign D h' hs
  rw [D.sign_eq hu] at hp
  refine ⟨u,hu,h',?_⟩
  rw [D.sign_eq (mul_ne_zero hv hu),map_mul,he,mul_left_comm,hp]
  ring

end PaleyJoint
end

/-!
# Signed double crossings

The two explicit solutions at a pair of centers come from opposite
square roots of trace zero. A chord identity in the approved affine
support theorem gives cancellation at both marks.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k : ℕ} {u v w : E} [Fact p.Prime] [CharP E p]
    (D : OrderData E p)

include D

omit [Fact p.Prime] [CharP E p] in
lemma meet {i j t : E} (hv : v ≠ 0) (hu : u ≠ 0) (hi : i^p = i) (hj : j^p = j)
    (hn : u^(p+1) = -w) (ht : t^2 = w+(i-j)^2) (hf : t^p = -t) :
    v*(i+j+t) ∈ oval p (v*(2*i)) (v*u) ∩ oval p (v*(2*j)) (v*u) := by
  rw [mem_inter,on_oval (mul_ne_zero hv hu),on_oval (mul_ne_zero hv hu),
    show v*(i+j+t)-v*(2*i)=v*(t-(i-j)) by ring,
    show v*(i+j+t)-v*(2*j)=v*(t-(j-i)) by ring,
    mul_pow,mul_pow,mul_pow,hn]
  constructor <;> apply congrArg (v^(p+1) * ·) <;>
    rw [pow_succ,D.sub,D.sub,hf,hi,hj] <;> linear_combination -ht

omit [Fact p.Prime] in
lemma meet_twice {i j t : E} (hv : v ≠ 0) (hu : u ≠ 0) (hi : i^p = i) (hj : j^p = j)
    (hn : u^(p+1) = -w) (ht : t^2 = w+(i-j)^2) (hf : t^p = -t)
    (ht₀ : t ≠ 0) (hij : i ≠ j) :
    (oval p (v*(2*i)) (v*u) ∩ oval p (v*(2*j)) (v*u)).card = 2 := by
  have h : v*(2*i) ≠ v*(2*j) :=
    fun h => hij (mul_left_cancel₀ (two_ne D) (mul_left_cancel₀ hv h))
  have h₁ : 1 < (oval p (v*(2*i)) (v*u) ∩ oval p (v*(2*j)) (v*u)).card := by
    have hneg : (-t)^p = -(-t) := by
      rw [← neg_one_mul t,mul_pow,D.odd.neg_one_pow,hf,neg_one_mul,neg_one_mul]
    refine one_lt_card.mpr ⟨_,meet D hv hu hi hj hn ht hf,_,
      meet D hv hu hi hj hn (by rw [neg_sq,ht] : (-t)^2=_) hneg,?_⟩
    intro he
    have hz := add_left_cancel (mul_left_cancel₀ hv he)
    apply mul_ne_zero (two_ne D) ht₀
    linear_combination hz
  by_contra h₂
  exact h (D.three (mul_ne_zero hv hu) (mul_ne_zero hv hu) (by omega)).1

omit [Fact p.Prime] in
lemma opposite_marks {i j x : E} (hv : v ≠ 0) (hu : u ≠ 0) (hi : i^p = i) (hj : j^p = j)
    (hij : i ≠ j) (he : quadraticChar E v = -e) (hs : parity p (-((v*u)^(p-1))) = e)
    (hx : x ∈ oval p (v*(2*i)) (v*u)) (hy : x ∈ oval p (v*(2*j)) (v*u)) :
    mode p (v*(2*i)) (v*u) x = -mode p (v*(2*j)) (v*u) x := by
  have hw := mul_ne_zero hv hu
  let a := (x-v*(2*i))/(v*u)
  let b := (x-v*(2*j))/(v*u)
  have ha : a ∈ roots E p := (mem_oval hw).mp hx
  have hb : b ∈ roots E p := (mem_oval hw).mp hy
  have hd : v*u*(a-b) = v*(2*(j-i)) := by
    unfold a b
    rw [mul_sub,mul_div_cancel₀ _ hw,mul_div_cancel₀ _ hw]
    ring
  have hn := mul_ne_zero (two_ne D) (sub_ne_zero.mpr hij.symm)
  have hab : a ≠ b := fun h => mul_ne_zero hv hn (by rw [← hd,h,sub_self,mul_zero])
  have hf : (2*(j-i))^p = 2*(j-i) := by
    obtain ⟨σ,hσ⟩ := D.conj
    rw [← hσ,map_mul,map_ofNat,map_sub,hσ,hσ i,hi,hj]
  have hc := D.chord hw ha hb hab
  rw [hd,map_mul,one_sign D hf hn,mul_one,he,hs,neg_mul] at hc
  rw [mode,mode,ite_eq_left hx,ite_eq_left hy]
  apply mul_left_cancel₀ (show PM e by rw [← hs];exact pm _ _).ne
  rw [mul_neg]
  exact hc.symm

end PaleyJoint
end

/-!
# Sharp arrangements

The double intersections have opposite signs in pairs. This already
precludes triple intersections, without a further position assumption.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k r : ℕ} {g : Fin k → Option E → ℤ} {a : Fin k → Fin r → ℂ}
    {f : Option E → Fin r → ℂ}

structure Arrangement (p : ℕ) (e : ℤ) (g : Fin k → Option E → ℤ) : Prop where
  modes : ∀ i, Mode p e (g i)
  zero : ∀ i, g i none = 0
  size : ∀ i j, i ≠ j → (marks (g i) ∩ marks (g j)).card = 2
  opp : ∀ x, ∀ i ∈ hits g x, ∀ j ∈ hits g x, i ≠ j → g i x = -g j x

lemma make_arrangement [Fact p.Prime] [CharP E p] (D : OrderData E p)
    (H : Plenty k p) (he : PM e) :
    ∃ g : Fin k → Option E → ℤ, Arrangement p e g := by
  obtain ⟨b,w,hb,hf,hw,hn,hs,ht⟩ := choose_radius D H
  obtain ⟨v,hv,he'⟩ := character_exists D (negate_pm he)
  obtain ⟨u,hu,hw',hs'⟩ := realize_radius D hw hn hs hv he'
  let g (i : Fin k) := extend (mode p (v*(2*b i)) (v*u))
  refine ⟨g,fun i => hs' ▸ oval_mode D _ (mul_ne_zero hv hu),fun _ => rfl,?_,?_⟩
  · intro i j hij
    obtain ⟨t,ht₀,ht₁,ht₂⟩ := ht i j hij
    simp only [g,extend_marks,mode_mark,← affine_inter,card_affine]
    exact meet_twice D hv hu (hf i) (hf j) hw' ht₁ ht₂ ht₀ (hb.ne hij)
  intro x i hi j hj hij
  rw [hit,← marked] at hi hj
  simp only [g,extend_marks,mode_mark] at hi hj
  cases x with
  | none => exact (none_affine hi).elim
  | some x =>
    exact opposite_marks D hv hu (hf i) (hf j) (hb.ne hij) he' hs'
      (mem_affine.mp hi) (mem_affine.mp hj)

namespace Arrangement

variable (L : Arrangement p e g)
include L

lemma few (x : Option E) : (hits g x).card ≤ 2 := by
  by_contra! hn
  obtain ⟨i,hi,j,hj,t,ht,hij,hit',hjt⟩ := two_lt_card.mp hn
  have he := L.opp x i hi j hj hij
  have hf := L.opp x i hi t ht hit'
  have hh := L.opp x j hj t ht hjt
  exact (hit.mp hi) (by omega)

lemma distinct (D : OrderData E p) : Function.Injective (fun i => marks (g i)) := by
  intro i j he
  by_contra hn
  change marks (g i) = marks (g j) at he
  have h := L.size i j hn
  rw [he,inter_self,(L.modes j).size] at h
  have := D.large
  omega

lemma isolated (H : Plenty k p) (i : Fin k) :
    ∃ x : Option E, g i x ≠ 0 ∧ ∀ j, j ≠ i → g j x = 0 := by
  let F := (univ.erase i).biUnion fun j => marks (g i) ∩ marks (g j)
  have h : F.card ≤ (k-1)*2 := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun j hj => L.size i j (mem_erase.mp hj).1.symm),
      sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul]
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (h.trans_lt (show (k-1)*2 < (marks (g i)).card by
      rw [(L.modes i).size];nlinarith [H.small,Nat.sub_le k 1]))
  refine ⟨x,(marked _ _).mp hx,?_⟩
  intro j hj
  by_contra h'
  exact hx' (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,
    mem_inter.mpr ⟨hx,(marked _ _).mpr h'⟩⟩)

lemma all_pairs (P : Finset (Fin k × Fin k)) (hp : ∀ t ∈ P, t.1 ≠ t.2) :
    ∑ t ∈ P, (marks (g t.1) ∩ marks (g t.2)).card = P.card * 2 := by
  rw [sum_congr rfl (fun t ht => L.size _ _ (hp t ht)),sum_const,smul_eq_mul]

lemma upper (H : Plenty k p) (C : Finset (Fin k)) (hc : C.card = k-r+1)
    (he : ∀ i ∈ C, ∀ j ∈ C, a i = a j) :
    (marks (mix g a)).card ≤ target k r p := by
  have hs := sum_le_sum (s := univ) (fun x _ => upper_point C he x (L.few x) (L.opp x))
  rw [total_charge _ _ _ (fun _ h => (mem_offDiag.mp h).2.2),tally L.modes,
    L.all_pairs _ (fun _ h => (mem_offDiag.mp h).2.2),
    L.all_pairs _ (fun _ h => (mem_offDiag.mp h).2.2),offDiag_card,offDiag_card,
    card_univ,Fintype.card_fin,hc] at hs
  rw [show (k-r+1)*(k-r+1)-(k-r+1) = (k-r)*(k-r+1) by rw [Nat.succ_mul,Nat.add_sub_cancel]] at hs
  have := target_eq H r
  omega

end Arrangement

end PaleyJoint
end

/-!
# Exact attainment and the full hierarchy

Use one standard basis vector on the large group and each other basis
vector once. Private marks recover the full span. The support size alone
rules out every shorter presentation, even with other modes.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {k r : ℕ} {g : Fin k → Option E → ℤ} {a : Fin k → Fin r → ℂ}
    {f : Option E → Fin r → ℂ}

theorem assign (hr : 1 ≤ r) (hk : r ≤ k) :
    ∃ (a : Fin k → Fin r → ℂ) (C : Finset (Fin k)), C.card = k-r+1 ∧
      (∀ i ∈ C, ∀ j ∈ C, a i = a j) ∧ (∀ i, a i ≠ 0) ∧ Submodule.span ℂ (Set.range a) = ⊤ := by
  let b := Pi.basisFun ℂ (Fin r)
  let o : Fin r := ⟨0,hr⟩
  let a (i : Fin k) := if h : i.val < r then b ⟨i.val,h⟩ else b o
  have ha (j : Fin r) : a (Fin.castLE hk j) = b j := by
    simp [a,j.isLt]
  let U := univ.image (Fin.castLE hk)
  let C := insert (Fin.castLE hk o) (univ \ U)
  have hu : U.card = r := by
    unfold U
    rw [card_image_of_injective _ (Fin.castLE_injective hk),
      card_univ,Fintype.card_fin]
  have hc (i : Fin k) (hi : i ∈ C) : a i = b o := by
    rcases mem_insert.mp hi with rfl|ht
    · exact ha _
    have hn : ¬ i.val < r := fun h =>
      (mem_sdiff.mp ht).2 (mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩)
    simp [a,hn]
  refine ⟨a,C,?_,fun i hi j hj => (hc i hi).trans (hc j hj).symm,?_,?_⟩
  · have ho : Fin.castLE hk o ∈ U := mem_image_of_mem _ (mem_univ _)
    unfold C
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 ho),
      card_sdiff_of_subset (subset_univ _),hu,card_univ,Fintype.card_fin]
  · intro i
    unfold a
    split <;> exact b.ne_zero _
  rw [eq_top_iff,← b.span_eq]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,ha i⟩)

lemma Arrangement.span (H : Plenty k p) (L : Arrangement p e g)
    (ha : Submodule.span ℂ (Set.range a) = ⊤) :
    Submodule.span ℂ (Set.range (mix g a)) = ⊤ := by
  rw [eq_top_iff,← ha,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx,he⟩ := L.isolated H i
  have h : mix g a x ∈ Submodule.span ℂ (Set.range (mix g a)) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hv := Submodule.smul_mem _ (g i x:ℂ) h
  rwa [alone _ _ i _ he,scale_pm ((L.modes i).signed x hx)] at hv

theorem example_word [Fact p.Prime] [CharP E p] (D : OrderData E p) (H : Plenty k p)
    (he : PM e) (hr : 1 ≤ r) (hk : r ≤ k) :
    ∃ f : Option E → Fin r → ℂ, Admissible p e k f ∧ f none = 0 ∧
      (marks f).card = target k r p := by
  obtain ⟨g,L⟩ := make_arrangement D H he
  obtain ⟨a,C,hc,hh,hn,ha⟩ := assign hr hk
  have hspan := L.span H ha
  have hd := le_antisymm (L.upper H C hc hh)
    (lower_mix D H he L.modes (L.distinct D) hn hspan)
  refine ⟨mix g a,⟨mix_lives L.modes a,hspan,?_⟩,?_,hd⟩
  · intro t h ht b h'
    by_contra! he'
    have hu := mix_size ht b
    rw [Fintype.card_fin,← h',hd] at hu
    exact (target_width H (by omega) r).not_ge
      (hu.trans (Nat.mul_le_mul_right _ (by omega)))
  simp [mix,L.zero]

theorem hierarchy (k : ℕ) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Odd p →
      ∀ (E : Type*) [Field E] [Fintype E] [DecidableEq E], Fintype.card E = p^2 →
      ∀ (e : ℤ), PM e → ∀ r : ℕ, 1 ≤ r → r ≤ k →
      (∀ f : Option E → Fin r → ℂ, Admissible p e k f → target k r p ≤ (marks f).card) ∧
      (∃ f : Option E → Fin r → ℂ, Admissible p e k f ∧ f none = 0 ∧
        (marks f).card = target k r p) := by
  filter_upwards [Plenty.eventual k] with p H hp ho E _ _ _ hc e he r hr hk
  let : Fact p.Prime := ⟨hp⟩
  have D : OrderData E p := ⟨hc,hp.isPrimePow,ho⟩
  let : CharP E p := by rw [← D.char_eq hp (pow_one p).symm]; exact ringChar.charP E
  exact ⟨fun _ hf => lower D H he hf,example_word D H he hr hk⟩

end PaleyJoint
end

open PaleyJoint

theorem Conjectures.ArxivProblems.PaleyJointWeights : (by
  classical
  exact ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → Odd p →
    ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = p^2 →
    ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ r : ℕ, 1 ≤ r → r ≤ k →
    let C := fun x y : Option E =>
      x.elim (y.elim (0:ℤ) (fun _ => 1))
        (fun u => y.elim 1 (fun v => quadraticChar E (u-v)))
    let M := fun h : Option E → ℤ =>
      (∀ x, h x ≠ 0 → h x = 1 ∨ h x = -1) ∧
      (Finset.univ.filter fun x => h x ≠ 0).card = p+1 ∧
      ∀ x, ∑ y, C x y * h y = e * p * h x
    let W := fun f : Option E → Fin r → ℂ => (Finset.univ.filter fun x => f x ≠ 0).card
    let H := fun f : Option E → Fin r → ℂ =>
      (∀ j x, ∑ y, (C x y : ℂ) * f y j = (e:ℂ) * p * f x j) ∧
      Submodule.span ℂ (Set.range f) = ⊤ ∧
      ∀ t : ℕ, ∀ h : Fin t → Option E → ℤ, (∀ i, M (h i)) →
        ∀ a : Fin t → Fin r → ℂ, f = (fun x => ∑ i, (h i x:ℂ) • a i) → k ≤ t
    let m := k*(p+2-k) - (k-r)*(k-r+1)
    (∀ f, H f → m ≤ W f) ∧ (∃ f, H f ∧ f none = 0 ∧ W f = m)) := by
  classical
  intro k _
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hierarchy k)
  refine ⟨N,?_⟩
  intro p hp hp' ho E _ _ hE e he r hr hk C M W H m
  have hC : C = conf := by funext x y;cases x <;> cases y <;> rfl
  have hM : M = Mode p e (E := E) := by
    funext h
    apply propext
    dsimp only [M]
    have hw : (Finset.univ.filter fun x => h x ≠ 0) = PaleyModes.marks h := by ext; simp
    rw [hC,hw]
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.signed,h.size,h.law⟩⟩
  have hH : H = Admissible p e k (E := E) (r := r) := by
    dsimp only [H]
    rw [hC,hM]
    rfl
  have hW : W = fun f => (PaleyModes.marks f).card := by
    funext f
    apply congrArg Finset.card
    ext
    simp
  rw [hH,hW]
  exact hN p hp hp' ho E hE e he r hr hk
