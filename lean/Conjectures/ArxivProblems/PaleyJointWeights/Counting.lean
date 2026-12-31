import Mathlib
import Conjectures.ArxivProblems.PaleyJointWeights.Projective

/-!
# Joint generation and ordered incidences

This part keeps the projective eigenvector constraints separate from the
linear algebra and set counting responsible for the exact second term.
-/

/-!
# Common generators

The number of generators is measured before imposing any vanishing
condition on the output.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {ι : Type*} [Fintype ι] {k r : ℕ} {f : Option E → Fin r → ℂ}
    {g : ι → Option E → ℤ} {a : ι → Fin r → ℂ}

def Lives (p : ℕ) (e : ℤ) (f : Option E → Fin r → ℂ) :=
  ∀ j, Eigen p e (fun x => f x j)

def mix (g : ι → Option E → ℤ) (a : ι → Fin r → ℂ) (x : Option E) :=
  ∑ i, (g i x : ℂ) • a i

def Needs (p : ℕ) (e : ℤ) (k : ℕ) (f : Option E → Fin r → ℂ) :=
  ∀ t : ℕ, ∀ h : Fin t → Option E → ℤ, (∀ i, Mode p e (h i)) →
    ∀ b : Fin t → Fin r → ℂ, f = mix h b → k ≤ t

def Admissible (p : ℕ) (e : ℤ) (k : ℕ) (f : Option E → Fin r → ℂ) :=
  Lives p e f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧ Needs p e k f

def target (k r p : ℕ) := k*(p+2-k)-(k-r)*(k-r+1)

omit [Field E] [Fintype E] [DecidableEq E] in
lemma mix_entry (x : Option E) (j : Fin r) :
    mix g a x j = ∑ i, (g i x:ℂ) * a i j := by simp [mix]

lemma mix_lives (hm : ∀ i, Mode p e (g i)) (a : ι → Fin r → ℂ) :
    Lives p e (mix g a) := by
  intro j
  simp_rw [mix_entry]
  exact Law.total (a := fun i x => (g i x:ℂ)) (fun i _ => (hm i).eigen) (fun i => a i j)

lemma mix_size (hm : ∀ i, Mode p e (g i)) (a : ι → Fin r → ℂ) :
    (marks (mix g a)).card ≤ Fintype.card ι * (p+1) := by
  have he : marks (mix g a) ⊆ univ.biUnion (fun i => marks (g i)) := by
    intro x hx
    by_contra hn
    apply (marked _ _).mp hx
    refine sum_eq_zero fun i hi => ?_
    have hh : g i x = 0 := by
      by_contra h
      exact hn (mem_biUnion.mpr ⟨i,hi,(marked _ _).mpr h⟩)
    rw [hh,Int.cast_zero,zero_smul]
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  simp only [fun i => (hm i).size,sum_const,card_univ,smul_eq_mul,le_refl]

lemma enough {t : ℕ} (hg : ∀ i, Mode p e (g i)) (h : f = mix g a)
    (hn : Needs p e t f) : t ≤ Fintype.card ι := by
  let φ := (Fintype.equivFin ι).symm
  apply hn _ (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => a (φ i))
  rw [h]
  funext x
  exact (Equiv.sum_comp φ (fun i => (g i x:ℂ) • a i)).symm

omit [Field E] [Fintype E] [DecidableEq E] in
lemma alone (g : ι → Option E → ℤ) (a : ι → Fin r → ℂ) (i : ι) (x : Option E)
    (he : ∀ j, j ≠ i → g j x = 0) : mix g a x = (g i x:ℂ) • a i := by
  exact sum_eq_single i (by
    intro j _ hj
    rw [he j hj,Int.cast_zero,zero_smul]) (by simp)

lemma scale_pm {w : ℤ} (hw : PM w) (v : Fin r → ℂ) : (w:ℂ) • ((w:ℂ) • v) = v := by
  rw [smul_smul,← Int.cast_mul,hw.sq,Int.cast_one,one_smul]

end PaleyJoint
end

/-!
# Counting equal coefficients up to sign

For a spanning family one may select a basis. There is at most one
partner in this basis for each remaining vector.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {ι : Type*} [Fintype ι] {r : ℕ} {a : ι → Fin r → ℂ}

def Alike (x y : Fin r → ℂ) := x = y ∨ x = -y

lemma Alike.symm {x y : Fin r → ℂ} (h : Alike x y) : Alike y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (by rw [e,neg_neg]))

lemma Alike.trans {x y z : Fin r → ℂ} (h : Alike x y) (g : Alike y z) : Alike x z := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [Alike]

def twins (a : ι → Fin r → ℂ) : Finset (ι × ι) := by
  classical
  exact univ.offDiag.filter fun t => Alike (a t.1) (a t.2)

lemma twin {t : ι × ι} : t ∈ twins a ↔ t.1 ≠ t.2 ∧ Alike (a t.1) (a t.2) := by
  classical
  simp [twins]

lemma basis_part (ha : Submodule.span ℂ (Set.range a) = ⊤) :
    ∃ S : Finset ι, S.card = r ∧ ∀ i ∈ S, ∀ j ∈ S, Alike (a i) (a j) → i = j := by
  classical
  obtain ⟨κ,b,hb,he,hl⟩ := exists_linearIndependent' ℂ a
  let : Fintype κ := Fintype.ofInjective _ hb
  have hc := Module.finrank_eq_card_basis (Module.Basis.mk hl (he.trans ha).ge)
  rw [Module.finrank_pi,Fintype.card_fin] at hc
  refine ⟨univ.image b,by rw [card_image_of_injective _ hb,card_univ,hc],?_⟩
  intro i hi j hj hij
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  apply congrArg b
  rcases hij with h|h
  · exact hl.injective h
  exact hl.eq_of_smul_apply_eq_smul_apply 1 (-1) u v one_ne_zero
    (by simpa only [one_smul,neg_smul,Function.comp_apply] using h)

lemma twin_bound (ha : Submodule.span ℂ (Set.range a) = ⊤) :
    (twins a).card ≤ (Fintype.card ι-r)*(Fintype.card ι-r+1) := by
  classical
  obtain ⟨S,hs,hsep⟩ := basis_part ha
  let T := univ \ S
  have ht : T.card = Fintype.card ι-r := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hs]
  let U := (twins a).filter (fun t => t.2 ∈ S)
  have hm (t : ι × ι) (h : t ∈ U) : t.1 ∈ T := by
    obtain ⟨hu,hv⟩ := mem_filter.mp h
    obtain ⟨hne,he⟩ := twin.mp hu
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' => hne (hsep _ h' _ hv he)⟩
  have hi : Set.InjOn (fun t : ι × ι => t.1) (U : Set (ι × ι)) := by
    intro x hx y hy he
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    have h := (twin.mp hx₁).2.symm
    change x.1 = y.1 at he
    rw [he] at h
    exact Prod.ext he (hsep _ hx₂ _ hy₂ (h.trans (twin.mp hy₁).2))
  have hu : U.card ≤ T.card := card_le_card_of_injOn Prod.fst hm hi
  have hl : twins a ⊆ T.offDiag ∪ U ∪ U.image Prod.swap := by
    rintro ⟨i,j⟩ h
    by_cases hj : j ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hj⟩))
    by_cases hi : i ∈ S
    · obtain ⟨hne,he⟩ := twin.mp h
      exact mem_union_right _ (mem_image.mpr ⟨(j,i),
        mem_filter.mpr ⟨twin.mpr ⟨Ne.symm hne,he.symm⟩,hi⟩,rfl⟩)
    exact mem_union_left _ (mem_union_left _ (mem_offDiag.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ i,hi⟩,mem_sdiff.mpr ⟨mem_univ j,hj⟩,(twin.mp h).1⟩))
  refine (card_le_card hl).trans ((card_union_le _ _).trans ?_)
  have hm' : (U.image Prod.swap).card ≤ T.card := card_image_le.trans hu
  have he := card_union_le T.offDiag U
  rw [offDiag_card] at he
  rw [← ht,Nat.mul_succ]
  have hp : T.card ≤ T.card*T.card := by nlinarith
  omega

end PaleyJoint
end

/-!
# Pointwise charges and ordered incidences

Count both ordered pairs of distinct modes and a specified subset of
these pairs. The latter account for the extra saving at a cancellation.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {ι I : Type*} [Fintype ι] [Fintype I] {r : ℕ} {a : ι → Fin r → ℂ}
    {g : ι → I → ℤ} {x : I}

def hits (g : ι → I → ℤ) (x : I) := univ.filter fun i => g i x ≠ 0

omit [Fintype I] in
@[simp] lemma hit {i : ι} : i ∈ hits g x ↔ g i x ≠ 0 := by simp [hits]

lemma count_hits (g : ι → I → ℤ) :
    ∑ x, (hits g x).card = ∑ i, (marks (g i)).card := by
  classical
  simp only [hits,marks,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  by_cases he : g i x = 0 <;> simp [he]

variable [DecidableEq I] [DecidableEq ι]

lemma count_cross (g : ι → I → ℤ) (P : Finset (ι × ι)) (hp : ∀ t ∈ P, t.1 ≠ t.2) :
    ∑ x, (P ∩ (hits g x).offDiag).card =
      ∑ t ∈ P, (marks (g t.1) ∩ marks (g t.2)).card := by
  have he (x : I) : P ∩ (hits g x).offDiag =
      P.filter (fun t => g t.1 x ≠ 0 ∧ g t.2 x ≠ 0) := by
    ext t
    simp only [mem_inter,mem_offDiag,hit,mem_filter]
    exact and_congr_right fun ht => by simp [hp t ht]
  have hu (t : ι × ι) : marks (g t.1) ∩ marks (g t.2) =
      univ.filter (fun x => g t.1 x ≠ 0 ∧ g t.2 x ≠ 0) := by ext; simp
  simp_rw [he,hu,card_filter]
  rw [sum_comm]

lemma count_all (g : ι → I → ℤ) :
    ∑ x, (hits g x).offDiag.card =
      ∑ t ∈ (univ : Finset ι).offDiag, (marks (g t.1) ∩ marks (g t.2)).card := by
  rw [← count_cross g _ (fun _ ht => (mem_offDiag.mp ht).2.2)]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  ext t
  simp only [mem_inter,mem_offDiag,mem_univ,true_and]
  tauto

def charge (g : ι → I → ℤ) (S : Finset I) (P : Finset (ι × ι)) (x : I) : ℕ :=
  2*(if x ∈ S then 1 else 0) + (hits g x).offDiag.card + (P ∩ (hits g x).offDiag).card

lemma total_charge (g : ι → I → ℤ) (S : Finset I) (P : Finset (ι × ι))
    (hp : ∀ t ∈ P, t.1 ≠ t.2) :
    ∑ x, charge g S P x = 2*S.card +
      (∑ t ∈ (univ : Finset ι).offDiag, (marks (g t.1) ∩ marks (g t.2)).card) +
         ∑ t ∈ P, (marks (g t.1) ∩ marks (g t.2)).card := by
  simp only [charge,sum_add_distrib,← Finset.mul_sum,sum_boole,count_all,count_cross g P hp]
  simp

omit [Fintype I] [DecidableEq I] [Fintype ι] in
lemma together {T : Finset ι} {P : Finset (ι × ι)} (i j : ι) (ht : T = {i,j})
    (hp : (i,j) ∈ P) (hp' : (j,i) ∈ P) : (P ∩ T.offDiag).card = T.offDiag.card := by
  apply congrArg Finset.card
  apply inter_eq_right.mpr
  rintro ⟨s,t⟩ hm
  rw [ht,mem_offDiag] at hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with ⟨rfl|rfl,rfl|rfl,hne⟩ <;> tauto

omit [Fintype I] [DecidableEq I] [Fintype ι] in
lemma small_pairs {T : Finset ι} {P : Finset (ι × ι)} :
    (P ∩ T.offDiag).card ≤ T.offDiag.card := card_le_card inter_subset_right

end PaleyJoint
end

/-!
# Local loss at a mark

Three or more incident modes are already paid for by ordered pairs.
With exactly two modes a full cancellation requires equal coefficients
up to sign. The reverse estimate is tailored to double arrangements.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {ι : Type*} [Fintype ι] {k r : ℕ} {f : Option E → Fin r → ℂ}
    {g : ι → Option E → ℤ} {a : ι → Fin r → ℂ}

variable [DecidableEq ι] {x : Option E}

omit [Field E] [Fintype E] [DecidableEq E] [DecidableEq ι] in
lemma mix_hits (a : ι → Fin r → ℂ) (g : ι → Option E → ℤ) (x : Option E) :
    mix g a x = ∑ i ∈ hits g x, (g i x:ℂ) • a i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [hit,not_not] at hi
  rw [hi,Int.cast_zero,zero_smul]

omit [Field E] [Fintype E] [DecidableEq E] [DecidableEq ι] in
lemma double_cancel {u v : ℤ} {a b : Fin r → ℂ} (hu : PM u) (hv : PM v)
    (h : (u:ℂ) • a + (v:ℂ) • b = 0) : Alike a b := by
  rw [← scale_pm hu a,eq_neg_of_add_eq_zero_left h,smul_neg,smul_smul,← Int.cast_mul]
  rcases hu.mul hv with he|he <;> simp [Alike,he]

lemma lower_point (hm : ∀ i, Mode p e (g i)) (ha : ∀ i, a i ≠ 0) (x : Option E) :
    2*(hits g x).card ≤ charge g (marks (mix g a)) (twins a) x := by
  unfold charge
  rw [offDiag_card]
  by_cases h₂ : (hits g x).card < 3
  · by_cases h₁ : (hits g x).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h₁
      have he : x ∈ marks (mix g a) := by
        rw [marked,mix_hits,hi,sum_singleton]
        exact smul_ne_zero ((hm i).signed x (hit.mp (by rw [hi];simp))).cast_ne (ha i)
      rw [ite_eq_left he,h₁]
      omega
    by_cases h₀ : (hits g x).card = 0
    · omega
    have hh : (hits g x).card = 2 := by omega
    rw [hh]
    split
    · omega
    rename_i hn
    rw [marked,not_not] at hn
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hh
    rw [mix_hits,he,sum_pair hij] at hn
    have hc := double_cancel ((hm i).signed x (hit.mp (by rw [he];simp)))
      ((hm j).signed x (hit.mp (by rw [he];simp))) hn
    rw [together i j he (twin.mpr ⟨hij,hc⟩) (twin.mpr ⟨hij.symm,hc.symm⟩),offDiag_card,hh]
  have h₁ : 3 ≤ (hits g x).card := by omega
  have := Nat.mul_le_mul_right (hits g x).card h₁
  omega

omit [Field E] in
/-- The reverse inequality only needs a designated constant group and
opposite signs at every double hit. -/
lemma upper_point (C : Finset ι) (he : ∀ i ∈ C, ∀ j ∈ C, a i = a j)
    (x : Option E) (hn : (hits g x).card ≤ 2)
    (ho : ∀ i ∈ hits g x, ∀ j ∈ hits g x, i ≠ j → g i x = -g j x) :
    charge g (marks (mix g a)) C.offDiag x ≤ 2*(hits g x).card := by
  have hp := small_pairs (P := C.offDiag) (T := hits g x)
  unfold charge
  rw [offDiag_card] at hp ⊢
  by_cases h₀ : (hits g x).card = 0
  · have h : mix g a x = 0 := by rw [mix_hits,card_eq_zero.mp h₀,sum_empty]
    rw [ite_eq_right (show x ∉ marks (mix g a) by simp [h])]
    simp only [h₀] at *
    omega
  by_cases h₁ : (hits g x).card = 1
  · rw [h₁] at hp ⊢
    split <;> omega
  have h₂ : (hits g x).card = 2 := by omega
  rw [h₂] at hp ⊢
  split
  · rename_i hx
    by_cases ht : (C.offDiag ∩ (hits g x).offDiag).Nonempty
    · obtain ⟨⟨i,j⟩,h⟩ := ht
      obtain ⟨hc,hm⟩ := mem_inter.mp h
      obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp hm
      obtain ⟨hi',hj',_⟩ := mem_offDiag.mp hc
      have hv : hits g x = {i,j} := by
        symm
        exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
          (by rw [h₂,card_pair hij])
      apply False.elim
      apply (marked _ _).mp hx
      rw [mix_hits,hv,sum_pair hij,he i hi' j hj',ho i hi j hj hij,Int.cast_neg,neg_smul,
        neg_add_cancel]
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
  omega

end PaleyJoint
end
