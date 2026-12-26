import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecDifferent

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecDistinct
/-!
# Distinct-profile projections

This file treats scalar entry arrays abstractly, so the implications
also hold for every linear combination of direction evaluations.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Sizes (L M : Multiset ℕ) (h : ℕ) : Prop where
  left : ∀ p ∈ L, 0<p
  right : ∀ p ∈ M, 0<p
  distinct : L≠M
  ordered : L.card≤M.card
  lower : 2≤h
  upper : h<L.card

structure Relation (L M : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) : Prop where
  left : supported L h f
  right : supported M h g
  cross : Cross L M h f g

variable {L M : Multiset ℕ} {h : ℕ} {f g : ℕ → ℚ}

lemma Sizes.pos (s : Sizes L M h) : 0<h := lt_of_lt_of_le (by decide : 0<2) s.lower

lemma Sizes.posL (s : Sizes L M h) : 0<L.card := s.pos.trans s.upper

lemma Sizes.posM (s : Sizes L M h) : 0<M.card := s.posL.trans_le s.ordered

lemma DifferentData.sizes {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) : Sizes (profile A) (profile B) h :=
  ⟨e.positiveA,e.positiveB,e.distinct,by rw [profile_card,profile_card]; exact e.ordered,
    o.lower,by rw [profile_card]; exact o.upper⟩

lemma DifferentData.relation {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (z : ℕ → ℚ) :
    Relation (profile A) (profile B) h (entries z A U h) (entries z B V h) :=
  ⟨entries_support e.left (o.lowA z),entries_support e.right (o.lowB z),e.initial_cross o z⟩

lemma base_injective : Function.Injective base :=
  product_injective.comp (Multiset.map_injective Nat.cast_injective)

lemma unequal_monic {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) (ha : eval 0 P≠0)
    (ne : P≠Q) : C (eval 0 P)*Q - C (eval 0 Q)*P ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have he := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    hp.leadingCoeff,hq.leadingCoeff,mul_one,mul_one] at he
  rw [←he] at e
  exact ne (mul_left_cancel₀ (C_eq_zero.not.mpr ha) e.symm)

lemma cross_clear {P Q U V : Poly} (h : U.divX*Q.divX + P.divX*V.divX = 0) :
    (U-C (eval 0 U))*(Q-C (eval 0 Q)) + (P-C (eval 0 P))*(V-C (eval 0 V))=0 := by
  rw [←undiv,←undiv,←undiv,←undiv]
  linear_combination X^2*h

lemma cross_split {P Q U V : Poly} (h : U.divX*Q.divX + P.divX*V.divX = 0)
    (cancel : U*Q+P*V=0) :
    (C (eval 0 P)*Q-C (eval 0 Q)*P)*(C (eval 0 P)*U-C (eval 0 U)*P)=0 := by
  have hz : C (eval 0 U)*C (eval 0 Q)+C (eval 0 P)*C (eval 0 V)=0 := by
    rw [←map_mul,←map_mul,←map_add,←eval_mul,←eval_mul,←eval_add,cancel,eval_zero,map_zero]
  linear_combination C (eval 0 P)*P*(cross_clear h-cancel-hz) +
    C (eval 0 P)^2*cancel + P^2*hz

lemma kernel_append (M : Multiset ℕ) {p : ℕ} (hk : h≤L.count p) :
    kernel (L+M) h p = kernel L h p * base M := by
  apply kernel_top (by rw [Multiset.count_add]; omega)
  rw [←mul_assoc,kernel_clear _ _ _ hk,base_add]

lemma column_append (M : Multiset ℕ) (hf : supported L h f) (hp : 0<h) :
    column (L+M) h f = column L h f * base M := by
  rw [column,column,Finset.sum_mul]
  have sub : L.toFinset ⊆ (L+M).toFinset := by
    rw [Multiset.toFinset_add]; exact Finset.subset_union_left
  rw [←Finset.sum_subset sub (f:=fun p => C (f p)*kernel (L+M) h p)
    (by
      intro p _ hn
      have hz := hf p (by rw [Multiset.count_eq_zero.mpr (by simpa using hn)]; exact hp)
      rw [hz,map_zero,zero_mul])]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) h with lt|ge
  · simp [hf p lt]
  · rw [kernel_append M ge,mul_assoc]

lemma column_add (L : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) :
    column L h (f+g)=column L h f+column L h g := by
  simp only [column,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

lemma Relation.support (r : Relation L M h f g) : supported (L+M) h (f+g) := by
  intro p lt
  rw [Multiset.count_add] at lt
  rw [Pi.add_apply,r.left p (by omega),r.right p (by omega),zero_add]

lemma Relation.combined (r : Relation L M h f g) (hp : 0<h) :
    column (L+M) h (f+g) = column L h f * base M + base L * column M h g := by
  rw [column_add,column_append M r.left hp,add_comm L M,column_append L r.right hp,mul_comm (base L)]

lemma Relation.left_zero (s : Sizes L M h) (r : Relation L M h f g)
    (hz : (column L h f).divX=0) : f=0 ∧ g=0 := by
  have he := r.cross
  rw [Cross,hz,zero_mul,zero_add] at he
  have hv := (mul_eq_zero.mp he).resolve_left (base_trim_ne s.posL)
  exact ⟨funext (column_injective r.left (Or.inl ⟨s.lower,s.upper⟩) hz),
    funext (column_injective r.right (Or.inl ⟨s.lower,s.upper.trans_le s.ordered⟩) hv)⟩

theorem Relation.separate (s : Sizes L M h) (r : Relation L M h f g)
    (hz : f+g=0) : f=0 ∧ g=0 := by
  have hc := r.combined s.pos
  rw [hz,show column (L+M) h 0=0 by simp [column]] at hc
  have e := cross_split r.cross hc.symm
  have hp := base_at_zero s.left
  have ne := unequal_monic (base_monic L) (base_monic M) hp (base_injective.ne s.distinct)
  apply Relation.left_zero s r
  by_contra bad
  exact mul_ne_zero ne
    (no_constant_factor hp bad (column_strict s.posL s.pos r.left)) e

theorem Relation.combined_bound (s : Sizes L M h) (r : Relation L M h f g) :
    (column (L+M) h (f+g)).natDegree ≤ M.card := by
  let P := base L
  let Q := base M
  let U := column L h f
  let V := column M h g
  have hd : U.natDegree ≤ M.card :=
    (natDegree_column _ _ _ r.left).trans ((Nat.sub_le _ _).trans s.ordered)
  have he : V.natDegree ≤ M.card := (natDegree_column _ _ _ r.right).trans (Nat.sub_le _ _)
  have eq : column (L+M) h (f+g)=C (eval 0 Q)*U+C (eval 0 U)*Q+
      (C (eval 0 V)*P+C (eval 0 P)*V) - C (eval 0 U*eval 0 Q+eval 0 P*eval 0 V) := by
    rw [r.combined s.pos,map_add,map_mul,map_mul]
    change U*Q+P*V=_
    linear_combination cross_clear (show U.divX*Q.divX+P.divX*V.divX=0 from r.cross)
  rw [eq]
  apply sub_degree _ (by rw [natDegree_C]; exact Nat.zero_le _)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hd)
      ((natDegree_C_mul_le _ _).trans (base_degree M).le))
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ((base_degree L).le.trans s.ordered))
      ((natDegree_C_mul_le _ _).trans he))

theorem Relation.moments (s : Sizes L M h) (r : Relation L M h f g) :
    ∀ i, i<L.card-h → atInfinity (L+M) (f+g) i = 0 := by
  apply moments_at_infinity s.pos r.support
  rw [Multiset.card_add]
  have := r.combined_bound s
  have := s.upper
  omega

end D7.RowRec
end

-- Original module D7.RowRecResidual
/-!
# The common divisor in the second budget

The divisor retains all copies of inactive sizes and all but h copies
of each active size. Its degree and divisibility are proved from the
actual size multiset, independently of cancellations between columns.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def residual (M : Multiset ℕ) (h : ℕ) (S : Finset ℕ) : Poly :=
  ∏ p ∈ M.toFinset, lin p^(M.count p - if p∈S then h else 0)

variable {L M : Multiset ℕ} {h : ℕ} {S : Finset ℕ} {f g : ℕ → ℚ}

lemma residual_factor (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p) :
    residual M h S * (∏ p ∈ S, lin p^h) = base M := by
  have eq : ∏ p ∈ S, lin p^h =
      ∏ p ∈ M.toFinset, lin p^(if p∈S then h else 0) := by
    have he : S = M.toFinset.filter (fun p => p∈S) :=
      (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)).symm
    conv_lhs => rw [he,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split <;> simp
  rw [residual,eq,←Finset.prod_mul_distrib,base_product]
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_add,Nat.sub_add_cancel]
  split
  · exact cost p ‹_›
  · exact Nat.zero_le _

lemma residual_monic (M : Multiset ℕ) (h : ℕ) (S : Finset ℕ) : (residual M h S).Monic :=
  monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)

lemma residual_degree (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p) :
    (residual M h S).natDegree + h*S.card=M.card := by
  have hm : (∏ p ∈ S, lin p^h).Monic :=
    monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)
  have e := congrArg natDegree (residual_factor sub cost)
  rw [(residual_monic _ _ _).natDegree_mul hm,base_degree,
    natDegree_prod_of_monic S (fun p => lin p^h) (fun p _ => (monic_X_add_C (p:ℚ)).pow _)] at e
  simpa only [lin,natDegree_pow,natDegree_X_add_C,mul_one,Finset.sum_const,smul_eq_mul,
    mul_comm] using e

lemma residual_divides (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p)
    (g : ℕ → ℚ) (zero : ∀ p, p∉S → g p=0) : residual M h S ∣ column M h g := by
  apply Finset.dvd_sum
  intro p _
  by_cases hp : p∈S
  · apply dvd_mul_of_dvd_right
    refine ⟨∏ q ∈ S.erase p, lin q^h,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero h (show lin p≠0 from X_add_C_ne_zero _))
    rw [kernel_clear _ _ _ (cost p hp),mul_left_comm,Finset.mul_prod_erase S (fun p => lin p^h) hp,
      residual_factor sub cost]
  · simp [zero p hp]

lemma trim_bound (L : Multiset ℕ) : (base L).divX.natDegree ≤ L.card-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (by rw [base_degree]; omega)

lemma trim_top (hl : 0<L.card) : (base L).divX.coeff (L.card-1)=1 := by
  rw [coeff_divX,Nat.sub_add_cancel hl]
  have h := (base_monic L).coeff_natDegree
  rwa [base_degree] at h

lemma trim_monic (hl : 0<L.card) : (base L).divX.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (trim_bound L) (trim_top hl)

lemma trim_degree (hl : 0<L.card) : (base L).divX.natDegree=L.card-1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (trim_bound L) (by rw [trim_top hl]; exact one_ne_zero)

lemma Relation.trim_strict (s : Sizes L M h) (r : Relation L M h f g) :
    (column L h f).divX.natDegree < (base L).divX.natDegree := by
  rw [trim_degree s.posL]
  have := s.lower
  have := s.upper
  exact natDegree_divX_le.trans_lt ((natDegree_column _ _ _ r.left).trans_lt (by omega))

def offset (L : Multiset ℕ) (h : ℕ) (f : ℕ → ℚ) :=
  eval 0 (column L h f) / eval 0 (base L)

lemma Relation.cleared (s : Sizes L M h) (r : Relation L M h f g) :
    (column L h f).divX*(base M-C (eval 0 (base M))) =
      (base L).divX*(C (eval 0 (base M)*offset M h g)-column M h g) := by
  rw [offset,mul_div_cancel₀ _ (base_at_zero s.right),←undiv]
  have he := r.cross
  rw [Cross] at he
  linear_combination X*he - (base L).divX*undiv (column M h g)

end D7.RowRec
end

-- Original module D7.RowRecSpace
/-!
# The space of projected comparisons

Each rational direction yields a pair of arrays. Their span is taken
before any support or degree count. In particular a zero numerator in
one projection never removes the corresponding size from the budget.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

abbrev Vector := ℕ → ℚ
abbrev Directions := Vector → Vector

def moving (L : Multiset ℕ) (F : Directions) :=
  L.toFinset.filter fun p => ∃ z, F z p ≠ 0

def projections (F G : Directions) : Submodule ℚ (Vector × Vector) :=
  Submodule.span ℚ (Set.range fun z => (F z,G z))

def rho (F G : Directions) := Module.finrank ℚ (projections F G)

structure Family (L M : Multiset ℕ) (h : ℕ) (F G : Directions) : Prop where
  sizes : Sizes L M h
  valid : ∀ z, Relation L M h (F z) (G z)
  nonzero : ∃ z p, F z p≠0 ∨ G z p≠0

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

lemma moving_mem {p : ℕ} : p∈moving L F ↔ p∈L ∧ ∃ z, F z p≠0 := by
  simp [moving]

lemma moving_sub (L : Multiset ℕ) (F : Directions) : moving L F ⊆ L.toFinset :=
  Finset.filter_subset _ _

lemma moving_cost {p : ℕ} (hg : ∀ z, supported M h (G z)) (hp : p ∈ moving M G) :
    h≤M.count p := by
  obtain ⟨_,z,ne⟩ := moving_mem.mp hp
  exact le_of_not_gt (fun lt => ne (hg z _ lt))

lemma column_smul (L : Multiset ℕ) (h : ℕ) (a : ℚ) (f : Vector) :
    column L h (a • f) = C a * column L h f := column_scalar L h f a

lemma relation_zero (L M : Multiset ℕ) (h : ℕ) : Relation L M h 0 0 :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,by simp [Cross,column]⟩

lemma relation_add {f g f' g' : Vector} (a : Relation L M h f g) (b : Relation L M h f' g') :
    Relation L M h (f+f') (g+g') := by
  refine ⟨fun p hp => by rw [Pi.add_apply,a.left p hp,b.left p hp,zero_add],
    fun p hp => by rw [Pi.add_apply,a.right p hp,b.right p hp,zero_add],?_⟩
  rw [Cross,column_add,column_add,divX_add,divX_add]
  have h₁ := a.cross
  have h₂ := b.cross
  unfold Cross at h₁ h₂
  linear_combination h₁+h₂

lemma relation_smul {f g : Vector} (r : Relation L M h f g) (a : ℚ) :
    Relation L M h (a • f) (a • g) := by
  refine ⟨fun p hp => by rw [Pi.smul_apply,r.left p hp,smul_zero],
    fun p hp => by rw [Pi.smul_apply,r.right p hp,smul_zero],?_⟩
  rw [Cross,column_smul,column_smul,divX_C_mul,divX_C_mul]
  have he := r.cross
  unfold Cross at he
  linear_combination C a*he

lemma Family.projected (e : Family L M h F G) (w : projections F G) :
    Relation L M h w.val.1 w.val.2 := by
  apply Submodule.span_induction (R:=ℚ) (p:=fun v _ => Relation L M h v.1 v.2)
    _ _ _ _ w.property
  · rintro _ ⟨z,rfl⟩
    exact e.valid z
  · exact relation_zero L M h
  · exact fun _ _ _ _ a b => relation_add a b
  · exact fun a _ _ r => relation_smul r a

lemma Family.projected_support (e : Family L M h F G) (w : projections F G) (p : ℕ) :
    (p∉moving L F → w.val.1 p=0) ∧
    (p∉moving M G → w.val.2 p=0) ∧
    (p∉moving (L+M) (F+G) → (w.val.1+w.val.2) p=0) := by
  apply Submodule.span_induction (R:=ℚ)
    (p:=fun v _ => (p∉moving L F → v.1 p=0) ∧ (p∉moving M G → v.2 p=0) ∧
      (p∉moving (L+M) (F+G) → (v.1+v.2) p=0)) _ _ _ _ w.property
  · rintro _ ⟨z,rfl⟩
    have zero {K : Multiset ℕ} {H : Directions} (r : supported K h (H z))
        (hn : p∉moving K H) : H z p=0 := by
      by_contra ne
      have hp : h≤K.count p := le_of_not_gt fun h => ne (r p h)
      exact hn (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hp),z,ne⟩)
    exact ⟨zero (e.valid z).left,zero (e.valid z).right,zero (H:=F+G) (e.valid z).support⟩
  · simp
  · rintro x y _ _ ⟨x₁,x₂,x₃⟩ ⟨y₁,y₂,y₃⟩
    refine ⟨fun h => by simp [x₁ h,y₁ h],fun h => by simp [x₂ h,y₂ h],?_⟩
    intro hn
    have a := x₃ hn
    have b := y₃ hn
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] at a b ⊢
    linear_combination a+b
  · rintro a x _ ⟨x₁,x₂,x₃⟩
    refine ⟨fun h => by simp [x₁ h],fun h => by simp [x₂ h],?_⟩
    intro hn
    rw [Prod.smul_fst,Prod.smul_snd,←smul_add,Pi.smul_apply,x₃ hn,smul_zero]

def differences (A U : Side) (h : ℕ) : Directions := fun z => entries z A U h

theorem DifferentData.family {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) :
    Family (profile A) (profile B) h (differences A U h) (differences B V h) := by
  refine ⟨e.sizes o,e.relation o,?_⟩
  obtain ⟨z,p,hp⟩ := o.seen
  exact ⟨z,p,hp.imp (mul_ne_zero (scalar_ne (e.sizes o).pos)) (mul_ne_zero (scalar_ne (e.sizes o).pos))⟩

end D7.RowRec
end

-- Original module D7.RowRecBudget
/-!
# Both dimension budgets on actual direction arrays

The combined coordinates give one injective map. The trimmed numerator
gives a second one. Their injectivity is a consequence of the unequal
profiles and the first-order comparison, not a rank hypothesis.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def combinedMap (S : Finset ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] (Fin S.card → ℚ) where
  toFun w := fun i => (w.val.1+w.val.2) (S.equivFin.symm i).val
  map_add' := by
    intro v w
    funext i
    simp
    ring
  map_smul' := by
    intro a v
    funext i
    simp [mul_add]

def numeratorMap (L : Multiset ℕ) (h : ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] Poly where
  toFun w := (column L h w.val.1).divX
  map_add' := by intros; simp [column_add,divX_add]
  map_smul' := by intros; simp [column_smul,divX_C_mul,smul_eq_C_mul]

def offsetMap (M : Multiset ℕ) (h : ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] ℚ where
  toFun w := offset M h w.val.2
  map_add' := by intros; simp [offset,column_add,add_div]
  map_smul' := by intros; simp [offset,column_smul,eval_mul,mul_div_assoc]

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

lemma Family.injective_combined (e : Family L M h F G) :
    Function.Injective (combinedMap (moving (L+M) (F+G)) F G) := by
  let S := moving (L+M) (F+G)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have hz : w.val.1+w.val.2=0 := by
    funext p
    by_cases hp : p ∈ S
    · obtain ⟨i,hi⟩ := S.equivFin.symm.surjective ⟨p,hp⟩
      have he := congrFun hw i
      change (w.val.1+w.val.2) (S.equivFin.symm i).val=0 at he
      rw [hi] at he
      exact he
    · exact (e.projected_support w p).2.2 hp
  obtain ⟨hf,hg⟩ := Relation.separate e.sizes (e.projected w) hz
  exact Subtype.ext (Prod.ext hf hg)

lemma Family.injective_numerator (e : Family L M h F G) :
    Function.Injective (numeratorMap L h F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  obtain ⟨hf,hg⟩ := Relation.left_zero e.sizes (e.projected w) hw
  exact Subtype.ext (Prod.ext hf hg)

lemma Family.rank_pos (e : Family L M h F G) : 0<rho F G := by
  let _ := Module.Finite.of_injective _ e.injective_combined
  apply Module.finrank_pos_iff.mpr
  obtain ⟨z,p,hp⟩ := e.nonzero
  let w : projections F G := ⟨(F z,G z),Submodule.subset_span ⟨z,rfl⟩⟩
  refine ⟨w,0,?_⟩
  intro he
  have hz : (F z,G z)=(0,0) := congrArg Subtype.val he
  simp at hz
  exact hp.elim (fun hn => hn (congrFun hz.1 p)) (fun hn => hn (congrFun hz.2 p))

lemma Family.sum_on_support (e : Family L M h F G) (w : projections F G) (i : ℕ)
    (hi : i<L.card-h) :
    ∑ p ∈ moving (L+M) (F+G), (p:ℚ)^i * (w.val.1+w.val.2) p=0 := by
  rw [←Relation.moments e.sizes (e.projected w) i hi]
  apply Finset.sum_subset (moving_sub _ _)
  intro p _ hp
  rw [(e.projected_support w p).2.2 hp,mul_zero]

theorem Family.position_budget (e : Family L M h F G) :
    L.card-h+rho F G ≤ (moving (L+M) (F+G)).card := by
  let S := moving (L+M) (F+G)
  let x : Fin S.card → ℚ := fun i => ((S.equivFin.symm i).val:ℚ)
  have inj : Function.Injective x :=
    Nat.cast_injective.comp (Subtype.val_injective.comp S.equivFin.symm.injective)
  apply D7.Rank.positions x inj (combinedMap S F G) e.injective_combined _ e.rank_pos
  intro w i hi
  rw [←e.sum_on_support w i hi,←Finset.sum_attach S]
  exact S.equivFin.symm.sum_comp (fun p : S => (p.val:ℚ)^i*(w.val.1+w.val.2) p.val)

theorem Family.degree_budget (e : Family L M h F G) :
    M.card-h*(moving M G).card+rho F G ≤ L.card := by
  let S := moving M G
  have sub := moving_sub M G
  have cost : ∀ p ∈ S, h≤M.count p := fun _ hp =>
    moving_cost (fun z => (e.valid z).right) hp
  have hQ : residual M h S ∣ base M := ⟨_,(residual_factor sub cost).symm⟩
  have result := D7.Rank.degree_budget (trim_monic e.sizes.posL) (residual_monic M h S).ne_zero
    (base_at_zero e.sizes.right) hQ (numeratorMap L h F G) (offsetMap M h F G)
    (fun w => column M h w.val.2) e.injective_numerator
    (fun w => Relation.trim_strict e.sizes (e.projected w))
    (fun w => residual_divides sub cost _ (fun p => (e.projected_support w p).2.1))
    (fun w => Relation.cleared e.sizes (e.projected w)) e.rank_pos
  rw [trim_degree e.sizes.posL,Nat.sub_add_cancel e.sizes.posL] at result
  have hd := residual_degree sub cost
  change (residual M h S).natDegree + h*S.card=M.card at hd
  change M.card-h*S.card+Module.finrank ℚ (projections F G) ≤ L.card
  omega

theorem DifferentData.budgets {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) :
    let F := differences A U h
    let G := differences B V h
    0<rho F G ∧
    A.card-h+rho F G ≤ (moving (profile A+profile B) (F+G)).card ∧
    B.card-h*(moving (profile B) G).card+rho F G ≤ A.card := by
  have w := e.family o
  simpa only [profile_card] using And.intro w.rank_pos (And.intro w.position_budget w.degree_budget)

end D7.RowRec
end

-- Original module D7.RowRecInverse
/-!
# Nonvanishing of reciprocal moments at the minimal support size

Subtract x times a moment from its predecessor. This removes x and
lowers the number of required polynomial moments by one. With positive
sizes the resulting recursion controls the sign at every inverse power.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def inverseMoment (S : Finset ℕ) (f : Vector) (k : ℕ) :=
  ∑ p ∈ S, f p/(p:ℚ)^k

def removePoint (x : ℕ) (f : Vector) (p : ℕ) := ((p:ℚ)-x)*f p

lemma remove_inverse {S : Finset ℕ} {x : ℕ} (hx : x∉S) (f : Vector)
    (pos : ∀ p ∈ insert x S, 0<p) (k : ℕ) :
    inverseMoment S (removePoint x f) (k+1) =
      inverseMoment (insert x S) f k - (x:ℚ)*inverseMoment (insert x S) f (k+1) := by
  have eq : inverseMoment (insert x S) (removePoint x f) (k+1) =
      inverseMoment S (removePoint x f) (k+1) := by
    rw [inverseMoment,Finset.sum_insert hx,removePoint,sub_self,zero_mul,zero_div,zero_add]
    rfl
  rw [←eq,inverseMoment,inverseMoment,inverseMoment,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr (pos p hp).ne'
  rw [removePoint,pow_succ]
  field_simp

lemma remove_polynomial {S : Finset ℕ} {x : ℕ} (hx : x∉S) (f : Vector) (k : ℕ) :
    ∑ p ∈ S, (p:ℚ)^k*removePoint x f p =
      (∑ p ∈ insert x S, (p:ℚ)^(k+1)*f p) -
        (x:ℚ)*∑ p ∈ insert x S, (p:ℚ)^k*f p := by
  rw [Finset.sum_insert hx,Finset.sum_insert hx,mul_add,add_sub_add_comm,
    pow_succ,show (x:ℚ)^k*x*f x-x*(x^k*f x)=0 by ring,zero_add,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [removePoint,pow_succ]
  ring

theorem inverse_sign (S : Finset ℕ) (f : Vector) (ne : S.Nonempty)
    (pos : ∀ p ∈ S, 0<p) (nz : ∀ p ∈ S, f p≠0)
    (mom : ∀ i, i+1<S.card → ∑ p ∈ S, (p:ℚ)^i*f p=0) :
    ∃ a : ℚ, ∀ k : ℕ, 0<k → 0<a*inverseMoment S f k := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp at ne
  | @insert x S hx ih =>
    have px : 0<(x:ℚ) := Nat.cast_pos.mpr (pos x (Finset.mem_insert_self _ _))
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨f x,fun k _ => ?_⟩
      have h := nz x (Finset.mem_insert_self _ _)
      rw [inverseMoment,show insert x (∅ : Finset ℕ)={x} by rfl,Finset.sum_singleton,←mul_div_assoc,←sq]
      exact div_pos (sq_pos_of_ne_zero h) (pow_pos px k)
    have hcard := Finset.card_pos.mpr hs
    have hc := Finset.card_insert_of_notMem hx
    have positive : ∀ p ∈ S, 0<p := fun p hp => pos p (Finset.mem_insert_of_mem hp)
    have active' : ∀ p ∈ S, removePoint x f p ≠ 0 := by
      intro p hp
      have hne : p≠x := fun e => hx (e ▸ hp)
      exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
        (nz p (Finset.mem_insert_of_mem hp))
    have lower (i : ℕ) (hi : i+1<S.card) :
        ∑ p ∈ S, (p:ℚ)^i*removePoint x f p=0 := by
      rw [remove_polynomial hx,mom (i+1) (by omega),mom i (by omega),mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih (removePoint x f) hs positive active' lower
    have hzero : inverseMoment (insert x S) f 0=0 := by
      simpa [inverseMoment] using mom 0 (by omega)
    refine ⟨-a,?_⟩
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ihk =>
      intro _
      have le : 0≤ -a*inverseMoment (insert x S) f k := by
        rcases eq_zero_or_pos k with rfl|hk
        · simp [hzero]
        · exact (ihk hk).le
      have step := ha (k+1) (by omega)
      rw [remove_inverse hx f pos] at step
      apply pos_of_mul_pos_right _ px.le
      linear_combination le+step

theorem inverse_nonzero (L : Multiset ℕ) (f : Vector) (ne : (active L f).Nonempty)
    (pos : ∀ p ∈ L, 0<p)
    (mom : ∀ i, i+1<(active L f).card → atInfinity L f i=0) (k : ℕ) (hk : 0<k) :
    fractions L k f 0 ≠ 0 := by
  obtain ⟨a,ha⟩ := inverse_sign (active L f) f ne
    (fun p hp => pos _ (active_mem.mp hp).1) (fun _ hp => (active_mem.mp hp).2)
    (fun i hi => (active_sum L f i).trans (mom i hi))
  have he : fractions L k f 0 = inverseMoment (active L f) f k := by
    rw [fractions_active]
    simp [inverseMoment]
  rw [he]
  exact right_ne_zero_of_mul (ha k hk).ne'

end D7.RowRec
end

-- Original module D7.RowRecMinimal
/-!
# The minimal-support obstruction for different profiles

At a size used more than h times on both sides the normalized combined
constant must vanish, contradicting the inverse-moment sign lemma.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {f g : Vector} {F G : Directions}

lemma extra_zero (hp : h<L.count p) (f : Vector) :
    eval (-(p:ℚ)) (column L h f)=0 := by
  have hm := Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le h) hp)
  rw [read_root h f hm,kernel,eval_mul,eval_pow,lin_zero,zero_pow (Nat.sub_pos_of_lt hp).ne',
    zero_mul,mul_zero]

lemma extra_base (hp : h<L.count p) : eval (-(p:ℚ)) (base L)=0 :=
  at_root ((dvd_pow_self _ (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le h) hp))).trans factor_dvd)

lemma Relation.extra_value (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h<L.count p) (hq : h<M.count p) :
    eval 0 (column (L+M) h (f+g))=0 := by
  have h₀ := congrArg (eval (-(p:ℚ))) (cross_clear r.cross)
  rw [r.combined s.pos,eval_add,eval_mul,eval_mul]
  simp only [eval_add,eval_sub,eval_mul,eval_C,extra_zero hp,extra_zero hq,
    extra_base hp,extra_base hq,zero_sub,neg_mul_neg] at h₀
  exact h₀

lemma Relation.extra_fraction (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h<L.count p) (hq : h<M.count p) : fractions (L+M) h (f+g) 0=0 := by
  have pos : ∀ q ∈ L+M, 0<q := by
    intro q hm
    exact (Multiset.mem_add.mp hm).elim (s.left q) (s.right q)
  have reg : regular (L+M) 0 := fun q hm => by rw [zero_add]; exact (Nat.cast_pos.mpr (pos q hm)).ne'
  have he := r.extra_value s hp hq
  rw [column_eval _ _ _ r.support _ reg] at he
  exact (mul_eq_zero.mp he).resolve_left (base_at_zero pos)

lemma Family.active_direction (e : Family L M h F G) :
    ∃ z, (active (L+M) (F z+G z)).Nonempty := by
  obtain ⟨z,p,hp⟩ := e.nonzero
  refine ⟨z,?_⟩
  by_contra empty
  have zero : F z+G z=0 := by
    funext q
    by_contra hn
    have hm : h≤(L+M).count q := le_of_not_gt fun lt => hn ((e.valid z).support q lt)
    exact empty ⟨q,active_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hm),hn⟩⟩
  obtain ⟨hf,hg⟩ := Relation.separate e.sizes (e.valid z) zero
  exact hp.elim (fun ne => ne (congrFun hf p)) (fun ne => ne (congrFun hg p))

lemma active_le_moving (K : Multiset ℕ) (F G : Directions) (z : Vector) :
    (active K (F z+G z)).card ≤ (moving K (F+G)).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hn⟩ := active_mem.mp hp
  exact moving_mem.mpr ⟨hm,z,hn⟩

theorem Family.no_extra (e : Family L M h F G)
    (count : (moving (L+M) (F+G)).card ≤ L.card-h+1)
    (p : ℕ) : L.count p ≤ h ∨ M.count p ≤ h := by
  by_contra! high
  obtain ⟨z,hz⟩ := e.active_direction
  have pos : ∀ q ∈ L+M, 0<q :=
    fun q hm => (Multiset.mem_add.mp hm).elim (e.sizes.left q) (e.sizes.right q)
  have small := (active_le_moving (L+M) F G z).trans count
  have mom := Relation.moments e.sizes (e.valid z)
  exact inverse_nonzero (L+M) (F z+G z) hz pos
    (fun i hi => mom i (by omega)) h e.sizes.pos ((e.valid z).extra_fraction e.sizes high.1 high.2)

theorem DifferentData.no_extra {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h)
    (count : (moving (profile A+profile B) (differences A U h+differences B V h)).card =
      A.card-h+1) (p : ℕ) : (group A p).card ≤ h ∨ (group B p).card ≤ h := by
  rw [group_card,group_card]
  exact (e.family o).no_extra (by rw [count,profile_card]) p

end D7.RowRec
end

-- Original module D7.RowRecSpan
/-!
# The rank is the dimension of the span of the combined functions

Here functions of z are kept as functions, so the statement includes
arbitrary linear projections. The left inverse of the restriction to
occupied positions realizes every individual coordinate in that span.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def point (F G : Directions) (z : Vector) : projections F G :=
  ⟨(F z,G z),Submodule.subset_span ⟨z,rfl⟩⟩

def realize (F G : Directions) :
    Module.Dual ℚ (projections F G) →ₗ[ℚ] (Vector → ℚ) where
  toFun φ := fun z => φ (point F G z)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coordLeft (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) where
  toFun w := w.val.1 p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coordRight (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) where
  toFun w := w.val.2 p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def vectorSpan (F : Directions) :=
  Submodule.span ℚ (Set.range (fun p => fun z => F z p))

lemma realize_inj (F G : Directions) : Function.Injective (realize F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro φ hφ
  apply LinearMap.ext
  intro w
  change φ w=0
  obtain ⟨v,hv⟩ := w
  apply Submodule.span_induction (R:=ℚ) (p:=fun v h => φ ⟨v,h⟩=0) _ _ _ _ hv
  · rintro _ ⟨z,rfl⟩
    exact congrFun hφ z
  · exact map_zero φ
  · intro x y hx hy a b
    exact (map_add φ (⟨x,hx⟩ : projections F G) ⟨y,hy⟩).trans
      (by rw [a,b,zero_add])
  · intro a x hx hh
    exact (map_smul φ a (⟨x,hx⟩ : projections F G)).trans (by rw [hh,smul_zero])

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

theorem Family.range_eq (e : Family L M h F G) :
    LinearMap.range (realize F G) = vectorSpan (F+G) := by
  apply le_antisymm
  · rintro _ ⟨φ,rfl⟩
    let S := moving (L+M) (F+G)
    let E := combinedMap S F G
    obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective E
      (LinearMap.ker_eq_bot.mpr e.injective_combined)
    let b := Pi.basisFun ℚ (Fin S.card)
    have he : realize F G φ =
        ∑ i, φ (D (b i)) • (fun z => (F+G) z (S.equivFin.symm i).val) := by
      funext z
      have he := congrArg (fun w => φ (D w)) (b.sum_repr (E (point F G z)))
      have hid : D (E (point F G z))=point F G z :=
        DFunLike.congr_fun hD (point F G z)
      rw [hid] at he
      simp only [map_sum,map_smul,Pi.basisFun_repr,b] at he
      rw [Finset.sum_apply]
      change φ (point F G z) = _
      rw [←he]
      apply Finset.sum_congr rfl
      intro i _
      change (F+G) z (S.equivFin.symm i).val * φ (D (b i)) = _
      exact mul_comm _ _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(S.equivFin.symm i).val,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact ⟨coordLeft F G p+coordRight F G p,rfl⟩

theorem Family.span_entries (e : Family L M h F G) (p : ℕ) :
    (fun z => F z p) ∈ vectorSpan (F+G) ∧ (fun z => G z p) ∈ vectorSpan (F+G) := by
  rw [←e.range_eq]
  exact ⟨⟨coordLeft F G p,rfl⟩,⟨coordRight F G p,rfl⟩⟩

theorem Family.rank_eq (e : Family L M h F G) :
    Module.finrank ℚ (vectorSpan (F+G))=rho F G := by
  rw [←e.range_eq,LinearMap.finrank_range_of_inj (realize_inj F G),Subspace.dual_finrank_eq]
  rfl

lemma Family.rank_one_at (e : Family L M h F G) (one : rho F G=1) {p : ℕ}
    (hp : p∈moving (L+M) (F+G)) {z : Vector} (hz : (F+G) z p=0) :
    F z=0 ∧ G z=0 := by
  let _ := Module.Finite.of_injective _ e.injective_combined
  let φ := coordLeft F G p+coordRight F G p
  have inj : Function.Injective φ := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (one.trans (Module.finrank_self ℚ).symm)).mpr
    obtain ⟨_,w,hw⟩ := moving_mem.mp hp
    have hn : φ (point F G w)≠0 := hw
    intro a
    exact ⟨(a / φ (point F G w)) • point F G w, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]⟩
  have he : point F G z=0 := inj (show φ (point F G z)=φ 0 by rw [map_zero]; exact hz)
  exact Prod.mk.inj (show (F z,G z)=(0,0) from congrArg Subtype.val he)

lemma Family.one_active (e : Family L M h F G) {p : ℕ}
    (single : moving L F={p}) : rho F G=1 := by
  have inj : Function.Injective (coordLeft F G p) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hz : w.val.1=0 := by
      funext q
      by_cases hq : q=p
      · subst q; exact hw
      · exact (e.projected_support w q).1 (by rw [single]; simpa using hq)
    have h₀ : (column L h w.val.1).divX=0 := by simp [hz,column]
    have hg := (Relation.left_zero e.sizes (e.projected w) h₀).2
    exact Subtype.ext (Prod.ext hz hg)
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans
    (Module.finrank_self ℚ).le) e.rank_pos

end D7.RowRec
end
