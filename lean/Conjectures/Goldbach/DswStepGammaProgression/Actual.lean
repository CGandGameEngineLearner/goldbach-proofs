import Mathlib
import Conjectures.Goldbach.DswStepGammaProgression.Counting
import Conjectures.Goldbach.DswStepGammaProgression.Nine

/- RootSign -/
section
/- Adapted from DswStepPerturbedSawinSum.Signs by @xiao-qiu-qiu, 10423e4295. -/

namespace GammaProg
noncomputable section
open Polynomial
open scoped Classical

def imob (K : Type) [Field K] (f : K[X]) : ℤ := UniqueFactorizationMonoid.moebius f

end
end GammaProg

section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {I L E : Type} [Fintype I] [Fintype L]

def bag (x : I → E) : Multiset E := univ.val.map x

lemma bag_card (x : I → E) : (bag x).card = Fintype.card I := by
  rw [bag, Multiset.card_map]
  rfl

lemma bag_nodup (x : I → E) : (bag x).Nodup ↔ Function.Injective x := by
  rw [bag, Multiset.nodup_map_iff_inj_on univ.nodup]
  exact ⟨fun h i j => h i (mem_univ i) j (mem_univ j), fun h _ _ _ _ he => h he⟩

lemma bag_comp (x : I → E) (e : L ≃ I) : bag (x ∘ e) = bag x := by
  rw [bag, bag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma bag_map (x : I → E) (F : E → E) : bag (F ∘ x) = (bag x).map F := by
  rw [bag, bag, Multiset.map_map]

lemma exists_layout (s : Multiset E) (hc : s.card = Fintype.card I) :
    ∃ x : I → E, bag x = s := by
  let e : I ≃ s := Fintype.equivOfCardEq (by rw [Multiset.card_coe, hc])
  refine ⟨(fun z : s => (z : E)) ∘ e, ?_⟩
  rw [bag_comp, bag, Multiset.map_univ_coe]

private def places (I : Type) [Fintype I] : (univ : Finset I).val ≃ I :=
  Equiv.ofBijective (fun i : (univ : Finset I).val => (i : I))
    ((Multiset.bijective_iff_map_univ_eq_univ _).mpr (Multiset.map_univ_coe _))

private def label (x : I → E) : I ≃ bag x :=
  (places I).symm.trans (univ.val.mapEquiv x)

private lemma label_apply (x : I → E) (i : I) : (label x i : E) = x i := by
  exact (Multiset.mapEquiv_apply univ.val x ((places I).symm i)).trans
    (congrArg x ((places I).apply_symm_apply i))

lemma reindex {x : I → E} {y : L → E} (h : bag x = bag y) :
    ∃ e : I ≃ L, ∀ i, y (e i) = x i := by
  let t := (label x).trans (Multiset.cast h)
  refine ⟨t.trans (label y).symm, fun i => ?_⟩
  rw [Equiv.trans_apply, ← label_apply y, Equiv.apply_symm_apply]
  exact label_apply x i

def moves (F : E → E) (σ : Perm I) (x : I → E) : Prop :=
  ∀ i, x (σ i) = F (x i)

lemma exists_move (F : E → E) (x : I → E) (h : (bag x).map F = bag x) :
    ∃ σ : Perm I, moves F σ x := by
  exact reindex ((bag_map x F).trans h)

variable [DecidableEq I]

def layouts (I : Type) [Fintype I] [DecidableEq I] (s : Multiset E) : Finset (I → E) :=
  (Fintype.piFinset fun _ : I => s.toFinset).filter fun x => bag x = s

lemma mem_layouts {s : Multiset E} {x : I → E} : x ∈ layouts I s ↔ bag x = s := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr ?_
  rw [← h]
  exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩

private lemma count_moves (F : E → E) (x y : I → E) (h : (bag x).map F = bag y) :
    (∑ σ : Perm I, if moves F σ x then (1 : ℤ) else 0) =
      ∑ τ : Perm I, if y ∘ τ = x then (1 : ℤ) else 0 := by
  obtain ⟨u, hu⟩ := reindex ((bag_map x F).trans h)
  refine Fintype.sum_equiv (Equiv.divLeft u) _ _ fun σ => ?_
  have ht : moves F σ x ↔ y ∘ Equiv.divLeft u σ = x := by
    change moves F σ x ↔ y ∘ (u / σ) = x
    rw [div_eq_mul_inv]
    constructor
    · intro hx
      funext i
      change y (u (σ.symm i)) = x i
      rw [hu, Function.comp_apply, ← hx, Equiv.apply_symm_apply]
    · intro he i
      have H : y (u (σ.symm (σ i))) = x (σ i) := congrFun he (σ i)
      rw [Equiv.symm_apply_apply, hu] at H
      exact H.symm
  by_cases hm : moves F σ x
  · rw [ite_eq_left hm, ite_eq_left (ht.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt ht.mpr hm)]

theorem mass (I : Type) [Fintype I] [DecidableEq I] (F : E → E) (s : Multiset E)
    (hc : s.card = Fintype.card I) (hs : s.map F = s) :
    (∑ x ∈ layouts I s, ∑ σ : Perm I, if moves F σ x then (1 : ℤ) else 0) =
      (Nat.factorial (Fintype.card I) : ℤ) := by
  obtain ⟨y, hy⟩ := exists_layout s hc
  calc
    _ = ∑ x ∈ layouts I s, ∑ τ : Perm I, if y ∘ τ = x then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun x hx => count_moves F x y ?_
      rw [mem_layouts.mp hx, hs, hy]
    _ = ∑ _ : Perm I, (1 : ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      have hm : y ∘ τ ∈ layouts I s := mem_layouts.mpr ((bag_comp y τ).trans hy)
      simp [hm]
    _ = _ := by simp [Fintype.card_perm]

theorem repeated_cancel (F : E → E) (x : I → E) (h : ¬(bag x).Nodup) :
    (∑ σ : Perm I, if moves F σ x then (Perm.sign σ : ℤ) else 0) = 0 := by
  rw [bag_nodup, Function.Injective] at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  have hswap (k : I) : x (swap i j k) = x k := by
    by_cases hi : k = i
    · subst k
      rw [swap_apply_left, he]
    by_cases hj : k = j
    · subst k
      rw [swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne hi hj]
  let w (σ : Perm I) : ℤ := if moves F σ x then (Perm.sign σ : ℤ) else 0
  have hneg (σ : Perm I) : w (swap i j * σ) = -w σ := by
    have hm : moves F (swap i j * σ) x ↔ moves F σ x := by
      simp only [moves, Perm.mul_apply, hswap]
    simp only [w, hm, Perm.sign_mul, Perm.sign_swap hn, neg_one_mul]
    split <;> simp
  have ht : (∑ σ, w σ) = -∑ σ, w σ := by
    refine (Equiv.sum_comp (Equiv.mulLeft (swap i j)) w).symm.trans ?_
    change (∑ σ, w (swap i j * σ)) = -∑ σ, w σ
    simp_rw [hneg, sum_neg_distrib]
  change (∑ σ, w σ) = 0
  omega

end GammaProg.Word
end
end

/- WordDescent -/
section
open Finset Equiv Polynomial
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {I L K E : Type} [Fintype I] [Fintype L] [Field K] [Field E]

def rootPoly (x : I → E) : E[X] := ∏ i, (X - C (x i))

lemma rootPoly_monic (x : I → E) : (rootPoly x).Monic := monic_prod_X_sub_C _ _

lemma rootPoly_degree (x : I → E) : (rootPoly x).natDegree = Fintype.card I := by
  rw [rootPoly, natDegree_finsetProd_X_sub_C_eq_card, card_univ]

lemma rootPoly_bag (x : I → E) :
    rootPoly x = ((bag x).map fun a => X - C a).prod := by
  rw [rootPoly, prod_eq_multiset_prod, bag, Multiset.map_map]
  rfl

lemma rootPoly_roots (x : I → E) : (rootPoly x).roots = bag x := by
  rw [rootPoly_bag, roots_multiset_prod_X_sub_C]

lemma rootPoly_sum (x : I → E) (y : L → E) :
    rootPoly (Sum.elim x y) = rootPoly x * rootPoly y := by
  rw [rootPoly, Fintype.prod_sum_type]
  rfl

lemma bag_sum (x : I → E) (y : L → E) : bag (Sum.elim x y) = bag x + bag y := by
  rw [← rootPoly_roots, rootPoly_sum, roots_mul
    (mul_ne_zero (rootPoly_monic x).ne_zero (rootPoly_monic y).ne_zero),
    rootPoly_roots, rootPoly_roots]

lemma fixed_pow [Fintype K] (f : K →+* E) (z : E) :
    z ^ Fintype.card K = z ↔ z ∈ Set.range f := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hr : Multiset.map f univ.val = (X ^ Fintype.card K - X : E[X]).roots := by
    have hc : (X ^ Fintype.card K - X : K[X]).roots.card =
        (X ^ Fintype.card K - X : K[X]).natDegree := by
      rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X hq]
      rfl
    have h := roots_map_of_injective_of_card_eq_natDegree f.injective hc
    rw [FiniteField.roots_X_pow_card_sub_X, Polynomial.map_sub, Polynomial.map_pow, map_X] at h
    exact h
  have hz : z ∈ (X ^ Fintype.card K - X : E[X]).roots ↔ z ^ Fintype.card K = z := by
    rw [mem_roots (X_pow_sub_X_ne_zero hq), IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rw [← hz, ← hr, Multiset.mem_map]
  exact ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, mem_univ w, hw⟩⟩

variable (f : K →+* E) (F : E →+* E)

def fixedField : Prop := ∀ z, F z = z ↔ z ∈ Set.range f

lemma descend (hf : fixedField f F) {x : I → E} {σ : Perm I} (hx : moves F σ x) :
    ∃ A : K[X], A.map f = rootPoly x := by
  have h : (rootPoly x).map F = rootPoly x := by
    rw [rootPoly, Polynomial.map_prod]
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    rw [Polynomial.map_sub, map_X, map_C, hx]
  apply (mem_lifts (f := f) (rootPoly x)).mp
  refine (lifts_iff_coeff_lifts _).mpr fun n => (hf _).mp ?_
  rw [← coeff_map, h]

variable [IsAlgClosed E]

lemma roots_card (A : K[X]) : (A.map f).roots.card = A.natDegree := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

lemma roots_fixed (hf : fixedField f F) (A : K[X]) :
    (A.map f).roots.map F = (A.map f).roots := by
  have he : F.comp f = f := RingHom.ext fun a => (hf _).mpr ⟨a, rfl⟩
  rw [roots_map_of_injective_of_card_eq_natDegree F.injective
    (IsAlgClosed.splits (A.map f)).natDegree_eq_card_roots.symm, Polynomial.map_map, he]

lemma realize (hf : fixedField f F) (A : K[X]) :
    ∃ (x : Fin A.natDegree → E) (σ : Perm (Fin A.natDegree)),
      bag x = (A.map f).roots ∧ moves F σ x := by
  obtain ⟨x, hx⟩ := exists_layout (I := Fin A.natDegree) (A.map f).roots
    (by rw [roots_card, Fintype.card_fin])
  obtain ⟨σ, hσ⟩ := exists_move F x (by rw [hx, roots_fixed f F hf])
  exact ⟨x, σ, hx, hσ⟩

lemma roots_nodup [Fintype K] {A : K[X]} (ha : A ≠ 0) :
    (A.map f).roots.Nodup ↔ Squarefree A := by
  rw [nodup_roots_iff_of_splits (Polynomial.map_ne_zero ha) (IsAlgClosed.splits _),
    separable_map, PerfectField.separable_iff_squarefree]

lemma map_eq_rootPoly {A : K[X]} (ha : A.Monic) (x : I → E) :
    A.map f = rootPoly x ↔ bag x = (A.map f).roots := by
  constructor
  · intro h
    rw [h, rootPoly_roots]
  · intro h
    rw [rootPoly_bag, h]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (ha.map f)

end GammaProg.Word
end
end

/- WordSign -/
section
open Finset Equiv Polynomial
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {I L E K : Type} [Fintype I] [Fintype L]

def twist [DecidableEq I] (σ : Perm I) : ℤ :=
  (-1 : ℤ) ^ Fintype.card I * (Perm.sign σ : ℤ)

omit [Fintype I] [Fintype L] in
lemma moves_sum {F : E → E} {x : I → E} {y : L → E} {σ : Perm I} {τ : Perm L}
    (hx : moves F σ x) (hy : moves F τ y) :
    moves F (Equiv.sumCongr σ τ) (Sum.elim x y) := by
  rintro (i | j)
  · exact hx i
  · exact hy j

lemma twist_sum [DecidableEq I] [DecidableEq L] (σ : Perm I) (τ : Perm L) :
    twist (Equiv.sumCongr σ τ) = twist σ * twist τ := by
  rw [twist, Fintype.card_sum, pow_add, Perm.sign_sumCongr, Units.val_mul, twist, twist]
  ring

lemma twist_reindex [DecidableEq I] [DecidableEq L] {F : E → E}
    {x : I → E} {y : L → E} {σ : Perm I} {τ : Perm L}
    (hx : moves F σ x) (hy : moves F τ y) (h : bag x = bag y)
    (hn : (bag y).Nodup) : twist σ = twist τ := by
  obtain ⟨e, he⟩ := reindex h
  have ht : e.permCongr σ = τ := by
    ext j
    apply (bag_nodup y).mp hn
    rw [Equiv.permCongr_apply, he, hx, hy, ← he (e.symm j), Equiv.apply_symm_apply]
  rw [twist, twist, Fintype.card_congr e, ← ht, Perm.sign_permCongr]

lemma twist_cycle [DecidableEq I] [Nonempty I] (σ : Perm I)
    (hc : ∀ i j, σ.SameCycle i j) : twist σ = -1 := by
  rcases subsingleton_or_nontrivial I with h | h
  · have he : σ = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    rw [twist, he, Perm.sign_one, Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,
      fun i => Subsingleton.elim _ _⟩]
    simp
  have hm (i : I) : σ i ≠ i := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact fun hi => hj ((hc i j).eq_of_left hi).symm
  obtain ⟨i⟩ := ‹Nonempty I›
  have hcy : σ.IsCycle := ⟨i, hm i, fun j _ => hc i j⟩
  have hs : σ.support = univ := eq_univ_of_forall fun j => Perm.mem_support.mpr (hm j)
  rw [twist, hcy.sign, hs, card_univ, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, mul_neg, ← mul_pow]
  simp

variable [Field K] [Field E] [IsAlgClosed E]
variable (f : K →+* E) (F : E →+* E)

private lemma orbit_full (hf : fixedField f F) {A : K[X]} (ha : Irreducible A)
    {x : I → E} {σ : Perm I} (hb : bag x = (A.map f).roots) (hm : moves F σ x)
    (i j : I) : σ.SameCycle i j := by
  let P := σ.SameCycle i
  let y := Subtype.restrict P x
  let τ : Perm (Subtype P) := σ.subtypePerm fun _ => Perm.sameCycle_apply_right
  have hy : moves F τ y := fun k => hm k.val
  obtain ⟨D, hD⟩ := descend f F hf hy
  have hmon : D.Monic := monic_map_iff.mp (hD.symm ▸ rootPoly_monic y : (D.map f).Monic)
  have hdeg : D.natDegree = Fintype.card (Subtype P) := by
    rw [← natDegree_map f, hD, rootPoly_degree]
  have hpos : 0 < D.natDegree := by
    rw [hdeg]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, Perm.SameCycle.refl σ i⟩⟩
  have hdvd : D ∣ A := by
    rw [← Polynomial.map_dvd_map f f.injective hmon, hD, rootPoly_bag,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (Polynomial.map_ne_zero ha.ne_zero), ← hb]
    change univ.val.map (Subtype.restrict P x) ≤ univ.val.map x
    rw [univ_val_map_subtype_restrict]
    exact Multiset.map_le_map (Multiset.filter_le _ _)
  obtain ⟨R, hR⟩ := hdvd
  have hunit := (ha.isUnit_or_isUnit hR).resolve_left (not_isUnit_of_natDegree_pos _ hpos)
  have hd : Fintype.card I = Fintype.card (Subtype P) := by
    rw [← bag_card x, hb, roots_card, hR, natDegree_mul hmon.ne_zero hunit.ne_zero,
      natDegree_eq_zero_of_isUnit hunit, Nat.add_zero, hdeg]
  by_contra hj
  exact (Fintype.card_subtype_lt (p := P) (x := j) hj).ne hd.symm

lemma twist_irreducible (hf : fixedField f F) [DecidableEq I] {A : K[X]}
    (ha : Irreducible A) {x : I → E} {σ : Perm I}
    (hb : bag x = (A.map f).roots) (hm : moves F σ x) : twist σ = -1 := by
  have hi : Nonempty I := Fintype.card_pos_iff.mp (by
    rw [← bag_card x, hb, roots_card]
    exact Irreducible.natDegree_pos ha)
  exact twist_cycle σ (orbit_full f F hf ha hb hm)

variable [Fintype K]

theorem twist_moebius (hf : fixedField f F) (A : K[X]) :
    ∀ {U : Type} [Fintype U] [DecidableEq U] {x : U → E} {σ : Perm U},
      Squarefree A → bag x = (A.map f).roots → moves F σ x →
        twist σ = imob K A := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro U _ _ x σ hs
    exact (hs.ne_zero rfl).elim
  | unit A hu =>
    intro U _ _ x σ _ hb _
    have hc : Fintype.card U = 0 := by
      rw [← bag_card x, hb, roots_card, natDegree_eq_zero_of_isUnit hu]
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hc
    have he : σ = 1 := Equiv.ext fun i => isEmptyElim i
    rw [twist, hc, he, Perm.sign_one, imob, hu.moebius_eq]
    simp
  | mul A B ha hi ih =>
    intro U _ _ x σ hs hb hm
    obtain ⟨y, τ, hy, hτ⟩ := realize f F hf B
    obtain ⟨z, ρ, hz, hρ⟩ := realize f F hf A
    have hbag : bag (Sum.elim y z) = bag x := by
      rw [bag_sum, hy, hz, hb, Polynomial.map_mul,
        roots_mul (mul_ne_zero (Polynomial.map_ne_zero hi.ne_zero) (Polynomial.map_ne_zero ha))]
    have hn : (bag x).Nodup := hb.symm ▸ (roots_nodup f hs.ne_zero).mpr hs
    have htw := twist_reindex (moves_sum hτ hρ) hm hbag hn
    rw [← htw, twist_sum, twist_irreducible f F hf hi hy hτ, ih hs.of_mul_right hz hρ,
      imob, imob, (squarefree_mul_iff.mp hs).1.moebius_mul, hi.moebius_eq]

theorem signed_mass (hf : fixedField f F) (I : Type) [Fintype I] [DecidableEq I]
    (A : K[X]) (ha : A ≠ 0) (hd : A.natDegree = Fintype.card I) :
    (∑ x ∈ layouts I (A.map f).roots, ∑ σ : Perm I, if moves F σ x then twist σ else 0) =
      (Nat.factorial (Fintype.card I) : ℤ) * imob K A := by
  by_cases hs : Squarefree A
  · rw [← mass I F (A.map f).roots ((roots_card f A).trans hd) (roots_fixed f F hf A), sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    split
    · next h =>
      rw [one_mul]
      exact twist_moebius f F hf A hs (mem_layouts.mp hx) h
    · rw [zero_mul]
  rw [imob, UniqueFactorizationMonoid.moebius_of_not_squarefree hs, mul_zero]
  refine sum_eq_zero fun x hx => ?_
  have hn : ¬(bag x).Nodup := by rwa [mem_layouts.mp hx, roots_nodup f ha]
  have h := repeated_cancel F x hn
  refine Eq.trans ?_ ((congrArg (fun t => (-1 : ℤ) ^ Fintype.card I * t) h).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => by rw [mul_ite, mul_zero, twist]

end GammaProg.Word
end
end
end

/- Frobenius -/
section
/- Root sign and averaging adapted from DswStepPerturbedSawinSum.Signs and Cancellation by @xiao-qiu-qiu, 10423e4295. Descent.V and Table.words from TgfqtShort.Counting by @lovelytoady, 354e3d8172. -/

noncomputable section
open Polynomial Finset Equiv GammaBezoutAux
open scoped Classical
namespace GammaProg

variable {K : Type} [Field K] [Fintype K]
variable {I J : Type} {p b : ℕ} [Fact p.Prime]

abbrev Bar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

namespace Descent

abbrev invariant (σ : Perm I) (q : ℕ) (x : I → Bar p) := RH.Toric.Descent.invariant σ q x

abbrev V (σ : Perm I) (p b : ℕ) [Fact p.Prime] := RH.Toric.Descent.V σ p b

lemma move (σ : Perm I) (x : V σ p b) (i : I) : x.val (σ i) = (x.val i) ^ (p^b) := x.property i

end Descent

namespace Table

abbrev words [Fintype I] [Fintype J] (σ : Perm I) (b : ℕ) [NeZero b] (a c : J → Bar p) :=
  RH.Toric.Table.words σ b a c

end Table

def M (K : Type) [Field K] (n : ℕ) := {A : K[X] // A.Monic ∧ A.natDegree = n}

def monEquiv [DecidableEq K] (n : ℕ) : M K n ≃ ↥(mon (F := K) n) :=
  ⟨fun x => ⟨x.val,mem_mon_iff.mpr x.property⟩,fun x => ⟨x.val,mem_mon_iff.mp x.property⟩,
    fun _ => rfl,fun _ => rfl⟩

instance fintypeM (n : ℕ) : Fintype (M K n) := Fintype.ofEquiv _ (monEquiv n).symm

def signed (n : ℕ) (W : K[X] → ℤ) : ℤ :=
  ∑ A : M K n, imob K A.val * W A.val

def signedClass (r d : ℕ) (g a : K[X]) :=
  signed (r-d) (fun B => ∑ D : M K d, if g ∣ B*D.val-a then (1:ℤ) else 0)

lemma sum_monic [DecidableEq K] {R : Type} [AddCommMonoid R] (n : ℕ) (W : K[X] → R) :
    (∑ A : M K n, W A.val) = ∑ A ∈ mon n, W A := by
  rw [← sum_attach (mon n) W]
  exact Equiv.sum_comp (monEquiv n) (fun A => W A.val)

theorem actual [DecidableEq K] {r d : ℕ} (hd : d ≤ r) (g a : K[X]) :
    (signedClass r d g a : ℝ) = prog r d g a := by
  let W := fun b D : K[X] => if g ∣ b * D - a then (1:ℤ) else 0
  rw [signedClass,signed,sum_monic (r-d) (fun b => imob K b * ∑ D : M K d, W b D.val),
      prog_pair hd,sum_comm (s := mon d),Int.cast_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_monic d (W b),mul_sum,Int.cast_sum]
  refine sum_congr rfl fun D _ => ?_
  unfold W
  rw [Int.cast_mul]
  rw [mul_comm b D]
  split
  · simp only [Int.cast_one,mul_one]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast,mu_eq]
    rfl
  simp
end GammaProg
end
end

/- WordAverage -/
section
/- Adapted from DswStepPerturbedSawinSum.Signs by @xiao-qiu-qiu, 10423e4295. -/
/- WordAverage -/
section
open Finset Equiv Polynomial GammaProg
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n d k : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

include hq in
lemma fixed_bar : fixedField f (iterateFrobenius (Bar p) p b) := by
  intro z
  rw [iterateFrobenius_def, ← hq, fixed_pow]

include hq in
lemma exists_monic {σ : Perm (Fin n)} (u : Descent.V σ p b) :
    ∃ A : M K n, A.val.map f = rootPoly u.val := by
  have hm : moves (iterateFrobenius (Bar p) p b) σ u.val := fun i => by
    rw [iterateFrobenius_def, Descent.move]
  obtain ⟨A, hA⟩ := descend f _ (fixed_bar f hq) hm
  refine ⟨⟨A, ?_, ?_⟩, hA⟩
  · rw [← monic_map_iff (f := f), hA]
    exact rootPoly_monic _
  · rw [← natDegree_map f, hA, rootPoly_degree, Fintype.card_fin]

def polyOf {σ : Perm (Fin n)} (u : Descent.V σ p b) : M K n :=
  (exists_monic f hq u).choose

lemma polyOf_map {σ : Perm (Fin n)} (u : Descent.V σ p b) :
    (polyOf f hq u).val.map f = rootPoly u.val :=
  (exists_monic f hq u).choose_spec

lemma polyOf_eq {σ : Perm (Fin n)} (u : Descent.V σ p b) (A : M K n) :
    polyOf f hq u = A ↔ bag u.val = (A.val.map f).roots := by
  rw [← map_eq_rootPoly f A.property.1, ← polyOf_map f hq, (Polynomial.map_injective f f.injective).eq_iff]
  exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩

variable [NeZero b]

lemma regroup (w : Perm (Fin n) → ℤ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, w σ * W (polyOf f hq u).val) =
      ∑ A : M K n, (∑ x ∈ layouts (Fin n) (A.val.map f).roots, ∑ σ : Perm (Fin n),
        if moves (iterateFrobenius (Bar p) p b) σ x then w σ else 0) * W A.val := by
  calc
    _ = ∑ σ : Perm (Fin n), ∑ A : M K n, ∑ u : Descent.V σ p b,
        if polyOf f hq u = A then w σ * W A.val else 0 := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => (Fintype.sum_ite_eq (polyOf f hq u)
        (fun A => w σ * W A.val)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_comm (s := layouts (Fin n) (A.val.map f).roots), sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_filter, ← sum_filter, sum_mul]
      refine sum_nbij (fun u : Descent.V σ p b => u.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        refine mem_filter.mpr ⟨mem_layouts.mpr ((polyOf_eq f hq u A).mp
          (mem_filter.mp hu).2), fun i => ?_⟩
        rw [iterateFrobenius_def, Descent.move]
      · exact Subtype.val_injective.injOn
      · intro x hx
        obtain ⟨hx, hm⟩ := mem_filter.mp hx
        let u : Descent.V σ p b := ⟨x, fun i => by
          rw [hm i, iterateFrobenius_def]⟩
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, (polyOf_eq f hq u A).mpr (mem_layouts.mp hx)⟩, rfl⟩

lemma unsigned_average (n : ℕ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, W (polyOf f hq u).val) =
      (Nat.factorial n : ℤ) * ∑ A : M K n, W A.val := by
  have h := regroup f hq (fun _ : Perm (Fin n) => 1) W
  simp only [one_mul] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have hc : (A.val.map f).roots.card = Fintype.card (Fin n) := by
    rw [roots_card, A.property.2, Fintype.card_fin]
  rw [mass (Fin n) _ _ hc (roots_fixed f _ (fixed_bar f hq) A.val), Fintype.card_fin]

lemma signed_average (n : ℕ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, twist σ * W (polyOf f hq u).val) =
      (Nat.factorial n : ℤ) * signed n W := by
  rw [regroup, signed, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [signed_mass f _ (fixed_bar f hq) (Fin n) A.val A.property.1.ne_zero
    (by rw [A.property.2, Fintype.card_fin]), Fintype.card_fin, mul_assoc]

theorem pair_average (d k : ℕ) (W : K[X] → K[X] → ℤ) :
    (∑ σ : Perm (Fin d), ∑ τ : Perm (Fin k), ∑ u : Descent.V σ p b,
      ∑ v : Descent.V τ p b, twist τ * W (polyOf f hq v).val (polyOf f hq u).val) =
      (Nat.factorial d : ℤ) * (Nat.factorial k : ℤ) *
        signed k (fun A => ∑ D : M K d, W A D.val) := by
  calc
    _ = ∑ σ : Perm (Fin d), ∑ u : Descent.V σ p b,
        (Nat.factorial k : ℤ) * signed k (fun A => W A (polyOf f hq u).val) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => signed_average f hq k (fun A => W A (polyOf f hq u).val)
    _ = (Nat.factorial d : ℤ) * ∑ D : M K d,
        (Nat.factorial k : ℤ) * signed k (fun A => W A D.val) :=
      unsigned_average f hq d (fun D => (Nat.factorial k : ℤ) * signed k (fun A => W A D))
    _ = _ := by
      rw [← mul_sum, ← mul_assoc]
      congr 1
      unfold signed
      rw [sum_comm]
      exact sum_congr rfl fun A _ => (mul_sum _ _ _).symm

end GammaProg.Word
end
end

/- WordClass -/
section
open Finset Equiv Polynomial GammaProg
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K J I L : Type} [Field K] [Fintype K] {p b n r d k : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

def joinEquiv (p b : ℕ) [Fact p.Prime] (σ : Perm I) (τ : Perm L) :
    Descent.V σ p b × Descent.V τ p b ≃ Descent.V (Equiv.sumCongr σ τ) p b where
  toFun uv := ⟨Sum.elim uv.1.val uv.2.val, by
    rintro (i | j)
    · exact Descent.move σ uv.1 i
    · exact Descent.move τ uv.2 j⟩
  invFun w := (⟨fun i => w.val (Sum.inl i), fun i => Descent.move _ w (Sum.inl i)⟩,
    ⟨fun j => w.val (Sum.inr j), fun j => Descent.move _ w (Sum.inr j)⟩)
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    cases i <;> rfl

lemma root_list {g : K[X]} (hg : Squarefree g) :
    ∃ α : Fin g.natDegree → Bar p, Function.Injective α ∧
      ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z := by
  obtain ⟨α, hα⟩ := exists_layout (I := Fin g.natDegree) (g.map f).roots
    (by rw [roots_card, Fintype.card_fin])
  refine ⟨α, (bag_nodup α).mp ?_, fun z => ?_⟩
  · rw [hα]
    exact (roots_nodup f hg.ne_zero).mpr hg
  · rw [← hα, bag, Multiset.mem_map]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩⟩

lemma dvd_iff_eval {g : K[X]} (hg : Squarefree g) (α : J → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) (P : K[X]) :
    g ∣ P ↔ ∀ j, eval (α j) (P.map f) = 0 := by
  rw [← Polynomial.map_dvd_map' f]
  have hn : g.map f ≠ 0 := Polynomial.map_ne_zero hg.ne_zero
  constructor
  · intro h j
    exact eval_eq_zero_of_dvd_of_eval_eq_zero h ((mem_roots hn).mp ((hα _).mpr ⟨j, rfl⟩))
  · intro h
    by_cases hz : P.map f = 0
    · rw [hz]
      exact dvd_zero _
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hn
    apply (Multiset.le_iff_subset ((roots_nodup f hg.ne_zero).mpr hg)).mpr
    intro z hz'
    obtain ⟨j, rfl⟩ := (hα z).mp hz'
    exact (mem_roots hz).mpr (h j)

lemma differences {σ : Perm (Fin n)} (u : Descent.V σ p b) (z : Bar p) :
    (∏ i, (u.val i - z)) = (-1 : Bar p) ^ n * eval z ((polyOf f hq u).val.map f) := by
  calc
    _ = ∏ i, (-1 : Bar p) * (z - u.val i) := by
      refine prod_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, polyOf_map,
        rootPoly, eval_prod]
      simp only [eval_sub, eval_X, eval_C]

lemma word_iff (hr : d + k = r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    {σ : Perm (Fin d)} {τ : Perm (Fin k)} (u : Descent.V σ p b) (v : Descent.V τ p b) :
    g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a ↔
      ∀ j, (∏ i, ((joinEquiv p b σ τ (u, v)).val i - α j)) = β j := by
  rw [dvd_iff_eval f hg α hα]
  refine forall_congr' fun j => ?_
  rw [Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, sub_eq_zero,
    Fintype.prod_sum_type, hβ]
  change _ ↔ (∏ i, (u.val i - α j)) * (∏ i, (v.val i - α j)) = _
  rw [differences f hq, differences f hq, mul_mul_mul_comm, ← pow_add, hr,
    mul_right_inj' (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)), mul_comm]

variable [Fintype J] [NeZero b]

lemma pair_words (hr : d + k = r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    (∑ u : Descent.V σ p b, ∑ v : Descent.V τ p b, twist τ *
      (if g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a then (1 : ℤ) else 0)) =
      twist τ * ((Table.words (Equiv.sumCongr σ τ) b α β).card : ℤ) := by
  rw [Table.words,RH.Toric.Table.words, ← sum_boole, mul_sum, ← Equiv.sum_comp (joinEquiv p b σ τ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h := word_iff f hq hr hg a α β hα hβ u v
  by_cases hp : g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

include hq in
theorem signedClass_words (hd : d ≤ r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f)) :
    (Nat.factorial d : ℤ) * (Nat.factorial (r - d) : ℤ) * signedClass r d g a =
      ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (r - d)),
        (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) *
          ((Table.words (Equiv.sumCongr σ τ) b α β).card : ℤ) := by
  let W (A D : K[X]) : ℤ := if g ∣ A * D - a then 1 else 0
  have he : signedClass r d g a = signed (r - d) (fun A => ∑ D : M K d, W A D.val) := by
    rfl
  rw [he, ← pair_average f hq d (r - d) W]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have ht : twist τ = (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) := by
    rw [twist, Fintype.card_fin]
  rw [← ht]
  exact pair_words f hq (Nat.add_sub_of_le hd) hg a α β hα hβ σ τ

end GammaProg.Word
end
end
end

/- Selections -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

abbrev Part (n i : ℕ) := {s : Finset (Fin n) // s.card = i}

def arrange (S : Part n i) : Fin i ⊕ Fin (n-i) ≃ Fin n :=
  let a : Fintype.card {x // x ∈ S.val} = i := by simp [S.property]
  let b : Fintype.card {x // x ∉ S.val} = n - i := by
    rw [Fintype.card_subtype_compl, a, Fintype.card_fin]
  (Equiv.sumCongr (Fintype.equivFinOfCardEq a).symm (Fintype.equivFinOfCardEq b).symm).trans
    (Equiv.sumCompl (· ∈ S.val))

def scatter (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k)) : Perm (Fin n) :=
  e.permCongr (Equiv.sumCongr σ τ)

lemma scatter_twist (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k)) :
    twist (scatter e σ τ) = twist σ * twist τ := by
  rw [← twist_sum, scatter, twist, twist, Fintype.card_congr e, Perm.sign_permCongr]

lemma twist_sq [DecidableEq I] (σ : Perm I) : twist σ * twist σ = 1 := by
  have h : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := congrArg Units.val (Int.units_mul_self _)
  rw [twist, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, h, one_mul]

def reword (σ : Perm I) (e : I ≃ J) (p b : ℕ) [Fact p.Prime] :
    Descent.V σ p b ≃ Descent.V (e.permCongr σ) p b where
  toFun u := ⟨u.val ∘ e.symm,fun j => by
    simp only [Function.comp_apply, Equiv.permCongr_apply,e.symm_apply_apply]
    exact Descent.move σ u _⟩
  invFun v := ⟨v.val ∘ e,fun j => by
    simpa using Descent.move (e.permCongr σ) v (e j)⟩
  left_inv u := Subtype.ext <| funext fun j => by simp
  right_inv v := Subtype.ext <| funext fun j => by simp

def splice (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k))
    (p b : ℕ) [Fact p.Prime] :
    Descent.V σ p b × Descent.V τ p b ≃ Descent.V (scatter e σ τ) p b :=
  (joinEquiv p b σ τ).trans (reword _ e p b)

def pick (e : Fin i ⊕ Fin k ≃ Fin n) (z : Bar p) (x : Fin n → Bar p) :=
  ∀ a, x (e (.inl a)) = z

def fixed (r : K) (σ : Perm (Fin i)) : Descent.V σ p b :=
  ⟨fun _ => f r,fun _ => by rw [← hq,← map_pow,FiniteField.pow_card]⟩

lemma pick_splice (r : K) (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k))
    (u : Descent.V σ p b) (v : Descent.V τ p b) :
    pick e (f r) (splice e σ τ p b (u,v)).val ↔ u = fixed f hq r σ := by
  change (∀ a, Sum.elim u.val v.val (e.symm (e (.inl a))) = f r) ↔ _
  simp only [e.symm_apply_apply, Sum.elim_inl]
  exact ⟨fun h => Subtype.ext (funext h),fun h => by rw [h]; exact fun _ => rfl⟩

lemma poly_splice (r : K) (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k))
    (v : Descent.V τ p b) :
    (polyOf f hq (splice e σ τ p b (fixed f hq r σ,v))).val =
      (X-C r)^i * (polyOf f hq v).val := by
  apply Polynomial.map_injective f f.injective
  rw [polyOf_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,polyOf_map]
  let x := Sum.elim (fun _ : Fin i => f r) v.val
  change rootPoly (x ∘ e.symm) = _
  have hx : rootPoly (x ∘ e.symm) = rootPoly x := by
    unfold rootPoly
    exact e.symm.prod_comp (fun a => X-C (x a))
  rw [hx,rootPoly_sum]
  simp [rootPoly]
end Word
end GammaProg
end
end

/- Mark -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

def tag [DecidableEq I] (c : Bool) (σ : Perm I) : ℤ := if c then twist σ else 1

lemma tag_scatter (c : Bool) (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k)) :
    tag c (scatter e σ τ) * twist σ = tag (!c) σ * tag c τ := by
  cases c
  · simp [tag]
  · simp only [tag, ite_true, scatter_twist, Bool.not_true, Bool.false_eq_true, ite_false,
      one_mul]
    rw [mul_right_comm,twist_sq,one_mul]

def fac (i : ℕ) : ℤ := Nat.factorial i

def coeff (c : Bool) (i : ℕ) : ℤ :=
  if c then 1 else if i = 0 then 1 else if i = 1 then -1 else 0

lemma perm_total (c : Bool) (i : ℕ) :
    (∑ σ : Perm (Fin i), tag (!c) σ) = fac i * coeff c i := by
  cases c
  · simp only [tag, Bool.not_false, ite_true]
    match i with
    | 0 => simp [coeff, twist, show (default : Perm (Fin 0)) = 1
          from Subsingleton.elim _ _,fac]
    | 1 => simp [coeff, twist, show (default : Perm (Fin 1)) = 1
          from Subsingleton.elim _ _,fac]
    | t+2 =>
      have hr : ¬(bag (fun _ : Fin (t+2) => 0 : Fin (t+2) → ℕ)).Nodup := by
        rw [bag_nodup]
        exact fun h => zero_ne_one (h (a₁:=0) (a₂:=1) rfl)
      have hh := repeated_cancel id _ hr
      simp only [moves,id_eq,implies_true,ite_true] at hh
      simp only [twist,← mul_sum, hh, coeff]
      simp
  · simp [tag, coeff, fac, Fintype.card_perm]

def wt (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k)) (z : Bar p)
    (θ : Perm (Fin n)) (x : Fin n → Bar p) :=
  if scatter e σ τ = θ then (if pick e z x then twist σ else 0) else 0

variable [NeZero b]

def group (c : Bool) (n : ℕ) (W : K[X] → ℤ) :=
  if c then signed n W else ∑ A : M K n, W A.val

lemma group_sum (c : Bool) (n : ℕ) (W : K[X] → ℤ) :
    (∑ θ : Perm (Fin n), ∑ u : Descent.V θ p b, tag c θ * W (polyOf f hq u).val) =
    fac n * group c n W := by
  cases c
  · simpa [tag,group,fac] using unsigned_average f hq n W
  · simpa [tag,group,fac] using signed_average f hq n W

lemma only_scatter (c : Bool) (r : K) (W : K[X] → ℤ)
    (e : Fin i ⊕ Fin k ≃ Fin n) (σ : Perm (Fin i)) (τ : Perm (Fin k)) :
    (∑ θ : Perm (Fin n), ∑ u : Descent.V θ p b,
      tag c θ * wt e σ τ (f r) θ u.val * W (polyOf f hq u).val) =
    tag (!c) σ * ∑ v : Descent.V τ p b,
      tag c τ * W ((X-C r)^i * (polyOf f hq v).val) := by
  rw [sum_eq_single (scatter e σ τ)]
  · simp only [wt,ite_true]
    rw [← (splice e σ τ p b).sum_comp, Fintype.sum_prod_type]
    rw [sum_eq_single (fixed f hq r σ)]
    · rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [ite_eq_left ((pick_splice f hq r e σ τ _ v).mpr rfl),poly_splice,tag_scatter,mul_assoc]
    · intro u _ hu
      exact sum_eq_zero fun v _ => by
        rw [ite_eq_right (mt (pick_splice f hq r e σ τ u v).mp hu),mul_zero,zero_mul]
    · simp
  · intro θ _ h
    simp only [wt,ite_eq_right (Ne.symm h),mul_zero,zero_mul,sum_const_zero]
  · simp

def mark (z : Bar p) (Q : ℤ) (θ : Perm (Fin n)) (x : Fin n → Bar p) :=
  ∑ i ∈ range (n+1), Q^i * ∑ S : Part n i, ∑ σ : Perm (Fin i), ∑ τ : Perm (Fin (n-i)),
    wt (arrange S) σ τ z θ x

def tally (c : Bool) (n : ℕ) (W : K[X] → ℤ)
    (w : Perm (Fin n) → (Fin n → Bar p) → ℤ) : ℤ :=
  ∑ θ : Perm (Fin n), ∑ u : Descent.V θ p b, tag c θ * w θ u.val * W (polyOf f hq u).val

lemma tally_sum {L : Type} (c : Bool) (n : ℕ) (W : K[X] → ℤ) (s : Finset L)
    (w : L → Perm (Fin n) → (Fin n → Bar p) → ℤ) :
    tally f hq c n W (fun θ x => ∑ a ∈ s, w a θ x) =
      ∑ a ∈ s, tally f hq c n W (w a) := by
  simp only [tally,mul_sum,sum_mul]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma tally_mul (c : Bool) (n : ℕ) (W : K[X] → ℤ)
    (w : Perm (Fin n) → (Fin n → Bar p) → ℤ) (q : ℤ) :
    tally f hq c n W (fun θ x => q * w θ x) = q * tally f hq c n W w := by
  simp only [tally,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma sum_scatter (c : Bool) (r : K) (W : K[X] → ℤ) (h : i ≤ n) :
    (∑ S : Part n i, ∑ σ : Perm (Fin i), ∑ τ : Perm (Fin (n-i)),
      tally f hq c n W (wt (arrange S) σ τ (f r))) =
    fac n * (coeff c i * group c (n-i) (fun B => W ((X-C r)^i * B))) := by
  have hh (S : Part n i) (σ : Perm (Fin i)) :
      (∑ τ : Perm (Fin (n-i)), tally f hq c n W (wt (arrange S) σ τ (f r))) =
        tag (!c) σ * (fac (n-i) * group c (n-i) (fun B => W ((X-C r)^i * B))) := by
    rw [← group_sum f hq, mul_sum]
    exact sum_congr rfl fun τ _ => only_scatter f hq c r W (arrange S) σ τ
  simp_rw [hh,← sum_mul,perm_total]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset_len,Fintype.card_fin]
  have hh' : (n.choose i:ℤ) * fac i * fac (n-i) = fac n := by
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [← hh']
  ring

theorem tally_mark (c : Bool) (r : K) (Q : ℤ) (n : ℕ) (W : K[X] → ℤ) :
    tally f hq c n W (mark (f r) Q) =
      fac n * ∑ i ∈ range (n+1),
        Q^i * coeff c i * group c (n-i) (fun B => W ((X-C r)^i * B)) := by
  unfold mark
  rw [tally_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [tally_mul,tally_sum]
  simp_rw [tally_sum]
  rw [sum_scatter f hq c r W (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring
end Word
end GammaProg
end
end

/- Actual -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable {d m : ℕ}

theorem embedded (K : Type) [Field K] [Fintype K] :
    ∃ (p b : ℕ) (_ : Fact p.Prime) (_ : NeZero b) (_ : K →+* Bar p),
      Fintype.card K = p^b := by
  obtain ⟨p,hp,b,hpp,h⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  exact ⟨p,b,‹Fact p.Prime›,⟨b.pos.ne'⟩,(IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom,h⟩

def target (n : ℕ) (a : K[X]) (z : Bar p) := (-1:Bar p)^n * eval z (a.map f)

omit [Fintype K] in
lemma target_ne {g a : K[X]} (hg : g ≠ 0) (ha : IsCoprime a g) (z : Bar p)
    (hz : z ∈ (g.map f).roots) (n : ℕ) : target f n a z ≠ 0 := by
  apply mul_ne_zero (by simp)
  have hv : eval z (g.map f) = 0 := (mem_roots (Polynomial.map_ne_zero hg)).mp hz
  obtain ⟨u,v,h⟩ := ha
  intro he
  have h' := congrArg (fun w : K[X] => eval z (w.map f)) h
  simp [hv,he] at h'

include hq in
lemma target_frob (n : ℕ) (a : K[X]) (z : Bar p) :
    target f n a (z^(p^b)) = target f n a z ^ (p^b) := by
  let F := iterateFrobenius (Bar p) p b
  have hm : F.comp f = f := RingHom.ext fun y => (fixed_bar f hq _).mpr ⟨y,rfl⟩
  change (-1:Bar p)^n * eval (F z) (a.map f) = F ((-1:Bar p)^n * eval z (a.map f))
  rw [map_mul,map_pow F,map_neg,map_one,← eval_map_apply,Polynomial.map_map,hm]

variable [NeZero b]

def ordered (b : ℕ) [NeZero b] (n d : ℕ) (α β : Fin m → Bar p) : ℤ :=
  ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (n-d)), twist τ *
    ((Table.words (Equiv.sumCongr σ τ) b α β).card : ℤ)

def measured (b : ℕ) [NeZero b] (n d : ℕ) (π : Perm (Fin m)) (α β : Fin m → Bar p) : ℤ :=
  twist π * (-1:ℤ)^d * (ordered b n d α β / (fac d * fac (n-d)))

include hq in
theorem measured_eq (hd : d ≤ n) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (π : Perm (Fin m)) (α : Fin m → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) :
    measured b n d π α (target f n a ∘ α) = twist π * (-1:ℤ)^d * signedClass n d g a := by
  have ho : ordered b n d α (target f n a ∘ α) = fac d * fac (n-d) * signedClass n d g a := by
    simpa only [ordered,fac,twist,Fintype.card_fin] using
      (signedClass_words f hq hd hg a α (target f n a ∘ α) hα (fun _ => rfl)).symm
  have ht (k) : 0 < fac k := by unfold fac; exact_mod_cast Nat.factorial_pos k
  rw [measured,ho,Int.mul_ediv_cancel_left _ (mul_ne_zero (ht d).ne' (ht (n-d)).ne')]

include f hq in
theorem actual_words [DecidableEq K] (hd : d ≤ n) {g a : K[X]} (hg : Squarefree g)
    (he : g.natDegree = m) (ha : IsCoprime a g) :
    ∃ (π : Perm (Fin m)) (α β : Fin m → Bar p), Function.Injective α ∧
      Descent.invariant π (p^b) α ∧ Descent.invariant π (p^b) β ∧ (∀ j, β j ≠ 0) ∧
      |prog n d g a| = |(measured b n d π α β:ℝ)| := by
  subst m
  obtain ⟨α,π,hα,hm⟩ := realize f _ (fixed_bar f hq) g
  have hi : Function.Injective α := (bag_nodup α).mp (by
    rw [hα]; exact (roots_nodup f hg.ne_zero).mpr hg)
  have hj (z : Bar p) : z ∈ (g.map f).roots ↔ ∃ j, α j = z := by
    rw [← hα,bag,Multiset.mem_map]
    simp
  refine ⟨π,α,target f n a ∘ α,hi,hm,fun j => ?_,fun j =>
    target_ne f hg.ne_zero ha _ ((hj _).mpr ⟨j,rfl⟩) _,?_⟩
  · simp only [Function.comp_apply,hm j,iterateFrobenius_def,target_frob f hq]
  · rw [measured_eq f hq hd hg a π α hj,Int.cast_mul,Int.cast_mul,actual hd g a,abs_mul,abs_mul]
    rcases Int.units_eq_one_or (Perm.sign π) with h|h <;> simp [twist,h]
end Word
end GammaProg
end
end
