import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC06aPriceOps
import Conjectures.Bsd.ShaStarGrowStepV1.ScS01cScoreSector
import Conjectures.Bsd.ShaStarGrowStepV1.ScS02bMomentum

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Bose

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
open Conjectures.Bsd.SgCapacityScreenV1.Mom
open Filter Topology MeasureTheory
open scoped Classical

-- === RankCircuits/Bose/Device.lean ===




open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

structure Device (S A : Type) where
  X : Type
  loc : Layout S X
  w : X → ℝ
  isScore : (ScoreSector.IsScore loc) w
  val : X → A

abbrev Reader (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] :=
  Device S (A →ₗ[K] K)

namespace Device

abbrev map (D : Device S A) (f : A → B) : Device S B :=
  { D with val := fun x => f (D.val x) }

abbrev pure (a : A) : Device S A where
  X := Unit
  loc := .subsingle S Unit
  w := fun _ => 0
  isScore := .const _ _
  val := fun _ => a

abbrev atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Device S A where
  X := X
  loc := .atom s X
  w := w
  isScore := ScoreSector.isScore_atom s w
  val := f

abbrev join (D : Device S A) (E : Device S B) (f : A → B → C) : Device S C where
  X := D.X × E.X
  loc := D.loc.prod E.loc
  w := fun p => D.w p.1 + E.w p.2
  isScore := D.isScore.prod E.isScore
  val := fun p => f (D.val p.1) (E.val p.2)

abbrev prod [Mul A] (D E : Device S A) : Device S A := D.join E (· * ·)

abbrev pi [CommMonoid A] {I : Type} [Fintype I] (D : I → Device S A) :
    Device S A where
  X := ∀ i, (D i).X
  loc := .pi fun i => (D i).loc
  w := fun x => ∑ i, (D i).w (x i)
  isScore := .pi fun i => (D i).isScore
  val := fun x => ∏ i, (D i).val (x i)

abbrev bonus (D : Device S A) (c : ℝ) : Device S A :=
  { D with
    w := fun x => D.w x + c
    isScore := D.isScore.add (.const _ _) }

def price (D : Device S K) : EReal :=
  (ScoreSector.sector P) D.loc D.w D.val

lemma price_eq {D E : Device S K} (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    D.price P = E.price P :=
  (ScoreSector.sector_equiv P) e hl he hw

lemma price_prod (D E : Device S K) :
    (D.prod E).price P = D.price P + E.price P :=
  (ScoreSector.sector_tmul P) D.isScore E.isScore D.val E.val

lemma price_bonus (D : Device S K) (c : ℝ) :
    (D.bonus c).price P = D.price P + c :=
  ScoreSector.sector_add_const P D.loc D.w c D.val

section Read

variable [AddCommMonoid A] [Module K A]

abbrev read (R : Reader S K A) (D : Device S A) : Device S K :=
  R.join D (fun l x => l x)

def bill (R : Reader S K A) (D : Device S A) : EReal :=
  (read R D).price P

structure Le (D E : Device S A) : Prop where
  test : ∀ R, bill P R D ≤ bill P R E

structure Same (D E : Device S A) : Prop where
  test : ∀ R, bill P R D = bill P R E

variable {P} {D E F : Device S A}

lemma Le.refl (D : Device S A) : Le P D D := ⟨fun _ => le_rfl⟩
lemma Le.trans (h : Le P D E) (i : Le P E F) : Le P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩

lemma Le.antisymm (h : Le P D E) (i : Le P E D) : Same P D E :=
  ⟨fun r => (h.test r).antisymm (i.test r)⟩
lemma Same.le (h : Same P D E) : Le P D E := ⟨fun r => (h.test r).le⟩
lemma Same.ge (h : Same P D E) : Le P E D := ⟨fun r => (h.test r).ge⟩
lemma Same.refl (D : Device S A) : Same P D D := ⟨fun _ => rfl⟩
lemma Same.trans (h : Same P D E) (i : Same P E F) : Same P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩
lemma Same.symm (h : Same P D E) : Same P E D := ⟨fun r => (h.test r).symm⟩

lemma Le.map [AddCommMonoid B] [Module K B] (h : Le P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Le P (D.map f) (E.map f) := by
  refine ⟨fun r => ?_⟩
  exact h.test (r.map fun l => l.comp (LinearMap.ofClass f))

lemma Same.map [AddCommMonoid B] [Module K B] (h : Same P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Same P (D.map f) (E.map f) :=
  (h.le.map f).antisymm (h.ge.map f)

lemma bill_bonus (R : Reader S K A) (D : Device S A) (c : ℝ) :
    bill P R (D.bonus c) = bill P R D + c := by
  unfold bill
  rw [← price_bonus]
  refine price_eq P (.refl (R.X × D.X)) (fun _ _ _ h => h) (fun _ => rfl) ?_
  simp [add_assoc]

lemma Le.bonus (h : Le P D E) (c : ℝ) : Le P (D.bonus c) (E.bonus c) := by
  refine ⟨fun r => ?_⟩
  rw [bill_bonus, bill_bonus]
  exact add_le_add (h.test r) le_rfl

lemma same_equiv (e : D.X ≃ E.X) (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    Same P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill
  refine price_eq P (Equiv.prodCongr (.refl _) e) (fun s _ _ h => ⟨h.1,hl s h.2⟩) ?_ ?_
  · simp [he]
  · simp [hw]

lemma le_mul (f : D.X → E.X) (g : D.X → K) (hl : D.loc.Local E.loc f)
    (hg : D.loc.Pure g)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  refine ScoreSector.sector_le_of_pull_mul P (read r E).isScore
    (f := fun p : r.X × D.X => (p.1, f p.2))
    (fun s _ _ h => ⟨h.1, hl s h.2⟩)
    (hg.pull (r.loc.local_snd D.loc)) ?_ ?_
  · simp [he, mul_comm]
  · rintro ⟨i,x⟩ h
    simp only [add_assoc]
    exact add_le_add le_rfl (hw _ (fun hz => h (by simp [he,hz])))

lemma le_of (f : D.X → E.X) (hl : D.loc.Local E.loc f)
    (he : ∀ x, D.val x = E.val (f x))
    (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_mul f (fun _ => 1) hl (D.loc.pure_const _) (by simpa) (by simpa)

lemma le_sum {Y : Type} {L : Layout S Y} (hfin : L.supp.Finite)
    (f : D.X × Y → E.X) (g : D.X × Y → K) (hl : (D.loc.prod L).Local E.loc f)
    (hg : (D.loc.prod L).Pure g)
    (s : D.X → Finset Y)
    (hz : ∀ x y, y ∉ s x → g (x,y) = 0 ∨ E.val (f (x,y)) = 0)
    (he : ∀ x, D.val x = ∑ y ∈ s x, g (x,y) • E.val (f (x,y)))
    (hw : ∀ x, g x ≠ 0 → E.val (f x) ≠ 0 → D.w x.1 + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  have hs (p : (read r D).X) :
      (Function.support fun y => (read r E).val (p.1,f (p.2,y)) * g (p.2,y)) ⊆ ↑(s p.2) :=
    by
      intro y hy
      by_contra h
      apply hy
      rcases hz _ _ h with h0 | h0 <;> simp [h0]
  refine (ScoreSector.sector_le_of_pull_contract_finsum P) hfin
    (fun p => (p.1.1,f (p.1.2,p.2))) (fun p => g (p.1.2,p.2))
    (read r E).isScore
    (fun i _ _ h => ⟨h.1.1, hl i ⟨h.1.2,h.2⟩⟩)
    ?_ ?_ ?_ ?_

  · exact hg.pull (fun i _ _ h => ⟨h.1.2,h.2⟩)
  · intro p
    exact (s p.2).finite_toSet.subset (hs p)
  · intro p
    rw [finsum_eq_sum_of_support_subset _ (hs p)]
    simp [he, mul_comm]
  · intro i hv hi
    have hn : E.val (f (i.1.2,i.2)) ≠ 0 := fun h => hv (by simp [h])
    simpa [add_assoc] using add_le_add (le_refl (r.w i.1.1)) (hw _ hi hn)

end Read

variable [CommSemiring A] [Algebra K A]

abbrev extend (R : Reader S K A) (D : Device S A) : Reader S K A :=
  R.join D fun l x => l.comp (LinearMap.mulLeft K x)

lemma bill_prod (R : Reader S K A) (D E : Device S A) :
    bill P R (D.prod E) = bill P (extend R D) E := by
  unfold bill
  refine price_eq P (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ => rfl)
    (fun _ => (add_assoc ..).symm)

lemma prod_comm (D E : Device S A) : Same P (D.prod E) (E.prod D) :=
  same_equiv (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => add_comm ..)

lemma prod_assoc (D E F : Device S A) :
    Same P ((D.prod E).prod F) (D.prod (E.prod F)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => mul_assoc ..) (fun _ => add_assoc ..)

lemma prod_one (D : Device S A) : Same P (D.prod (pure 1)) D :=
  same_equiv (.prodPUnit _) (fun _ _ _ h => h.1)
    (fun _ => mul_one _) (fun _ => add_zero _)

lemma one_prod (D : Device S A) : Same P ((pure 1).prod D) D :=
  (prod_comm ..).trans (prod_one ..)

lemma prod_bonus (D E : Device S A) (c : ℝ) :
    Same P (D.prod (E.bonus c)) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

lemma bonus_prod (D E : Device S A) (c : ℝ) :
    Same P ((D.bonus c).prod E) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => add_right_comm ..)

variable {P} {D E D' E' : Device S A}

lemma Le.prod_right (h : Le P E E') (D : Device S A) : Le P (D.prod E) (D.prod E') := by
  refine ⟨fun r => ?_⟩
  rw [bill_prod,bill_prod]
  exact h.test _

lemma Le.prod_left (h : Le P D D') (E : Device S A) : Le P (D.prod E) (D'.prod E) :=
  (prod_comm ..).le.trans ((h.prod_right _).trans (prod_comm ..).le)

lemma Le.prod (h : Le P D D') (i : Le P E E') : Le P (D.prod E) (D'.prod E') :=
  (h.prod_left E).trans (i.prod_right _)

lemma Same.prod (h : Same P D D') (i : Same P E E') : Same P (D.prod E) (D'.prod E') :=
  (h.le.prod i.le).antisymm (h.ge.prod i.ge)

end Device


-- === RankCircuits/Bose/Stock.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device
variable [CommSemiring A] [Algebra K A]

structure Stock (D : Device S A) : Prop where
  base : Le P (pure 1) D
  clone : Le P (D.prod D) D

variable {P} {D E F : Device S A}

lemma Stock.same (h : Stock P D) (e : Same P D E) : Stock P E :=
  ⟨h.base.trans e.le, (e.ge.prod e.ge).trans (h.clone.trans e.le)⟩

lemma stock_one : Stock P (pure (1:A)) :=
  ⟨.refl _,(prod_one ..).le⟩

lemma Stock.fst (h : Stock P E) (D : Device S A) : Le P D (D.prod E) :=
  (prod_one ..).ge.trans (h.base.prod_right D)

lemma Stock.snd (h : Stock P D) (E : Device S A) : Le P E (D.prod E) :=
  (one_prod ..).ge.trans (h.base.prod_left E)

lemma Stock.sup (h : Stock P F) (h₁ : Le P D F) (h₂ : Le P E F) : Le P (D.prod E) F :=
  (h₁.prod h₂).trans h.clone

lemma prod_prod (D E F G : Device S A) :
    Same P ((D.prod E).prod (F.prod G)) ((D.prod F).prod (E.prod G)) := by
  refine same_equiv (.prodProdProdComm ..) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  · intro; exact mul_mul_mul_comm ..
  · intro; exact add_add_add_comm ..


lemma Stock.prod (h : Stock P D) (i : Stock P E) : Stock P (D.prod E) :=
  ⟨h.base.trans (i.fst D), (prod_prod ..).le.trans (h.clone.prod i.clone)⟩

section Map

variable [CommSemiring B] [Algebra K B]
variable {H : Type*} [FunLike H A B] [AlgHomClass H K A B]

lemma map_one_device (f : H) : Same P ((pure 1).map f) (pure 1) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)

lemma map_prod_device (D E : Device S A) (f : H) :
    Same P ((D.prod E).map f) ((D.map f).prod (E.map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_mul f ..) (fun _ => rfl)

lemma map_pi_device {I : Type} [Fintype I] (D : I → Device S A) (f : H) :
    Same P ((pi D).map f) (pi (fun i => (D i).map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_prod f ..) (fun _ => rfl)

lemma Stock.map (h : Stock P D) (f : H) : Stock P (D.map f) :=
  ⟨(map_one_device f).ge.trans (h.base.map f),
   (map_prod_device ..).ge.trans (h.clone.map f)⟩

end Map


variable {I : Type} [Fintype I]

lemma pi_empty [IsEmpty I] (D : I → Device S A) :
    Same P (pi D) (pure 1) := by
  refine same_equiv (Equiv.ofUnique _ _) (fun _ _ _ _ => ?_) ?_ ?_
  · trivial
  · simp
  · simp

lemma pi_split (D : I → Device S A) (i : I) :
    Same P (pi D) ((D i).prod (pi fun j : {j // j ≠ i} => D j)) :=
  same_equiv (.piSplitAt i _)
    (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)

lemma pi_closed (M : Device S A → Prop)
    (congr : ∀ D E, Same P D E → M E → M D)
    (base : M (pure 1))
    (mul : ∀ D E, M D → M E → M (D.prod E))
    {I : Type} [Fintype I] {D : I → Device S A} (h : ∀ i, M (D i)) :
    M (pi D) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact congr _ _ (pi_empty D) base
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine congr _ _ (pi_split D i) (mul _ _ (h i) ?_)
    exact pi_closed M congr base mul (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)


lemma stock_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) : Stock P (pi D) :=
  pi_closed (Stock P) (P:=P) (fun _ _ e hh => hh.same e.symm) stock_one (fun _ _ => Stock.prod) h

lemma le_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) (i : I) : Le P (D i) (pi D) :=
  ((stock_pi (fun j : {j // j ≠ i} => h j)).fst _).trans (pi_split D i).ge

lemma Stock.pi_le (he : Stock P E) {D : I → Device S A} (h : ∀ i, Le P (D i) E) : Le P (pi D) E :=
  pi_closed (fun d => Le P d E) (P:=P) (fun _ _ e hh => e.le.trans hh) he.base
    (fun _ _ => he.sup) h

lemma pi_le_pi {I : Type} [Fintype I] {D E : I → Device S A} (h : ∀ i, Le P (D i) (E i)) :
    Le P (pi D) (pi E) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact (pi_empty D).le.trans (pi_empty E).ge
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine (pi_split D i).le.trans (Le.trans ((h i).prod ?_) (pi_split E i).ge)
    exact pi_le_pi (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)

lemma same_pi {D E : I → Device S A} (h : ∀ i, Same P (D i) (E i)) :
    Same P (pi D) (pi E) :=
  (pi_le_pi (fun i => (h i).le)).antisymm (pi_le_pi (fun i => (h i).ge))

end Device


-- === RankCircuits/Bose/Atom.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

structure Here (s : S) (D : Device S A) : Prop where
  rel : ∀ i x y, D.loc.rel i x y ↔ (i = s → x = y)

lemma here_pure (s : S) (a : A) : Here s (pure a) :=
  ⟨fun _ _ _ => iff_of_true trivial (fun _ => rfl)⟩
lemma here_atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Here s (atom s w f) :=
  ⟨fun _ _ _ => .rfl⟩

variable {P} {s : S} {D E : Device S A}

lemma Here.prod [Mul A] (h : Here s D) (k : Here s E) : Here s (D.prod E) := by
  refine ⟨fun i x y => ?_⟩
  change (_ ∧ _) ↔ _
  rw [h.rel,k.rel]
  exact ⟨fun ⟨h,k⟩ e => Prod.ext (h e) (k e),
    fun h => ⟨fun e => congrArg Prod.fst (h e),fun e => congrArg Prod.snd (h e)⟩⟩

lemma Here.bonus (h : Here s D) (c) : Here s (D.bonus c) := ⟨h.rel⟩
lemma Here.map (h : Here s D) (f : A → B) : Here s (D.map f) := ⟨h.rel⟩

lemma here_pi [CommMonoid A] {I : Type} [Fintype I] {D : I → Device S A}
    (h : ∀ i, Here s (D i)) : Here s (pi D) := by
  refine ⟨fun u x y => ⟨fun h' e => funext fun i => ((h i).rel ..).1 (h' i) e, ?_⟩⟩
  intro h' i
  exact ((h i).rel ..).2 (fun e => congrFun (h' e) i)

lemma Here.loc (hD : Here s D) (hE : Here s E) (f : D.X → E.X) :
    D.loc.Local E.loc f :=
  fun _ _ _ h => (hE.rel ..).2 (fun e => congrArg f ((hD.rel ..).1 h e))

variable [AddCommMonoid A] [Module K A]

lemma here_le (hD : Here s D) (hE : Here s E) (f : D.X → E.X)
    (he : ∀ x, D.val x = E.val (f x)) (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_of f (hD.loc hE _) he hw

lemma here_le_mul (hD : Here s D) (hE : Here s E)
    (f : D.X → E.X) (g : D.X → K)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E :=
  le_mul f g (hD.loc hE _)
    (Layout.At.pure (s:=s) (fun _ _ h => congrArg g ((hD.rel ..).1 h rfl))) he hw

lemma here_le_sum (hD : Here s D) (hE : Here s E) {Y : Type}
    (f : D.X → Y → E.X) (g : D.X → Y → K) (F : D.X → Finset Y)
    (he : ∀ x, D.val x = ∑ y ∈ F x, g x y • E.val (f x y))
    (hw : ∀ x y, y ∈ F x → g x y ≠ 0 → D.w x + Real.log (v (g x y)) ≤ E.w (f x y)) :
    Le P D E := by
  refine le_sum ((Set.finite_singleton s).subset (Layout.supp_atom s Y))
    (fun p => f p.1 p.2) (fun p => if p.2 ∈ F p.1 then g p.1 p.2 else 0)
    ?_ (Layout.At.pure (s:=s) ?_) F (fun _ _ h => Or.inl (ite_eq_right h)) ?_ ?_
  · intro i p q h
    apply (hE.rel ..).2
    intro e
    rw [Prod.ext ((hD.rel ..).1 h.1 e) (h.2 e)]
  · intro p q h
    rw [Prod.ext ((hD.rel ..).1 h.1 rfl) (h.2 rfl)]
  · intro x
    exact (he x).trans (Finset.sum_congr rfl (fun y hy => by simp [hy]))
  · rintro ⟨x,y⟩
    intro hy _
    by_cases h : y ∈ F x
    · simpa only [ite_eq_left h] using hw x y h (by simpa [h] using hy)
    · simp [h] at hy

end Device


end Conjectures.Bsd.SgCapacityScreenV1.Bose
