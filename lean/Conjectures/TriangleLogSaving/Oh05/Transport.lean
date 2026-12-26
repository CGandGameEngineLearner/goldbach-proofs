import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Base
import Conjectures.TriangleLogSaving.Oh01
import Conjectures.TriangleLogSaving.Oi03.Data

namespace Summit

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kept_code : ∀ i ∈ OHOne.keep, code i = Orchard.rowCode i := by decide +kernel

theorem row_eq (i : ℕ) (hi : i ∈ OHOne.keep) : row i = OHOne.row i := by
  show Orchard.cells (code i) = Orchard.r i
  rw [kept_code i hi, Orchard.actual i (mem_sdiff.mp hi).1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem code_bound : ∀ i ∈ I, code i < 2^171 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem diffs : codes.Nodup := by decide +kernel

set_option maxRecDepth 4096 in
theorem distinct_rows : Set.InjOn row (↑I : Set ℕ) := by
  intro i hi j hj heq
  have ceq : code i = code j := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x ∈ D
    · have hh : x ∈ row i ↔ x ∈ row j := by rw [heq]
      simpa [mem_row,hx] using hh
    · have hx' : 171 ≤ x := le_of_not_gt (mt mem_range.mpr hx)
      have t : (2 : ℕ)^171 ≤ 2^x := Nat.pow_le_pow_right (by decide) hx'
      rw [Nat.testBit_eq_false_of_lt ((code_bound i hi).trans_le t),
        Nat.testBit_eq_false_of_lt ((code_bound j hj).trans_le t)]
  have l : codes.length = 176 := by decide +kernel
  have ui : i < codes.length := l.symm ▸ mem_range.mp hi
  have uj : j < codes.length := l.symm ▸ mem_range.mp hj
  change codes.getD i 0 = codes.getD j 0 at ceq
  rw [List.getD_eq_getElem _ _ ui,List.getD_eq_getElem _ _ uj] at ceq
  exact diffs.getElem_inj_iff.mp ceq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem offsets : ∀ i ∈ I, 26 ≤ i → i ≠ 47 →
    let u := code i
    u &&& (u >>> 66) = 0 ∧ u &&& (u >>> 132) = 0 := by decide +kernel

private theorem separated {u n x y : ℕ} (h : u &&& (u >>> n) = 0)
    (hx : u.testBit x = true) (hy : u.testBit y = true) (he : y = n + x) : False := by
  have hz := congrArg (fun z : ℕ => z.testBit x) h
  simp [Nat.testBit_and, Nat.testBit_shiftRight, hx, ← he, hy] at hz

theorem short_rows (i : ℕ) (hi : i ∈ I) : (row i).card ≤ 85 := by
  by_cases he : i < 26
  · have h0 : i ∈ OHOne.keep := by
      refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
      simp only [OHOne.lost,mem_insert,mem_singleton]
      omega
    rw [row_eq i h0]
    exact Orchard.parent_bound Orchard.actual i (mem_range.mpr he)
  by_cases ex : i = 47
  · subst i
    decide +kernel
  obtain ⟨s, t⟩ := offsets i hi (by omega) ex
  let S := Orchard.cells (code i)
  have lt : ∀ x ∈ S, ∀ y ∈ S, x < y → x % 66 ≠ y % 66 := by
    intro x hx y hy hxy hmod
    obtain ⟨hxd, hxb⟩ := Orchard.mem_cells.mp hx
    obtain ⟨hyd, hyb⟩ := Orchard.mem_cells.mp hy
    have : x < 171 := mem_range.mp hxd
    have : y < 171 := mem_range.mp hyd
    have hsep : y = 66+x ∨ y = 132+x := by omega
    exact hsep.elim (separated s hxb hyb) (separated t hxb hyb)
  change S.card ≤ 85
  suffices h : S.card ≤ (range 66).card by rw [card_range] at h; omega
  refine card_le_card_of_injOn (fun x => x % 66) (fun x _ => mem_range.mpr ?_) ?_
  · exact Nat.mod_lt _ (by decide)
  · intro x hx y hy e
    exact le_antisymm (le_of_not_gt fun h => lt y hy x hx h e.symm)
      (le_of_not_gt fun h => lt x hx y hy h e)

end Summit

namespace EchoParity

open Finset

noncomputable section

abbrev F := ZMod 2

def ind (U : Finset ℕ) (x : ℕ) : F := if x ∈ U then 1 else 0

/-- The constant coefficient accounts for the choice of side of a cut. -/
def Generated (S J : Finset ℕ) (t : ℕ → ℕ → F) (U : Finset ℕ) : Prop :=
  U ⊆ S ∧ ∃ V ⊆ J, ∃ c : F, ∀ x ∈ S, ind U x = c + ∑ j ∈ V, t x j

variable {S A I J U : Finset ℕ} {t : ℕ → ℕ → F} {r : ℕ → Finset ℕ}

private lemma sum_ind (P U : Finset ℕ) :
    (∑ x ∈ U, ind P x) = 0 ↔ Even (U ∩ P).card := by
  unfold ind
  rw [sum_boole, filter_mem_eq_inter, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Every common null vector of the tests and the constant also annihilates U. -/
lemma Generated.sum_zero (g : Generated S J t U) {b : ℕ → F}
    (htot : ∑ x ∈ S, b x = 0) (ht : ∀ j ∈ J, ∑ x ∈ S, t x j * b x = 0) :
    ∑ x ∈ U, b x = 0 := by
  obtain ⟨hU,V,hV,c,h⟩ := g
  calc
    ∑ x ∈ U, b x = ∑ x ∈ S, ind U x * b x := by
      simp only [ind, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hU]
    _ = ∑ x ∈ S, (c + ∑ j ∈ V, t x j) * b x :=
      sum_congr rfl fun x hx => by rw [h x hx]
    _ = 0 := by
      simp only [add_mul, sum_mul, sum_add_distrib, ← mul_sum, htot, mul_zero, zero_add]
      rw [sum_comm]
      exact sum_eq_zero fun j hj => ht j (hV hj)

private def extend {S : Finset ℕ} (b : S → F) (x : ℕ) : F :=
  if h : x ∈ S then b ⟨x,h⟩ else 0

private def record (S A J : Finset ℕ) (t : ℕ → ℕ → F) (b : S → F) :
    (A → F) × F × (J → F) :=
  (fun x => extend b x, ∑ x ∈ S, extend b x, fun j => ∑ x ∈ S, t x j * extend b x)

/-- A common null vector of the rows is determined by its values on the anchors. -/
def Reconstruct (S A I : Finset ℕ) (r : ℕ → Finset ℕ) : Prop :=
  ∀ b : ℕ → F, (∀ i ∈ I, ∑ x ∈ r i, b x = 0) → (∀ x ∈ A, b x = 0) →
    ∀ x ∈ S, b x = 0

private lemma record_injective (recon : Reconstruct S A I r)
    (rows : ∀ i ∈ I, Generated S J t (r i)) :
    Function.Injective (record S A J t) := by
  intro b b' h
  simp only [record, Prod.mk.injEq] at h
  have ha (x : ℕ) (hx : x ∈ A) : extend b x - extend b' x = 0 :=
    sub_eq_zero.mpr (congrFun h.1 ⟨x,hx⟩)
  have htot : ∑ x ∈ S, (extend b x - extend b' x) = 0 := by
    rw [sum_sub_distrib, h.2.1, sub_self]
  have ht (j : ℕ) (hj : j ∈ J) : ∑ x ∈ S, t x j * (extend b x - extend b' x) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h.2.2 ⟨j,hj⟩)
  funext x
  have e := recon (fun y => extend b y - extend b' y)
    (fun i hi => (rows i hi).sum_zero htot ht) ha x x.property
  simpa [extend, sub_eq_zero] using e

/-- At the minimum test count, every common parity law of the given rows
holds for the entire family of affine combinations of the tests. -/
theorem transfer (recon : Reconstruct S A I r)
    (rows : ∀ i ∈ I, Generated S J t (r i))
    (budget : A.card + (J.card + 1) ≤ S.card) :
    A.card + (J.card + 1) = S.card ∧
      ∀ P : Finset ℕ, (∀ i ∈ I, Even (r i ∩ P).card) →
        ∀ U, Generated S J t U → Even (U ∩ P).card := by
  have hinj := record_injective recon rows
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, F, ZMod.card,
    ← pow_succ', ← pow_add] at hcard
  have heq := le_antisymm hcard (Nat.pow_le_pow_right (by decide : 0 < 2) budget)
  have honto : Function.Surjective (record S A J t) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,?_⟩).2
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, F, ZMod.card,
      ← pow_succ', ← pow_add] using heq
  refine ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) heq.symm, ?_⟩
  intro P hP U g
  obtain ⟨b,hb⟩ := honto (fun x => ind P x, 0, 0)
  simp only [record, Prod.mk.injEq] at hb
  have hz (V) (gv : Generated S J t V) : ∑ x ∈ V, extend b x = 0 :=
    gv.sum_zero hb.2.1 (fun j hj => congrFun hb.2.2 ⟨j,hj⟩)
  have ha (x : ℕ) (hx : x ∈ A) : ind P x - extend b x = 0 :=
    sub_eq_zero.mpr (congrFun hb.1 ⟨x,hx⟩).symm
  have hr (i : ℕ) (hi : i ∈ I) : ∑ x ∈ r i, (ind P x - extend b x) = 0 := by
    rw [sum_sub_distrib, (sum_ind P _).mpr (hP i hi), hz _ (rows i hi), sub_zero]
  apply (sum_ind P _).mp
  exact (sum_congr rfl fun x hx => sub_eq_zero.mp
    (recon _ hr ha x (g.1 hx))).trans (hz _ g)

/-- Read any natural-valued tests modulo two on a labelled set. -/
def cut (Q : Finset ℕ) (bit : ℕ → ℕ → ℕ) (V : Finset ℕ) :=
  Q.filter fun q => Odd (∑ j ∈ V, bit q j)

/-- A chosen cut or its complement agrees with the image of the requested row. -/
def Hit (Q J : Finset ℕ) (bit : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (U : Finset ℕ) : Prop :=
  ∃ V ∈ J.powerset, cut Q bit V = U.image f ∨ cut Q bit V = Q \ U.image f

variable {Q : Finset ℕ} {bit : ℕ → ℕ → ℕ} {f : ℕ → ℕ}

lemma Hit.generated (hit : Hit Q J bit f U) (hu : U ⊆ S)
    (hmap : Set.MapsTo f ↑S ↑Q) (hinj : Set.InjOn f ↑S) :
    Generated S J (fun x j => (bit (f x) j : F)) U := by
  obtain ⟨V,hV,h⟩ := hit
  refine ⟨hu,V,mem_powerset.mp hV,?_⟩
  have im (x : ℕ) (hx : x ∈ S) : f x ∈ U.image f ↔ x ∈ U := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact hinj (hu hy) hx e ▸ hy
    exact mem_image_of_mem _
  have readout (x : ℕ) (hx : x ∈ S) :
      ind (cut Q bit V) (f x) = ∑ j ∈ V, (bit (f x) j : F) := by
    have hq : f x ∈ Q := hmap hx
    rw [← Nat.cast_sum, JG11.odd_count_cast]
    simp [ind, cut, hq]
  rcases h with h|h
  · refine ⟨0,fun x hx => ?_⟩
    rw [zero_add, ← readout x hx, h]
    simp [ind, im x hx]
  · refine ⟨1,fun x hx => ?_⟩
    rw [← readout x hx, h]
    have hq : f x ∈ Q := hmap hx
    by_cases hxu : x ∈ U <;> simp [ind, im x hx, hq, hxu]
    decide

open JR11Code OHOne

/-- Any labelling into Q with at most 166 tests hitting the retained rows
uses exactly 166 tests. All further hits obey every retained-row parity law. -/
theorem retained_generated (budget : J.card ≤ 166)
    (hmap : Set.MapsTo f ↑D ↑Q) (hinj : Set.InjOn f ↑D)
    (hits : ∀ i ∈ keep, Hit Q J bit f (row i)) :
    J.card = 166 ∧ ∀ P, Law P → ∀ U, Generated D J (fun x j => (bit (f x) j : F)) U →
      Even (U ∩ P).card := by
  have hrec : Reconstruct D anchors keep row := fun b h g _ hx => force_zero b h g hx
  have hrows (i : ℕ) (hi : i ∈ keep) :=
    (hits i hi).generated (show row i ⊆ D from filter_subset _ _) hmap hinj
  have ha : anchors.card = 4 := by decide
  have hd : D.card = 171 := card_range _
  obtain ⟨hcard,h⟩ := transfer hrec hrows (by omega)
  exact ⟨by omega, h⟩

theorem retained (budget : J.card ≤ 166)
    (hmap : Set.MapsTo f ↑D ↑Q) (hinj : Set.InjOn f ↑D)
    (hits : ∀ i ∈ keep, Hit Q J bit f (row i)) :
    J.card = 166 ∧ ∀ P, Law P → ∀ U ⊆ D, Hit Q J bit f U → Even (U ∩ P).card := by
  obtain ⟨hcard,h⟩ := retained_generated budget hmap hinj hits
  exact ⟨hcard, fun P hp U hu hit => h P hp U (hit.generated hu hmap hinj)⟩

/-- The six prescribed misses already follow from hitting the other rows. -/
theorem exact_rows (budget : J.card ≤ 166)
    (hmap : Set.MapsTo f ↑D ↑Q) (hinj : Set.InjOn f ↑D)
    (hits : ∀ i ∈ keep, Hit Q J bit f (row i)) :
    ∀ i ∈ OHOne.I, Hit Q J bit f (row i) ↔ i ∉ lost := by
  intro i hi
  refine ⟨fun hit hl => ?_, fun hn => hits i (mem_sdiff.mpr ⟨hi,hn⟩)⟩
  obtain ⟨j,hj,hodd⟩ := lostoff i hl
  have hj' : 2^j ∈ range 16 :=
    mem_range.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hj))
  exact hodd ((retained budget hmap hinj hits).2 _ (patlaw _ hj') _ (filter_subset _ _) hit)

end
end EchoParity

/-! Any dictionary hitting the retained rows also hits every row that respects
their parity laws. The number of tests in the dictionary is unrestricted. -/

namespace EchoParity

open Finset

noncomputable section

def vec (S U : Finset ℕ) : S → F := fun x => ind U x

variable {S I J U Q : Finset ℕ} {r : ℕ → Finset ℕ}
variable {t : ℕ → ℕ → F} {bit : ℕ → ℕ → ℕ} {f : ℕ → ℕ}

private theorem binary : ∀ c : F, c = 0 ∨ c = 1 := by decide

/-- A linear functional on binary vectors counts the intersection with
the support of its values on singleton vectors, modulo two. -/
private theorem functional_support (φ : Module.Dual F (S → F)) :
    ∃ P ⊆ S, ∀ V ⊆ S, φ (vec S V) = 0 ↔ Even (V ∩ P).card := by
  let P := S.filter fun x => φ (vec S {x}) = 1
  refine ⟨P,filter_subset _ _,fun V hv => ?_⟩
  have expand : vec S V = ∑ x ∈ V, vec S {x} := by
    funext y
    simp [vec,ind]
  have support : (∑ x ∈ V, φ (vec S {x})) = ∑ x ∈ V, ind P x := by
    refine sum_congr rfl fun x hx => ?_
    rcases binary (φ (vec S {x})) with h|h <;> simp [ind,P,hv hx,h]
  rw [expand,map_sum,support]
  unfold ind
  rw [sum_boole,filter_mem_eq_inter,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

/-- All parity laws of the rows hold on U only if its indicator lies in
every binary subspace containing the given row indicators. -/
theorem mem_of_laws (hr : ∀ i ∈ I, r i ⊆ S) (M : Submodule F (S → F))
    (hm : ∀ i ∈ I, vec S (r i) ∈ M) (hu : U ⊆ S)
    (laws : ∀ P ⊆ S, (∀ i ∈ I, Even (r i ∩ P).card) → Even (U ∩ P).card) :
    vec S U ∈ M := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M _).mp
  intro φ hφ
  obtain ⟨P,hp,hs⟩ := functional_support φ
  apply (hs U hu).mpr
  apply laws P hp
  intro i hi
  exact (hs (r i) (hr i hi)).mp ((Submodule.mem_dualAnnihilator φ).mp hφ _ (hm i hi))

theorem mem_span_of_laws (hr : ∀ i ∈ I, r i ⊆ S) (hu : U ⊆ S)
    (laws : ∀ P ⊆ S, (∀ i ∈ I, Even (r i ∩ P).card) → Even (U ∩ P).card) :
    vec S U ∈ Submodule.span F ((fun i => vec S (r i)) '' (↑I : Set ℕ)) := by
  exact mem_of_laws hr _ (fun i hi => Submodule.subset_span ⟨i,hi,rfl⟩) hu laws

/-- An arbitrary constant and a choice of coefficients on J give one test cut. -/
private def dictionary (S J : Finset ℕ) (t : ℕ → ℕ → F) :
    (F × (ℕ → F)) →ₗ[F] (S → F) where
  toFun a x := a.1 + ∑ j ∈ J, a.2 j * t x j
  map_add' a b := by
    funext x
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
    abel
  map_smul' c a := by
    funext x
    simp [mul_add,mul_sum,mul_assoc]

private theorem generated_iff (hu : U ⊆ S) :
    Generated S J t U ↔ vec S U ∈ LinearMap.range (dictionary S J t) := by
  constructor
  · rintro ⟨_,V,hv,c,h⟩
    refine LinearMap.mem_range.mpr ⟨(c,ind V),?_⟩
    funext x
    change c + ∑ j ∈ J, ind V j * t x j = ind U x
    rw [h x x.property]
    simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr hv]
  intro h
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp h
  refine ⟨hu,J.filter (fun j => a.2 j = 1),filter_subset _ _,a.1,?_⟩
  intro x hx
  change vec S U ⟨x,hx⟩ = _
  rw [← ha,sum_filter]
  change a.1 + ∑ j ∈ J, a.2 j * t x j = _
  apply congrArg (a.1 + ·)
  exact sum_congr rfl fun j _ => by rcases binary (a.2 j) with hj|hj <;> simp [hj]

/-- Translate a binary coefficient representation back to an actual mask
on the labelled points, including its possible complement. -/
theorem Generated.hit (g : Generated S J (fun x j => (bit (f x) j : F)) U)
    (hf : Set.BijOn f ↑S ↑Q) : Hit Q J bit f U := by
  obtain ⟨hu,V,hv,c,h⟩ := g
  refine ⟨V,mem_powerset.mpr hv,?_⟩
  have hi (y : ℕ) (hy : y ∈ Q) : y ∈ U.image f ↔ c + ind (cut Q bit V) y = 1 := by
    obtain ⟨x,hx,rfl⟩ := hf.surjOn hy
    have im : f x ∈ U.image f ↔ x ∈ U := by
      constructor
      · intro him
        obtain ⟨z,hz,hzx⟩ := mem_image.mp him
        exact hf.injOn (hu hz) hx hzx ▸ hz
      exact mem_image_of_mem f
    have e : ind U x = c + ind (cut Q bit V) (f x) := by
      rw [h x hx,← Nat.cast_sum,JG11.odd_count_cast]
      simp [ind,cut,hy]
    rw [im,← e]
    simp [ind]
  have cs : cut Q bit V ⊆ Q := filter_subset _ _
  rcases binary c with rfl|rfl
  · left
    ext y
    by_cases hy : y ∈ Q
    · rw [hi y hy]
      simp [ind]
    apply iff_of_false (fun e => hy (cs e))
    intro e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp e
    exact hy (hf.mapsTo (hu hx))
  · right
    ext y
    by_cases hy : y ∈ Q
    · rw [mem_sdiff,hi y hy]
      by_cases hcut : y ∈ cut Q bit V <;>
        simp [ind,hy,hcut,show (1:F)+1 = 0 by decide]
    exact iff_of_false (fun e => hy (cs e)) (fun e => hy (mem_sdiff.mp e).1)

/-- Closure under the parity laws of any family of rows on a labelled set. -/
theorem hit_of_laws (hf : Set.BijOn f ↑S ↑Q) (hr : ∀ i ∈ I, r i ⊆ S)
    (hits : ∀ i ∈ I, Hit Q J bit f (r i)) (hu : U ⊆ S)
    (laws : ∀ P ⊆ S, (∀ i ∈ I, Even (r i ∩ P).card) → Even (U ∩ P).card) :
    Hit Q J bit f U := by
  apply Generated.hit _ hf
  apply (generated_iff hu).mpr
  refine mem_of_laws hr _ ?_ hu laws
  exact fun i hi => (generated_iff (hr i hi)).mp
    ((hits i hi).generated (hr i hi) hf.mapsTo hf.injOn)

end
end EchoParity

namespace Summit
open Finset EchoParity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The seven additions respect all sixteen common parity laws. -/
private theorem extra_patterns : ∀ i ∈ I \ OHOne.keep, ∀ k ∈ range 16,
    Even (row i ∩ OHOne.pattern k).card := by
  decide +kernel

theorem row_laws (i : ℕ) (hi : i ∈ I) (P : Finset ℕ) (hp : P ⊆ D)
    (law : OHOne.Law P) : Even (row i ∩ P).card := by
  by_cases hk : i ∈ OHOne.keep
  · rw [row_eq i hk]
    exact law i hk
  obtain ⟨k,hh,rfl⟩ := OHOne.rigid hp law
  exact extra_patterns i (mem_sdiff.mpr ⟨hi,hk⟩) k hh

/-- The extension from 169 to 176 rows works for every column dictionary
that realizes the retained rows, without any constraint on its size. -/
theorem added_hits {Q J : Finset ℕ} {bit : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f ↑D ↑Q)
    (hits : ∀ i ∈ OHOne.keep, Hit Q J bit f (OHOne.row i)) :
    ∀ i ∈ I, Hit Q J bit f (row i) := by
  intro i hi
  exact hit_of_laws hf (fun _ _ => filter_subset _ _) hits (row_sub i hi) (row_laws i hi)

/-- At the minimum dictionary size the common parity laws characterize
the possible cuts exactly, independently of the choice of columns. -/
theorem hit_iff_laws {Q J : Finset ℕ} {bit : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (budget : J.card ≤ 166) (hf : Set.BijOn f ↑D ↑Q)
    (hits : ∀ i ∈ OHOne.keep, Hit Q J bit f (OHOne.row i))
    {U : Finset ℕ} (hu : U ⊆ D) :
    Hit Q J bit f U ↔ ∀ P ⊆ D, OHOne.Law P → Even (U ∩ P).card := by
  constructor
  · exact fun hit P _ law => (retained budget hf.mapsTo hf.injOn hits).2 P law U hu hit
  exact hit_of_laws hf (fun _ _ => filter_subset _ _) hits hu

end Summit

/-! Transport to arbitrary binary dictionaries and then to the prime labels. -/

namespace Summit.Bridge
open Finset PhaseRows
open scoped Classical

noncomputable section
set_option maxRecDepth 8192 in

/-- The fibre counts ensure a bijection with the required six missing rows. -/
private theorem placement : ∃ f, OHOne.Bij f ∧ OHOne.RightRows f := by
  have hpos : 0 < ∏ j : Fin 16, Nat.factorial (D.filter fun x => OHOne.ca x = j).card :=
    prod_pos fun j _ => Nat.factorial_pos _
  rw [← countGraph D rowset OHOne.ca OHOne.cb OHOne.fiberEq] at hpos
  obtain ⟨g,hg⟩ := card_pos.mp hpos
  obtain ⟨f,hf,he,_⟩ := (mem_filter.mp hg).2
  have hfb : OHOne.Bij f := hf
  exact ⟨f,hfb,(OHOne.equiv hfb).mpr he⟩

variable {Q : Finset ℕ} {a : Finset ℕ → Finset ℕ}
variable {f : ℕ → ℕ} {i : ℕ} {V : Finset ℕ}

private theorem full (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) : D.image f = Q := by
  apply coe_injective
  rw [coe_image]
  exact hf.image_eq

private theorem image_sub (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) (hi : i ∈ I) :
    (row i).image f ⊆ Q := by
  rw [← full hf]
  exact image_mono _ (row_sub i hi)

private def side (Q : Finset ℕ) (a : Finset ℕ → Finset ℕ) (V : Finset ℕ) : Finset ℕ :=
  if (a V).card ≤ 85 then a V else Q \ a V

def Matches (Q : Finset ℕ) (a : Finset ℕ → Finset ℕ) (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) :=
  a V = (row i).image f ∨ a V = Q \ (row i).image f

/-- Exactly one side can have cardinality at most 85. -/
private theorem recover_side (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) (hi : i ∈ I)
    (hv : Matches Q a f i V) : side Q a V = (row i).image f := by
  have hs : ((row i).image f).card ≤ 85 := card_image_le.trans (short_rows i hi)
  unfold side
  rcases hv with hv|hv
  · rw [hv, ite_eq_left hs]
  have hc : Q.card = 171 := by
    rw [← full hf, card_image_of_injOn (show Set.InjOn f (↑D : Set ℕ) from hf.injOn)]
    exact card_range _
  have hn : ¬ (Q \ (row i).image f).card ≤ 85 := by
    rw [card_sdiff_of_subset (image_sub hf hi)]
    omega
  rw [hv, ite_eq_right hn, Finset.sdiff_sdiff_eq_self (image_sub hf hi)]

private theorem mem_image_row (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) (hi : i ∈ I) {x : ℕ} (hx : x ∈ D) :
    f x ∈ (row i).image f ↔ x ∈ row i := by
  constructor
  · intro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    exact hf.injOn (row_sub i hi hy) hx he ▸ hy
  exact mem_image_of_mem f

private theorem unique_masks (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) {m : ℕ → Finset ℕ}
    (hm : ∀ i ∈ I, Matches Q a f i (m i)) : Set.InjOn m (↑I : Set ℕ) := by
  intro i hi j hj he
  have hij : (row i).image f = (row j).image f := by
    rw [← recover_side hf hi (hm i hi), ← recover_side hf hj (hm j hj), he]
  apply distinct_rows hi hj
  ext x
  by_cases hx : x ∈ D
  · rw [← mem_image_row hf hi hx, ← mem_image_row hf hj hx, hij]
  exact iff_of_false (fun h => hx (row_sub i hi h)) (fun h => hx (row_sub j hj h))

def nondeg (Q : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ y ∈ Q, 0 ≤ w y) ∧ 3 ≤ (Q.filter fun y => 0 < w y).card

def reading (Q : Finset ℕ) (w : ℕ → ℝ) (U : Finset ℕ) :=
  (∑ y ∈ Q, if y ∈ U then -w y else w y)^2

private theorem good_pull (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) {w : ℕ → ℝ} (hw : nondeg Q w) :
    good (w ∘ f) := by
  refine ⟨fun x hx => hw.1 _ (hf.mapsTo hx), ?_⟩
  have h := hw.2
  rw [← full hf, filter_image] at h
  exact h.trans card_image_le

private theorem reading_pull (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)) (hi : i ∈ I)
    (hv : Matches Q a f i V) (w : ℕ → ℝ) :
    reading Q w (a V) = (lin (w ∘ f) i)^2 := by
  have h : reading Q w ((row i).image f) = (lin (w ∘ f) i)^2 := by
    unfold reading lin
    rw [← full hf, sum_image (show Set.InjOn f (↑D : Set ℕ) from hf.injOn)]
    apply congrArg (fun z : ℝ => z^2)
    exact sum_congr rfl fun x hx => by simp [mem_image_row hf hi hx]
  rcases hv with hv|hv
  · rw [hv,h]
  rw [hv,← h]
  unfold reading
  rw [← neg_sq (∑ y ∈ Q, if y ∈ (row i).image f then -w y else w y), ← sum_neg_distrib]
  apply congrArg (fun z : ℝ => z^2)
  exact sum_congr rfl fun y hy => by
    by_cases h : y ∈ (row i).image f <;> simp [hy,h]

def Completion (Q J : Finset ℕ) (a : Finset ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ H : Finset (Finset ℕ), H ⊆ J.powerset ∧ H.card = 176 ∧
    (∀ i ∈ OHOne.keep, ∃ V ∈ H,
      a V = (OHOne.row i).image f ∨ a V = Q \ (OHOne.row i).image f) ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, nondeg Q w → nondeg Q v →
      (∀ U ∈ H.erase E, reading Q w (a U) = reading Q v (a U)) → ∀ y ∈ Q, w y = v y

theorem transport {J : Finset ℕ} (h : Robust) (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ))
    (hr' : ∀ i ∈ I, ∃ V ∈ J.powerset, Matches Q a f i V) : Completion Q J a f := by
  choose! m hm' hmatch using hr'
  have inj : Set.InjOn m (↑I : Set ℕ) := unique_masks hf hmatch
  refine ⟨I.image m,?_,?_,?_,?_⟩
  · intro V hV
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hV
    exact hm' i hi
  · rw [card_image_of_injOn inj]
    exact card_range _
  · intro i hi
    have hi' : i ∈ I := range_mono (by decide : 175 ≤ 176) (mem_sdiff.mp hi).1
    refine ⟨m i,mem_image_of_mem _ hi',?_⟩
    have he := hmatch i hi'
    unfold Matches at he
    rw [row_eq i hi] at he
    exact he
  intro E hE w v hw hv he y hy
  obtain ⟨e,he',rfl⟩ := mem_image.mp hE
  obtain ⟨x,hx,rfl⟩ := hf.surjOn hy
  refine h e he' (w ∘ f) (v ∘ f) (good_pull hf hw) (good_pull hf hv) ?_ x hx
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  have hmi : m i ∈ (I.image m).erase (m e) :=
    mem_erase.mpr ⟨fun e' => hne (inj hi he' e'),mem_image_of_mem _ hi⟩
  rw [← reading_pull hf hi (hmatch i hi), ← reading_pull hf hi (hmatch i hi)]
  exact he _ hmi

variable {J : Finset ℕ} {bit : ℕ → ℕ → ℕ}

/-- Every binary dictionary realizing the retained rows admits the same
size completion, without assuming any prescribed prime tests. -/
theorem universal (h : Robust)
    (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ))
    (hits : ∀ i ∈ OHOne.keep, EchoParity.Hit Q J bit f (OHOne.row i)) :
    Completion Q J (EchoParity.cut Q bit) f :=
  transport h hf (Summit.added_hits hf hits)

/-- At most 166 columns force exactly 166, with the six excluded
rows missed automatically. The conclusion is uniform over all placements. -/
theorem threshold (h : Robust) (budget : J.card ≤ 166)
    (hf : Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ))
    (hits : ∀ i ∈ OHOne.keep, EchoParity.Hit Q J bit f (OHOne.row i)) :
    J.card = 166 ∧
    (∀ i ∈ OHOne.I, EchoParity.Hit Q J bit f (OHOne.row i) ↔ i ∉ OHOne.lost) ∧
    Completion Q J (EchoParity.cut Q bit) f :=
  ⟨(EchoParity.retained budget hf.mapsTo hf.injOn hits).1,
    EchoParity.exact_rows budget hf.mapsTo hf.injOn hits, universal h hf hits⟩

private abbrev hit (a : Finset ℕ → Finset ℕ) (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) :=
  a V = (OHOne.row i).image f ∨ a V = rowset \ (OHOne.row i).image f

private def miss (a : Finset ℕ → Finset ℕ) (f : ℕ → ℕ) :=
  OHOne.I.filter fun i => ¬ ∃ V ∈ (range 166).powerset, hit a f i V

private def Results (a : Finset ℕ → Finset ℕ) : Prop :=
  ∃ f, OHOne.Bij f ∧ miss a f = OHOne.lost ∧
    ∃ H : Finset (Finset ℕ), H ⊆ (range 166).powerset ∧ H.card = 176 ∧
      (∀ i ∈ OHOne.I \ miss a f, ∃ V ∈ H, hit a f i V) ∧
      ∀ E ∈ H, ∀ w v : ℕ → ℝ, nondeg rowset w → nondeg rowset v →
        (∀ U ∈ H.erase E, reading rowset w (a U) = reading rowset v (a U)) → ∀ y ∈ rowset, w y = v y

/-- Specialize to the actual prime rows. The four parity classes supply a
placement. Only its retained hits are needed from this point on. -/
private theorem build (h : Robust) : Results JR11Code.cut := by
  obtain ⟨f,hf,hr⟩ := placement
  have hits : ∀ i ∈ OHOne.keep,
      EchoParity.Hit rowset (range 166) PhaseRows.bit f (OHOne.row i) := by
    intro i hi
    exact (hr i (mem_sdiff.mp hi).1).mpr (mem_sdiff.mp hi).2
  obtain ⟨_,lost,finish⟩ := threshold h (le_of_eq (card_range 166)) hf hits
  have hm : miss JR11Code.cut f = OHOne.lost := by
    ext i
    rw [miss,mem_filter]
    change i ∈ OHOne.I ∧ ¬ EchoParity.Hit rowset (range 166) PhaseRows.bit f (OHOne.row i) ↔ _
    by_cases hi : i ∈ OHOne.I
    · simp only [hi,true_and,lost i hi,not_not]
    exact iff_of_false (fun hh => hi hh.1) (fun hh => hi (OHOne.lostSub hh))
  refine ⟨f,hf,hm,?_⟩
  rw [hm]
  exact finish

end
end Summit.Bridge

set_option maxRecDepth 8192 in
open Finset PhaseRows in
theorem Summit.fromRobust (h : Summit.Robust) : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let bij := fun f : ℕ → ℕ => Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)
let hit := fun (f : ℕ → ℕ) i V => cut V = (r i).image f ∨ cut V = Q \ ((r i).image f)
let firstCols := Finset.range 166
let miss := fun f => I.filter fun i => ¬ ∃ V ∈ firstCols.powerset, hit f i V
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
∃ f, bij f ∧ miss f = {30,37,47,103,121,173} ∧
  ∃ H : Finset (Finset ℕ), H ⊆ firstCols.powerset ∧ H.card = 176 ∧
    (∀ i ∈ I \ miss f, ∃ V ∈ H, hit f i V) ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q w → good Q v →
      (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) → ∀ i ∈ Q, w i = v i) := by
  classical
  let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
  let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
  let cut := fun V : Finset ℕ => rowset.filter fun q => Odd (∑ j ∈ V, bit q j)
  dsimp only
  have d : (fun x y : ℕ => Classical.propDecidable (x = y)) = instDecidableEqNat := Subsingleton.elim _ _
  have dF : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  rw [d,dF]
  have fc (p : ℕ → Prop) [hd : DecidablePred p] (X : Finset ℕ) :
      @Finset.filter ℕ p (fun x => Classical.propDecidable (p x)) X = X.filter p := by
    rw [show (fun x => Classical.propDecidable (p x)) = hd from Subsingleton.elim _ _]
  have it {α : Type} (p : Prop) [hd : Decidable p] (x y : α) :
      @ite α p (Classical.propDecidable p) x y = if p then x else y := by
    rw [show Classical.propDecidable p = hd from Subsingleton.elim _ _]
  simp only [fc,it]
  change Summit.Bridge.Results cut
  have hcut : cut = JR11Code.cut := by
    have he : bit = PhaseRows.bit := by
      funext q j
      simp only [bit,nonres,PhaseRows.bit,ite_not]
    dsimp only [cut]
    rw [he]
    rfl
  rw [hcut]
  exact Summit.Bridge.build h
