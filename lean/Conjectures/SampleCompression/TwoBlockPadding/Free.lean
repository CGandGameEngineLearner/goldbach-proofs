import Mathlib
import Conjectures.SampleCompression.TwoBlockPadding.Ramsey

namespace PairAvoid

open Finset
open scoped Classical

variable {I X R : Type} [Fintype I] [Fintype X] [Fintype R]

/-- A finite guessing game. Each player sees all the other symbols.
If the total list budget is smaller than the alphabet, everyone can miss
simultaneously. Swapping a player's symbol with a free one counts errors. -/
theorem avoid (b : I → (I → X) → Finset X) (m : ℕ)
    (size : ∀ i f, (b i f).card ≤ m)
    (locality : ∀ i f g, (∀ j, j ≠ i → f j = g j) → b i f = b i g)
    (room : Fintype.card I * m < Fintype.card X) :
    ∃ f : I → X, ∀ i, f i ∉ b i f := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let bad (i : I) := univ.filter fun f : I → X => f i ∈ b i f
  have count (i : I) : (bad i).card * Fintype.card X ≤
      Fintype.card (I → X) * m := by
    let swap : (I → X) × X → (I → X) × X :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have inv : Function.Involutive swap := by
      rintro ⟨f, x⟩
      simp [swap]
    let pack := fun f => ({f} : Finset (I → X)) ×ˢ b i f
    have map : ∀ p ∈ bad i ×ˢ (univ : Finset X), swap p ∈ univ.biUnion pack := by
      rintro ⟨f, x⟩ h
      have hf := (mem_filter.mp (mem_product.mp h).1).2
      have eq : b i f = b i (Function.update f i x) :=
        locality _ _ _ fun j ne => (Function.update_of_ne ne _ _).symm
      refine mem_biUnion.mpr ⟨Function.update f i x, mem_univ _, ?_⟩
      exact mem_product.mpr ⟨mem_singleton_self _, eq ▸ hf⟩
    calc
      _ = (bad i ×ˢ (univ : Finset X)).card := by rw [card_product, card_univ]
      _ ≤ (univ.biUnion pack).card := card_le_card_of_injOn swap map inv.injective.injOn
      _ ≤ ∑ f, (pack f).card := card_biUnion_le
      _ ≤ ∑ _f : I → X, m := sum_le_sum fun f _ => by
        simpa only [pack, card_product, card_singleton, one_mul] using size i f
      _ = _ := by simp
  by_contra! fail
  have cover : (univ : Finset (I → X)) ⊆ univ.biUnion bad := by
    intro f _
    obtain ⟨i, hi⟩ := fail f
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have bound : Fintype.card (I → X) ≤ ∑ i, (bad i).card := by
    rw [← card_univ]
    exact (card_le_card cover).trans card_biUnion_le
  have : Fintype.card (I → X) * Fintype.card X ≤
      Fintype.card (I → X) * (Fintype.card I * m) := calc
    _ ≤ (∑ i, (bad i).card) * Fintype.card X := Nat.mul_le_mul_right _ bound
    _ = ∑ i, (bad i).card * Fintype.card X := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : I, Fintype.card (I → X) * m := sum_le_sum fun i _ => count i
    _ = _ := by simp [mul_left_comm]
  exact (not_lt_of_ge this) (Nat.mul_lt_mul_of_pos_left room Fintype.card_pos)

/-- Simultaneously exclude collisions and every extra symbol guessed
by any one of a finite collection of rules on the retained symbols. -/
theorem independent (K : R → Finset I) (D : R → (I → X) → Finset X) (m : ℕ)
    (size : ∀ r f, (D r f).card ≤ m)
    (locality : ∀ r f g, (∀ i ∈ K r, f i = g i) → D r f = D r g)
    (room : Fintype.card I * (Fintype.card I + Fintype.card R * m) < Fintype.card X) :
    ∃ f : I → X, Function.Injective f ∧ ∀ r i, i ∉ K r → f i ∉ D r f := by
  classical
  let applicable (i : I) := univ.filter fun r => i ∉ K r
  let b (i : I) (f : I → X) :=
    ((univ.erase i).image f) ∪ (applicable i).biUnion (fun r => D r f)
  have size' (i f) : (b i f).card ≤ Fintype.card I + Fintype.card R * m := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · exact (card_image_le.trans (card_le_univ _))
    · apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _r ∈ applicable i, m := sum_le_sum fun r _ => size r f
        _ = (applicable i).card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right m (card_le_univ _)
  have local' (i f g) (h : ∀ j, j ≠ i → f j = g j) : b i f = b i g := by
    have u (r) (hr : r ∈ applicable i) : D r f = D r g := by
      apply locality
      exact fun j hj => h j (fun eq => (mem_filter.mp hr).2 (eq ▸ hj))
    dsimp only [b]
    rw [image_congr (s := univ.erase i) (f := f) (g := g) (fun j hj => h j (mem_erase.mp hj).1)]
    rw [biUnion_congr rfl u]
  obtain ⟨f, hf⟩ := avoid b _ size' local' room
  refine ⟨f, ?_, ?_⟩
  · intro i j eq
    by_contra ne
    exact hf i (mem_union_left _ (mem_image.mpr ⟨j, mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩, eq.symm⟩))
  · intro r i ni hi
    exact hf i (mem_union_right _
      (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, ni⟩, hi⟩))

end PairAvoid

namespace PairAvoid

open Finset
open scoped Classical

variable {X I J : Type}

/-- Every pair of subcollections gets a short list of guesses. There are
two indexed sets on which no guess names an unselected member of either. -/
theorem twoLists [Fintype I] [Fintype J] [Fintype X] (m : ℕ)
    (g : Finset X → Finset X → Finset X)
    (size : ∀ U V, (g U V).card ≤ m)
    (room : Fintype.card (I ⊕ J) *
      (Fintype.card (I ⊕ J) + Fintype.card (Finset I × Finset J) * m) < Fintype.card X) :
    ∃ (p : I ↪ X) (q : J ↪ X), ∀ (U : Finset I) (V : Finset J),
      (∀ i, p i ∈ g (U.map p) (V.map q) → i ∈ U) ∧
      (∀ j, q j ∈ g (U.map p) (V.map q) → j ∈ V) := by
  classical
  let mask (a : Finset I × Finset J) : Finset (I ⊕ J) :=
    a.1.image Sum.inl ∪ a.2.image Sum.inr
  let out (a : Finset I × Finset J) (f : I ⊕ J → X) :=
    g (a.1.image fun i => f (.inl i)) (a.2.image fun j => f (.inr j))
  have respects (a f d) (h : ∀ i ∈ mask a, f i = d i) : out a f = out a d := by
    dsimp only [out]
    congr 1
    · exact image_congr fun i hi => h _ <| mem_union_left _ (mem_image_of_mem _ hi)
    · exact image_congr fun j hj => h _ <| mem_union_right _ (mem_image_of_mem _ hj)
  obtain ⟨f, inj, avoid⟩ := independent mask out m (fun _ _ => size _ _) respects room
  let p : I ↪ X := ⟨fun i => f (.inl i), fun _ _ h => Sum.inl.inj (inj h)⟩
  let q : J ↪ X := ⟨fun j => f (.inr j), fun _ _ h => Sum.inr.inj (inj h)⟩
  refine ⟨p,q,fun U V => ?_⟩
  have rep : g (U.map p) (V.map q) = out (U,V) f := by rw [map_eq_image, map_eq_image]; rfl
  rw [rep]
  constructor
  · intro i hi
    by_contra no
    exact avoid (U,V) (.inl i) (by simp [mask, no]) hi
  · intro j hj
    by_contra no
    exact avoid (U,V) (.inr j) (by simp [mask, no]) hj

/-- Transfer to arbitrary subsets on each side. -/
def FreeOn (g : Finset X → Finset X → Finset X) (A B : Finset X) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ B, ∀ x ∈ g U V, (x ∈ A → x ∈ U) ∧ (x ∈ B → x ∈ V)

theorem lift_sub (p : I ↪ X) {S : Finset I} {U : Finset X} (h : U ⊆ S.map p) :
    ∃ P ⊆ S, P.map p = U := by
  refine ⟨S.filter (fun i => p i ∈ U), filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (h hx)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩

/-- Product Ramsey for the two sides, allowing different retained counts. -/
theorem rectangle (a b L : ℕ) :
    ∃ i j : ℕ, ∀ c : Finset (Fin i) → Finset (Fin j) → Bool,
      ∃ (U : Finset (Fin i)) (V : Finset (Fin j)) (d : Bool),
        U.card = L ∧ V.card = L ∧
        ∀ P ∈ U.powersetCard a, ∀ Q ∈ V.powersetCard b, c P Q = d := by
  classical
  obtain ⟨i, hi⟩ := PairRamsey.homogeneous a L (Fintype.card Bool)
  let R := Finset (Fin i) → Bool
  obtain ⟨j, hj⟩ := PairRamsey.homogeneous b L (Fintype.card R)
  refine ⟨i, j, fun c => ?_⟩
  let e := Fintype.equivFin R
  let d := Fintype.equivFin Bool
  obtain ⟨V,hV,y,hy⟩ := hj (fun Q => e fun P => c P Q)
  obtain ⟨U,hU,x,hx⟩ := hi (fun P => d (e.symm y P))
  refine ⟨U,V,d.symm x,hU,hV,?_⟩
  intro P hp Q hq
  have eq : (fun T => c T Q) = e.symm y := e.eq_symm_apply.mpr (hy _ hq)
  exact (congrFun eq P).trans (d.eq_symm_apply.mpr (hx _ hp))

/-- Given a total size k, homogenize all splits with left size below t.
Only finitely many ordinary rectangular selections are needed. -/
theorem levels (k t a b : ℕ) :
    ∃ i j : ℕ, ∀ c : Finset (Fin i) → Finset (Fin j) → Bool,
      ∃ (U : Finset (Fin i)) (V : Finset (Fin j)) (d : ℕ → Bool),
        U.card = a ∧ V.card = b ∧
        ∀ P ⊆ U, ∀ Q ⊆ V, P.card + Q.card = k → P.card < t → c P Q = d P.card := by
  classical
  induction t generalizing a b with
  | zero =>
    exact ⟨a,b,fun _ => ⟨univ,univ,fun _ => false,by simp,by simp,
      fun P _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ t ih =>
    obtain ⟨m,n,step⟩ := rectangle t (k-t) (max a b)
    obtain ⟨i,j,recur⟩ := ih m n
    refine ⟨i,j,fun c => ?_⟩
    obtain ⟨A,B,d,ha,hb,before⟩ := recur c
    let u := (A.orderEmbOfFin ha).toEmbedding
    let v := (B.orderEmbOfFin hb).toEmbedding
    obtain ⟨L,R,z,hl,hr,same⟩ := step fun P Q => c (P.map u) (Q.map v)
    obtain ⟨U,hu,lenU⟩ := exists_subset_card_eq (show a ≤ L.card by omega)
    obtain ⟨V,hv,lenV⟩ := exists_subset_card_eq (show b ≤ R.card by omega)
    refine ⟨U.map u,V.map v,fun x => if x = t then z else d x,
      (card_map _).trans lenU,(card_map _).trans lenV,?_⟩
    intro P hp Q hq total lt
    dsimp only
    split
    · obtain ⟨P',p,rfl⟩ := lift_sub u hp
      obtain ⟨Q',q,rfl⟩ := lift_sub v hq
      simp only [card_map] at *
      exact same _ (mem_powersetCard.mpr ⟨p.trans hu,by omega⟩)
        _ (mem_powersetCard.mpr ⟨q.trans hv,by omega⟩)
    · apply before P _ Q _ total (by omega)
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_map.mp (hp hx)
        exact A.orderEmbOfFin_mem ha i
      · intro y hy
        obtain ⟨j,_,rfl⟩ := mem_map.mp (hq hy)
        exact B.orderEmbOfFin_mem hb j

/-- A linear room bound buys both freedom from bounded guesses and a
homogeneous rectangle. The constant does not depend on the guesses. -/
theorem free_levels (k L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (X : Type) [Fintype X] (m : ℕ),
      C * (m+1) < Fintype.card X →
      ∀ (g : Finset X → Finset X → Finset X), (∀ U V, (g U V).card ≤ m) →
      ∀ c : Finset X → Finset X → Bool, ∃ (U V : Finset X) (d : ℕ → Bool),
        U.card = L ∧ V.card = L ∧ FreeOn g U V ∧
        ∀ P ⊆ U, ∀ Q ⊆ V, P.card + Q.card = k → c P Q = d P.card := by
  classical
  obtain ⟨i,j,R⟩ := levels k (k+1) L L
  let D := Fintype.card (Fin i ⊕ Fin j)
  let E := Fintype.card (Finset (Fin i) × Finset (Fin j))
  refine ⟨D * (D+E)+1, Nat.succ_pos _, ?_⟩
  intro X _ m room g size c
  have h : D * (D + E * m) < Fintype.card X := by
    apply lt_of_le_of_lt _ room
    nlinarith [Nat.zero_le (D*D*m)]
  obtain ⟨p,q,hfree⟩ := twoLists m g size h
  obtain ⟨U,V,d,hU,hV,mono⟩ := R (fun P Q => c (P.map p) (Q.map q))
  refine ⟨U.map p,V.map q,d,(card_map _).trans hU,(card_map _).trans hV,?_,?_⟩
  · intro A hA B hB x hx
    obtain ⟨P,_,rfl⟩ := lift_sub p hA
    obtain ⟨Q,_,rfl⟩ := lift_sub q hB
    constructor
    · rintro h
      obtain ⟨u,_,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨u,(hfree P Q).1 u hx,rfl⟩
    · rintro h
      obtain ⟨v,_,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨v,(hfree P Q).2 v hx,rfl⟩
  · intro A hA B hB sum
    obtain ⟨P,hP,rfl⟩ := lift_sub p hA
    obtain ⟨Q,hQ,rfl⟩ := lift_sub q hB
    rw [card_map,card_map] at sum
    rw [card_map]
    exact mono _ hP _ hQ sum (by omega)

end PairAvoid
