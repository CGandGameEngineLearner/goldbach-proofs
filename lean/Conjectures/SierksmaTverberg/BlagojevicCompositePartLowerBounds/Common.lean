import Mathlib

/-!
# Shared chain and cochain foundations for Blagojevic-Blagojevic composite Tverberg bounds

Provides:
- `ElemAb p α := Fin α → ZMod p`
- Universal simplicial boundary `simpDiff` and `simpDiff_comp_simpDiff = 0`
- Homogeneous bar chains `BarChain` over `ZMod p`
- Abstract simplicial complexes `SimpComplex` and ordered chains `OrdChain`, `ReducedAcyclic`
- Continuous singular simplices `SingSimplex` and singular chains `SingChain`
- Diagonal simplicial product `DChain`, cochains `DCochain`, Alexander-Whitney cup `dCup`,
  Leibniz rule `dCobdry_dCup`, and relative-cup patching `relCupPatch`
- Graded tensor complex `TensorChain` with Koszul signs `tensorDiff`
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-- Elementary abelian group `(ZMod p)^α`. -/
abbrev ElemAb (p α : ℕ) := Fin α → ZMod p

/-! ### Universal simplicial face deletion and `d ∘ d = 0` -/

/-- Delete coordinate `i` from a `(k + 2)`-tuple. -/
def faceTuple {α : Type*} {k : ℕ} (i : Fin (k + 2)) (t : Fin (k + 2) → α) :
    Fin (k + 1) → α :=
  t ∘ i.succAbove

lemma succAbove_succAbove_simplicial {k : ℕ} (i j : Fin (k + 2)) (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
  funext x
  ext
  change (j.succ.succAbove (i.succAbove x)).val = (i.castSucc.succAbove (j.succAbove x)).val
  have hij : i.val ≤ j.val := h
  by_cases hxi : x.castSucc < i
  · have hxj : x.castSucc < j := lt_of_lt_of_le hxi h
    have h1 : (i.succAbove x).castSucc < j.succ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hxi]
      simp only [Fin.lt_iff_val_lt_val, Fin.val_castSucc, Fin.val_succ] at hxi ⊢
      omega
    have h2 : (j.succAbove x).castSucc < i.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hxj]
      simp only [Fin.lt_iff_val_lt_val, Fin.val_castSucc] at hxi ⊢
      exact hxi
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ hxi,
      Fin.succAbove_of_castSucc_lt _ _ h2, Fin.succAbove_of_castSucc_lt _ _ hxj]
  · have hix : i ≤ x.castSucc := not_lt.mp hxi
    by_cases hxj : x.castSucc < j
    · have h1 : (i.succAbove x).castSucc < j.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ hix]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hxj ⊢
        omega
      have h2 : i.castSucc ≤ (j.succAbove x).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hxj]
        simp only [Fin.le_def, Fin.val_castSucc] at hix ⊢
        exact hix
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ hix,
        Fin.succAbove_of_le_castSucc _ _ h2, Fin.succAbove_of_castSucc_lt _ _ hxj]
      simp
    · have hjx : j ≤ x.castSucc := not_lt.mp hxj
      have h1 : j.succ ≤ (i.succAbove x).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ hix]
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hjx ⊢
        omega
      have h2 : i.castSucc ≤ (j.succAbove x).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ hjx]
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hix ⊢
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hix,
        Fin.succAbove_of_le_castSucc _ _ h2, Fin.succAbove_of_le_castSucc _ _ hjx]

lemma faceTuple_faceTuple {α : Type*} {k : ℕ} (i j : Fin (k + 2)) (h : i ≤ j)
    (t : Fin (k + 3) → α) :
    faceTuple i (faceTuple j.succ t) = faceTuple j (faceTuple i.castSucc t) := by
  unfold faceTuple
  rw [Function.comp_assoc, Function.comp_assoc, succAbove_succAbove_simplicial i j h]

/-- Universal simplicial boundary operator on `Finsupp` chains over `ZMod p`. -/
def simpDiff {p : ℕ} {T : ℕ → Type*}
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k) (k : ℕ) :
    (T (k + 1) →₀ ZMod p) →ₗ[ZMod p] (T k →₀ ZMod p) :=
  Finsupp.linearCombination (ZMod p) fun s =>
    ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) • Finsupp.single (face i s) (1 : ZMod p)

lemma simpDiff_single {p : ℕ} {T : ℕ → Type*}
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k) (k : ℕ) (s : T (k + 1)) :
    simpDiff (p := p) face k (Finsupp.single s 1) =
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) • Finsupp.single (face i s) (1 : ZMod p) := by
  simp [simpDiff]

lemma simpDiff_comp_simpDiff {p : ℕ} {T : ℕ → Type*}
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k)
    (hface : ∀ {k} (i j : Fin (k + 2)), i ≤ j → ∀ s : T (k + 2),
      face i (face j.succ s) = face j (face i.castSucc s))
    (k : ℕ) :
    (simpDiff (p := p) face k).comp (simpDiff (p := p) face (k + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    simpDiff_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S1 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun x => x.1 ≤ x.2.castSucc
  let S2 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun x => ¬ (x.1 ≤ x.2.castSucc)
  have hpart : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S1 ∪ S2 := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, S1, S2, Finset.mem_filter, true_and, true_iff]
    exact Classical.em _
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  rw [hpart, Finset.sum_union hdisj]
  have hmatch :
      ∑ x ∈ S2, (((-1 : ZMod p) ^ x.1.val) * ((-1 : ZMod p) ^ x.2.val)) •
          Finsupp.single (face x.2 (face x.1 s)) (1 : ZMod p) =
      ∑ x ∈ S1, -(((((-1 : ZMod p) ^ x.1.val) * ((-1 : ZMod p) ^ x.2.val)) •
          Finsupp.single (face x.2 (face x.1 s)) (1 : ZMod p))) := by
    refine Finset.sum_nbij
      (fun x : Fin (k + 3) × Fin (k + 2) =>
        (x.2.castSucc, ⟨x.1.val - 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro x hx
      have hgt : x.2.val < x.1.val := by
        have h1 := (Finset.mem_filter.mp hx).2
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, not_le] at h1
        exact h1
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_iff_val_le_val, Fin.val_castSucc]
      omega
    · intro x hx y hy hxy
      have hxgt : x.2.val < x.1.val := by
        have h1 := (Finset.mem_filter.mp hx).2
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, not_le] at h1
        exact h1
      have hygt : y.2.val < y.1.val := by
        have h1 := (Finset.mem_filter.mp hy).2
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, not_le] at h1
        exact h1
      have h1 : x.2 = y.2 := Fin.castSucc_injective _ (congrArg Prod.fst hxy)
      have h2 : x.1.val - 1 = y.1.val - 1 := congrArg (fun z => z.2.val) hxy
      exact Prod.ext (Fin.ext (by omega)) h1
    · intro y hy
      have hle : y.1.val ≤ y.2.val := by
        have h1 := (Finset.mem_filter.mp hy).2
        simpa only [Fin.le_def, Fin.val_castSucc] using h1
      have hy2 : y.2.val < k + 2 := y.2.isLt
      refine ⟨(y.2.succ, ⟨y.1.val, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hbad
        have hbad' : y.2.val + 1 ≤ y.1.val := by
          simpa only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] using hbad
        omega
      · ext <;> simp
    · intro x hx
      have hgt : x.2.val < x.1.val := by
        have h1 := (Finset.mem_filter.mp hx).2
        simp only [Fin.le_def, Fin.val_castSucc, not_le] at h1
        exact h1
      let j : Fin (k + 2) := ⟨x.1.val - 1, by omega⟩
      have hj : j.succ = x.1 := Fin.ext (by simp [j]; omega)
      have hij : x.2 ≤ j := by
        simp only [Fin.le_def, j]
        omega
      have hf : face x.2 (face x.1 s) = face j (face x.2.castSucc s) := by
        rw [← hj]
        exact hface x.2 j hij s
      rw [hf, ← neg_smul]
      congr 1
      change (-1 : ZMod p) ^ x.1.val * (-1 : ZMod p) ^ x.2.val =
        -((-1 : ZMod p) ^ x.2.val * (-1 : ZMod p) ^ (x.1.val - 1))
      have hx1 : x.1.val = (x.1.val - 1) + 1 := by omega
      conv_lhs => rw [hx1, pow_succ]
      ring
  rw [hmatch, Finset.sum_neg_distrib, add_neg_cancel]

/-- Universal augmentation on `0`-chains over `ZMod p`. -/
def simpAug (p : ℕ) (T0 : Type*) : (T0 →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) fun _ => (1 : ZMod p)

lemma simpAug_single (p : ℕ) {T0 : Type*} (s : T0) :
    simpAug p T0 (Finsupp.single s 1) = 1 := by
  simp [simpAug]

lemma simpAug_comp_simpDiff {p : ℕ} {T : ℕ → Type*}
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k) :
    (simpAug p (T 0)).comp (simpDiff (p := p) face 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp [simpDiff_single, simpAug_single, Fin.sum_univ_two]

/-! ### Bar complex `BarChain p G k` -/

abbrev BarTuple (G : Type*) (k : ℕ) := Fin (k + 1) → G
abbrev BarChain (p : ℕ) (G : Type*) (k : ℕ) := BarTuple G k →₀ ZMod p

def barFace {G : Type*} {k : ℕ} (i : Fin (k + 2)) (t : BarTuple G (k + 1)) : BarTuple G k :=
  faceTuple i t

def barDiff (p : ℕ) (G : Type*) (k : ℕ) :
    BarChain p G (k + 1) →ₗ[ZMod p] BarChain p G k :=
  simpDiff (p := p) (T := BarTuple G) (barFace (G := G)) k

lemma barDiff_comp (p : ℕ) (G : Type*) (k : ℕ) :
    (barDiff p G k).comp (barDiff p G (k + 1)) = 0 :=
  simpDiff_comp_simpDiff (T := BarTuple G) (barFace (G := G))
    (fun i j h s => faceTuple_faceTuple i j h s) k

def barAug (p : ℕ) (G : Type*) : BarChain p G 0 →ₗ[ZMod p] ZMod p :=
  simpAug p (BarTuple G 0)

lemma barAug_comp_barDiff (p : ℕ) (G : Type*) :
    (barAug p G).comp (barDiff p G 0) = 0 :=
  simpAug_comp_simpDiff (T := BarTuple G) (barFace (G := G))

/-- Left translation action of additive monoid `G` on `BarTuple G k`. -/
def barTupleShift {G : Type*} [Add G] {k : ℕ} (g : G) (t : BarTuple G k) : BarTuple G k :=
  fun i => g + t i

/-- Left translation action of `G` on `BarChain p G k`. -/
def barAction (p : ℕ) {G : Type*} [Add G] (k : ℕ) (g : G) :
    BarChain p G k →ₗ[ZMod p] BarChain p G k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (barTupleShift g)

lemma barAction_comp_barDiff (p : ℕ) {G : Type*} [Add G] (k : ℕ) (g : G) :
    (barAction p k g).comp (barDiff p G k) = (barDiff p G k).comp (barAction p (k + 1) g) := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp [barAction, barDiff, simpDiff_single, map_sum, barFace, faceTuple]
  rfl

lemma barAug_comp_barAction (p : ℕ) {G : Type*} [Add G] (g : G) :
    (barAug p G).comp (barAction p 0 g) = barAug p G := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp [barAug, barAction, simpAug_single]

/-- Front `(a + 1)`-tuple of an `(n + 1)`-tuple (`a ≤ n`). -/
def barFront {G : Type*} (a : ℕ) {n : ℕ} (h : a ≤ n) (t : BarTuple G n) : BarTuple G a :=
  fun i => t ⟨i.val, by omega⟩

/-- Back `(b + 1)`-tuple of an `(n + 1)`-tuple starting at index `a` (`a + b = n`). -/
def barBack {G : Type*} (a b : ℕ) {n : ℕ} (h : a + b = n) (t : BarTuple G n) : BarTuple G b :=
  fun j => t ⟨a + j.val, by omega⟩

/-! ### Abstract simplicial complexes and ordered chains `OrdChain` -/

/-- Abstract finite-face simplicial complex on vertex type `V`. -/
structure SimpComplex (V : Type*) where
  IsFace : Finset V → Prop
  nonempty_of_isFace : ∀ {s}, IsFace s → s.Nonempty
  down_closed : ∀ {s t}, IsFace t → s ⊆ t → s.Nonempty → IsFace s

/-- Induced subcomplex of `K` on vertex subset `U`. -/
def SimpComplex.induced {V : Type*} (K : SimpComplex V) (U : Set V) : SimpComplex V where
  IsFace s := K.IsFace s ∧ (s : Set V) ⊆ U
  nonempty_of_isFace h := K.nonempty_of_isFace h.1
  down_closed ht hst hs := ⟨K.down_closed ht.1 hst hs, (Finset.coe_subset.mpr hst).trans ht.2⟩

/-- `K` is `G`-invariant under an additive action on `V`. -/
def SimpComplex.IsInvariant {G V : Type*} [AddMonoid G] [AddAction G V] (K : SimpComplex V) : Prop :=
  ∀ (g : G) (s : Finset V), K.IsFace s → K.IsFace (s.image (g +ᵥ ·))

abbrev OrdTuple (V : Type*) (k : ℕ) := Fin (k + 1) → V
abbrev OrdChain (p : ℕ) (V : Type*) (k : ℕ) := OrdTuple V k →₀ ZMod p

def ordFace {V : Type*} {k : ℕ} (i : Fin (k + 2)) (t : OrdTuple V (k + 1)) : OrdTuple V k :=
  faceTuple i t

def ordDiff (p : ℕ) (V : Type*) (k : ℕ) :
    OrdChain p V (k + 1) →ₗ[ZMod p] OrdChain p V k :=
  simpDiff (p := p) (T := OrdTuple V) (ordFace (V := V)) k

lemma ordDiff_comp (p : ℕ) (V : Type*) (k : ℕ) :
    (ordDiff p V k).comp (ordDiff p V (k + 1)) = 0 :=
  simpDiff_comp_simpDiff (T := OrdTuple V) (ordFace (V := V))
    (fun i j h s => faceTuple_faceTuple i j h s) k

def ordAug (p : ℕ) (V : Type*) : OrdChain p V 0 →ₗ[ZMod p] ZMod p :=
  simpAug p (OrdTuple V 0)

lemma ordAug_comp_ordDiff (p : ℕ) (V : Type*) :
    (ordAug p V).comp (ordDiff p V 0) = 0 :=
  simpAug_comp_simpDiff (T := OrdTuple V) (ordFace (V := V))

def ordAction (p : ℕ) {G V : Type*} [AddMonoid G] [AddAction G V] (k : ℕ) (g : G) :
    OrdChain p V k →ₗ[ZMod p] OrdChain p V k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) fun t i => g +ᵥ t i

lemma ordAction_comp_ordDiff (p : ℕ) {G V : Type*} [AddMonoid G] [AddAction G V] (k : ℕ) (g : G) :
    (ordAction p k g).comp (ordDiff p V k) = (ordDiff p V k).comp (ordAction p (k + 1) g) := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp [ordAction, ordDiff, simpDiff_single, map_sum, ordFace, faceTuple]
  rfl

lemma ordAug_comp_ordAction (p : ℕ) {G V : Type*} [AddMonoid G] [AddAction G V] (g : G) :
    (ordAug p V).comp (ordAction p 0 g) = ordAug p V := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp [ordAug, ordAction, simpAug_single]

/-- An ordered tuple `t` lies in `K` if its vertex set is a face of `K`. -/
def OrdTupleIn {V : Type*} (K : SimpComplex V) {k : ℕ} (t : OrdTuple V k) : Prop :=
  K.IsFace (Finset.univ.image t)

/-- An ordered chain `c` is supported in `K`. -/
def OrdChainIn {p : ℕ} {V : Type*} (K : SimpComplex V) {k : ℕ} (c : OrdChain p V k) : Prop :=
  ∀ t ∈ c.support, OrdTupleIn K t

lemma ordChainIn_zero {p : ℕ} {V : Type*} (K : SimpComplex V) {k : ℕ} :
    OrdChainIn (p := p) K (0 : OrdChain p V k) := by
  intro t ht
  simp at ht

lemma ordChainIn_add {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    {c1 c2 : OrdChain p V k} (h1 : OrdChainIn K c1) (h2 : OrdChainIn K c2) :
    OrdChainIn K (c1 + c2) := by
  intro t ht
  rcases Finset.mem_union.mp (Finsupp.support_add ht) with h | h
  · exact h1 t h
  · exact h2 t h

lemma ordChainIn_smul {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    (a : ZMod p) {c : OrdChain p V k} (hc : OrdChainIn K c) :
    OrdChainIn K (a • c) := by
  intro t ht
  exact hc t (Finsupp.support_smul ht)

lemma ordChainIn_single {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    {t : OrdTuple V k} (ht : OrdTupleIn K t) (a : ZMod p) :
    OrdChainIn K (Finsupp.single t a : OrdChain p V k) := by
  intro s hs
  have heq : s = t := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
  exact heq ▸ ht

lemma ordTupleIn_face {V : Type*} {K : SimpComplex V} {k : ℕ}
    {t : OrdTuple V (k + 1)} (ht : OrdTupleIn K t) (i : Fin (k + 2)) :
    OrdTupleIn K (ordFace i t) := by
  apply K.down_closed ht
  · intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨i.succAbove j, Finset.mem_univ _, rfl⟩
  · exact ⟨ordFace i t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

lemma ordChainIn_ordDiff {p : ℕ} {V : Type*} {K : SimpComplex V} {k : ℕ}
    {c : OrdChain p V (k + 1)} (hc : OrdChainIn K c) :
    OrdChainIn K (ordDiff p V k c) := by
  rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  have hsum : ∀ s : Finset (OrdTuple V (k + 1)), (∀ t ∈ s, OrdTupleIn K t) →
      OrdChainIn K (∑ t ∈ s, ordDiff p V k (Finsupp.single t (c t))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using ordChainIn_zero K
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine ordChainIn_add ?_ (ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)))
      rw [← mul_one (c a), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      apply ordChainIn_smul
      rw [ordDiff, simpDiff_single]
      have hfin : ∀ S : Finset (Fin (k + 2)),
          OrdChainIn K (∑ i ∈ S, ((-1 : ZMod p) ^ i.val) •
            Finsupp.single (ordFace i a) (1 : ZMod p)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using ordChainIn_zero K
        | insert i S hi ihS =>
          rw [Finset.sum_insert hi]
          exact ordChainIn_add
            (ordChainIn_smul _ (ordChainIn_single (ordTupleIn_face (hs a (Finset.mem_insert_self _ _)) i) 1))
            ihS
      exact hfin Finset.univ
  exact hsum c.support hc

lemma ordChainIn_mono {p : ℕ} {V : Type*} {K1 K2 : SimpComplex V} {k : ℕ}
    (hle : ∀ s, K1.IsFace s → K2.IsFace s) {c : OrdChain p V k} (hc : OrdChainIn K1 c) :
    OrdChainIn K2 c :=
  fun t ht => hle _ (hc t ht)

/-- Reduced acyclicity of `K` in homological degree `k` over `ZMod p`. -/
def ReducedAcyclic (p : ℕ) {V : Type*} (K : SimpComplex V) : ℕ → Prop
  | 0 => ∀ c : OrdChain p V 0, OrdChainIn K c → ordAug p V c = 0 →
      ∃ b : OrdChain p V 1, OrdChainIn K b ∧ ordDiff p V 0 b = c
  | k + 1 => ∀ c : OrdChain p V (k + 1), OrdChainIn K c → ordDiff p V k c = 0 →
      ∃ b : OrdChain p V (k + 2), OrdChainIn K b ∧ ordDiff p V (k + 1) b = c

/-! ### Continuous singular simplices `SingSimplex` and `SingChain` -/

abbrev StdSimplex (k : ℕ) := stdSimplex ℝ (Fin (k + 1))

/-- Face inclusion `Δ^k → Δ^{k+1}` inserting `0` at index `i`. -/
def stdFaceMap {k : ℕ} (i : Fin (k + 2)) : C(StdSimplex k, StdSimplex (k + 1)) where
  toFun w := ⟨Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) w.val, by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [w.property.1 x]
    · simp [Fin.sum_univ_succAbove _ i, w.property.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using (continuous_const : Continuous fun _ : StdSimplex k => (0 : ℝ))
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply x).comp continuous_subtype_val

lemma stdFaceMap_comp_simplicial {k : ℕ} (i j : Fin (k + 2)) (h : i ≤ j) :
    (stdFaceMap j.succ).comp (stdFaceMap i) = (stdFaceMap i.castSucc).comp (stdFaceMap j) := by
  ext w m
  change Fin.insertNth (α := fun _ => ℝ) j.succ (0 : ℝ)
      (Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) w.val) m =
    Fin.insertNth (α := fun _ => ℝ) i.castSucc (0 : ℝ)
      (Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) w.val) m
  by_cases hm1 : m = i.castSucc
  · subst hm1
    have hprev : j.succ.succAbove i = i.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      exact Nat.lt_succ_of_le h
    rw [Fin.insertNth_apply_same, ← hprev, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hm1
    rw [Fin.insertNth_apply_succAbove]
    by_cases hx : x = j
    · subst x
      have hjs : i.castSucc.succAbove j = j.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        exact h
      rw [hjs, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [Fin.insertNth_apply_succAbove]
      have hcomp := congrFun (succAbove_succAbove_simplicial i j h) y
      dsimp only [Function.comp_apply] at hcomp
      rw [← hcomp, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Front inclusion `Δ^a → Δ^n` (`a ≤ n`). -/
def stdFrontMap (a : ℕ) {n : ℕ} (h : a ≤ n) : C(StdSimplex a, StdSimplex n) where
  toFun w := ⟨fun j => if hj : j.val ≤ a then w.val ⟨j.val, by omega⟩ else 0, by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact w.property.1 _
      · exact le_rfl
    · have hsum :
          (∑ j : Fin (n + 1), if hj : j.val ≤ a then w.val ⟨j.val, by omega⟩ else 0) =
          ∑ i : Fin (a + 1), w.val i := by
        have hsub :
            (∑ j : Fin (n + 1), if hj : j.val ≤ a then w.val ⟨j.val, by omega⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ a),
              if hj : j.val ≤ a then w.val ⟨j.val, by omega⟩ else 0 := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hnot
          have hgt : ¬ (j.val ≤ a) := by simpa using hnot
          exact dif_neg hgt
        rw [hsub]
        refine Finset.sum_bij (fun j hj => ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 _ j2 _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
        · intro i _
          refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ i.isLt
        · intro j hj
          have hle : j.val ≤ a := (Finset.mem_filter.mp hj).2
          exact dif_pos hle
      rw [hsum, w.property.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    split_ifs
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const

/-- Back inclusion `Δ^b → Δ^n` starting at index `a` (`a + b = n`). -/
def stdBackMap (a b : ℕ) {n : ℕ} (h : a + b = n) : C(StdSimplex b, StdSimplex n) where
  toFun w := ⟨fun j => if hj : a ≤ j.val then w.val ⟨j.val - a, by omega⟩ else 0, by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact w.property.1 _
      · exact le_rfl
    · have hsum :
          (∑ j : Fin (n + 1), if hj : a ≤ j.val then w.val ⟨j.val - a, by omega⟩ else 0) =
          ∑ i : Fin (b + 1), w.val i := by
        have hsub :
            (∑ j : Fin (n + 1), if hj : a ≤ j.val then w.val ⟨j.val - a, by omega⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => a ≤ j.val),
              if hj : a ≤ j.val then w.val ⟨j.val - a, by omega⟩ else 0 := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hnot
          have hlt : ¬ (a ≤ j.val) := by simpa using hnot
          exact dif_neg hlt
        rw [hsub]
        refine Finset.sum_bij (fun j _ => ⟨j.val - a, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 h12
          have h1 : a ≤ j1.val := (Finset.mem_filter.mp hj1).2
          have h2 : a ≤ j2.val := (Finset.mem_filter.mp hj2).2
          have hv : j1.val - a = j2.val - a := congrArg Fin.val h12
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨a + i.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_add_right a i.val
        · intro j hj
          have hge : a ≤ j.val := (Finset.mem_filter.mp hj).2
          exact dif_pos hge
      rw [hsum, w.property.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    split_ifs
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const

/-- Continuous singular `k`-simplex in `X`. -/
abbrev SingSimplex (k : ℕ) (X : Type*) [TopologicalSpace X] := C(StdSimplex k, X)
abbrev SingChain (p : ℕ) (X : Type*) [TopologicalSpace X] (k : ℕ) := SingSimplex k X →₀ ZMod p

def singFace {X : Type*} [TopologicalSpace X] {k : ℕ} (i : Fin (k + 2))
    (s : SingSimplex (k + 1) X) : SingSimplex k X :=
  s.comp (stdFaceMap i)

lemma singFace_singFace {X : Type*} [TopologicalSpace X] {k : ℕ}
    (i j : Fin (k + 2)) (h : i ≤ j) (s : SingSimplex (k + 2) X) :
    singFace i (singFace j.succ s) = singFace j (singFace i.castSucc s) := by
  unfold singFace
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, stdFaceMap_comp_simplicial i j h]

def singDiff (p : ℕ) (X : Type*) [TopologicalSpace X] (k : ℕ) :
    SingChain p X (k + 1) →ₗ[ZMod p] SingChain p X k :=
  simpDiff (p := p) (T := fun m => SingSimplex m X) (singFace (X := X)) k

lemma singDiff_comp (p : ℕ) (X : Type*) [TopologicalSpace X] (k : ℕ) :
    (singDiff p X k).comp (singDiff p X (k + 1)) = 0 :=
  simpDiff_comp_simpDiff (T := fun m => SingSimplex m X) (singFace (X := X))
    (fun i j h s => singFace_singFace i j h s) k

def singAug (p : ℕ) (X : Type*) [TopologicalSpace X] :
    SingChain p X 0 →ₗ[ZMod p] ZMod p :=
  simpAug p (SingSimplex 0 X)

lemma singAug_comp_singDiff (p : ℕ) (X : Type*) [TopologicalSpace X] :
    (singAug p X).comp (singDiff p X 0) = 0 :=
  simpAug_comp_simpDiff (T := fun m => SingSimplex m X) (singFace (X := X))

/-- Pushforward of singular chains along a continuous map. -/
def singMap (p : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) : SingChain p X k →ₗ[ZMod p] SingChain p Y k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) fun s => f.comp s

lemma singMap_comp_singDiff (p : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) :
    (singMap p f k).comp (singDiff p X k) = (singDiff p Y k).comp (singMap p f (k + 1)) := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp [singMap, singDiff, simpDiff_single, map_sum, singFace, ContinuousMap.comp_assoc]

lemma singAug_comp_singMap (p : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (singAug p Y).comp (singMap p f 0) = singAug p X := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp [singAug, singMap, simpAug_single]

/-- Action of `G` on `SingSimplex k X` via `ContinuousConstVAdd G X`. -/
def singSimplexShift {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {k : ℕ} (g : G) (s : SingSimplex k X) : SingSimplex k X :=
  ⟨fun w => g +ᵥ s w, (continuous_const_vadd g).comp s.continuous⟩

def singAction (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] (k : ℕ) (g : G) :
    SingChain p X k →ₗ[ZMod p] SingChain p X k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (singSimplexShift g)

lemma singAction_comp_singDiff (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] (k : ℕ) (g : G) :
    (singAction p k g).comp (singDiff p X k) = (singDiff p X k).comp (singAction p (k + 1) g) := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp [singAction, singDiff, simpDiff_single, map_sum, singFace, singSimplexShift]
  rfl

/-- Singular simplex with image contained in `S`. -/
def SingSimplexIn {X : Type*} [TopologicalSpace X] (S : Set X) {k : ℕ}
    (s : SingSimplex k X) : Prop :=
  Set.range s ⊆ S

/-- Singular chain supported on simplices inside `S`. -/
def SingChainIn {p : ℕ} {X : Type*} [TopologicalSpace X] (S : Set X) {k : ℕ}
    (c : SingChain p X k) : Prop :=
  ∀ s ∈ c.support, SingSimplexIn S s

/-- Singular simplex whose image has pairwise distance `< η`. -/
def SingSimplexSmall {X : Type*} [PseudoMetricSpace X] (η : ℝ) {k : ℕ}
    (s : SingSimplex k X) : Prop :=
  ∀ x y : StdSimplex k, dist (s x) (s y) < η

/-- Singular chain supported on `η`-small simplices. -/
def SingChainSmall {p : ℕ} {X : Type*} [PseudoMetricSpace X] (η : ℝ) {k : ℕ}
    (c : SingChain p X k) : Prop :=
  ∀ s ∈ c.support, SingSimplexSmall η s

/-! ### Diagonal simplicial product `DChain`, `DCochain`, `dCup`, `dCobdry_dCup`, `relCupPatch` -/

abbrev DSimplex (G X : Type*) [TopologicalSpace X] (k : ℕ) := BarTuple G k × SingSimplex k X
abbrev DChain (p : ℕ) (G X : Type*) [TopologicalSpace X] (k : ℕ) := DSimplex G X k →₀ ZMod p
abbrev DCochain (p : ℕ) (G X : Type*) [TopologicalSpace X] (k : ℕ) := DSimplex G X k → ZMod p

def dFace {G X : Type*} [TopologicalSpace X] {k : ℕ} (i : Fin (k + 2))
    (σ : DSimplex G X (k + 1)) : DSimplex G X k :=
  (barFace i σ.1, singFace i σ.2)

lemma dFace_dFace {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (i j : Fin (k + 2)) (h : i ≤ j) (σ : DSimplex G X (k + 2)) :
    dFace i (dFace j.succ σ) = dFace j (dFace i.castSucc σ) :=
  Prod.ext (faceTuple_faceTuple i j h σ.1) (singFace_singFace i j h σ.2)

def dDiff (p : ℕ) (G X : Type*) [TopologicalSpace X] (k : ℕ) :
    DChain p G X (k + 1) →ₗ[ZMod p] DChain p G X k :=
  simpDiff (p := p) (T := DSimplex G X) (dFace (G := G) (X := X)) k

lemma dDiff_comp (p : ℕ) (G X : Type*) [TopologicalSpace X] (k : ℕ) :
    (dDiff p G X k).comp (dDiff p G X (k + 1)) = 0 :=
  simpDiff_comp_simpDiff (T := DSimplex G X) (dFace (G := G) (X := X))
    (fun i j h s => dFace_dFace i j h s) k

def dSimplexShift {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {k : ℕ} (g : G) (σ : DSimplex G X k) : DSimplex G X k :=
  (barTupleShift g σ.1, singSimplexShift g σ.2)

def dAction (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] (k : ℕ) (g : G) :
    DChain p G X k →ₗ[ZMod p] DChain p G X k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (dSimplexShift g)

lemma dAction_comp_dDiff (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] (k : ℕ) (g : G) :
    (dAction p k g).comp (dDiff p G X k) = (dDiff p G X k).comp (dAction p (k + 1) g) := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp [dAction, dDiff, simpDiff_single, map_sum, dFace, dSimplexShift,
    barFace, faceTuple, singFace, singSimplexShift]
  rfl

/-- Evaluation pairing of a `DCochain` on a `DChain`. -/
def dEval {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) : DChain p G X k →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) φ

lemma dEval_single {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) (σ : DSimplex G X k) :
    dEval φ (Finsupp.single σ 1) = φ σ := by
  simp [dEval]

/-- Coboundary on `DCochain` (dual to `dDiff`, zero Koszul signs). -/
def dCobdry {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) : DCochain p G X (k + 1) :=
  fun σ => ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) * φ (dFace i σ)

lemma dEval_dCobdry {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) (c : DChain p G X (k + 1)) :
    dEval (dCobdry φ) c = dEval φ (dDiff p G X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [ih1, ih2]
  | single σ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul]
    congr 1
    simp only [dEval_single, dCobdry, dDiff, simpDiff_single, map_sum, map_smul, smul_eq_mul]

lemma dCobdry_comp {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : DCochain p G X k) : dCobdry (dCobdry φ) = 0 := by
  funext σ
  have h1 := dEval_dCobdry (dCobdry φ) (Finsupp.single σ 1)
  rw [dEval_single, dEval_dCobdry] at h1
  have h0 : dDiff p G X k (dDiff p G X (k + 1) (Finsupp.single σ 1)) = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (dDiff_comp p G X k)) (Finsupp.single σ 1)
    simpa using hc
  rw [h0, map_zero] at h1
  exact h1

/-- `G`-invariance of a `DCochain`. -/
def DCochainInv {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {k : ℕ} (φ : DCochain p G X k) : Prop :=
  ∀ (g : G) (σ : DSimplex G X k), φ (dSimplexShift g σ) = φ σ

lemma dCobdry_inv {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {k : ℕ} {φ : DCochain p G X k} (hφ : DCochainInv φ) :
    DCochainInv (dCobdry φ) := by
  intro g σ
  simp only [dCobdry]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : dFace i (dSimplexShift g σ) = dSimplexShift g (dFace i σ) := rfl
  rw [hd, hφ g]

/-- Front/back restrictions of a diagonal simplex. -/
def dFront {G X : Type*} [TopologicalSpace X] (a : ℕ) {n : ℕ} (h : a ≤ n)
    (σ : DSimplex G X n) : DSimplex G X a :=
  (barFront a h σ.1, σ.2.comp (stdFrontMap a h))

def dBack {G X : Type*} [TopologicalSpace X] (a b : ℕ) {n : ℕ} (h : a + b = n)
    (σ : DSimplex G X n) : DSimplex G X b :=
  (barBack a b h σ.1, σ.2.comp (stdBackMap a b h))

/-- Alexander-Whitney cup product on `DCochain` landing in explicit degree `n` (`r + s = n`),
    avoiding casts across commutativity/associativity of `ℕ` addition. -/
def dCup {p : ℕ} {G X : Type*} [TopologicalSpace X] {r s n : ℕ} (h : r + s = n)
    (φ : DCochain p G X r) (ψ : DCochain p G X s) : DCochain p G X n :=
  fun σ => φ (dFront r (by omega) σ) * ψ (dBack r s h σ)

lemma dCup_inv {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {r s n : ℕ} (h : r + s = n)
    {φ : DCochain p G X r} {ψ : DCochain p G X s}
    (hφ : DCochainInv φ) (hψ : DCochainInv ψ) : DCochainInv (dCup h φ ψ) := by
  intro g σ
  simp only [dCup]
  have hf : dFront r (by omega) (dSimplexShift g σ) =
      dSimplexShift g (dFront r (by omega) σ) := rfl
  have hb : dBack r s h (dSimplexShift g σ) = dSimplexShift g (dBack r s h σ) := rfl
  rw [hf, hb, hφ g, hψ g]

/-! Face-front/back identities for `dCobdry_dCup`. -/

private lemma stdFace_stdFront_le {r s n : ℕ} (h : r + s = n)
    (i : Fin (n + 2)) (hi : i.val ≤ r) :
    (stdFaceMap i).comp (stdFrontMap r (by omega : r ≤ n)) =
      (stdFrontMap (r + 1) (by omega : r + 1 ≤ n + 1)).comp (stdFaceMap ⟨i.val, by omega⟩) := by
  ext w m
  change Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (stdFrontMap r (by omega) w).val m =
    (if hm : m.val ≤ r + 1 then (stdFaceMap ⟨i.val, by omega⟩ w).val ⟨m.val, by omega⟩ else 0)
  by_cases hmi : m = i
  · subst hmi
    rw [Fin.insertNth_apply_same, dif_pos (by omega)]
    simpa [stdFaceMap] using
      (Fin.insertNth_apply_same (α := fun _ => ℝ) (⟨i.val, by omega⟩ : Fin (r + 2)) (0 : ℝ) w.val).symm
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hmi
    rw [Fin.insertNth_apply_succAbove]
    change (if hx : x.val ≤ r then w.val ⟨x.val, by omega⟩ else 0) = _
    by_cases hx : x.val ≤ r
    · have hmle : (i.succAbove x).val ≤ r + 1 := by
        by_cases hlt : x.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp; omega
      rw [dif_pos hx, dif_pos hmle]
      have hsub : (⟨(i.succAbove x).val, by omega⟩ : Fin (r + 2)) =
          (⟨i.val, by omega⟩ : Fin (r + 2)).succAbove ⟨x.val, by omega⟩ := by
        ext
        by_cases hlt : x.castSucc < i
        · have hlt' : (⟨x.val, by omega⟩ : Fin (r + 1)).castSucc < ⟨i.val, by omega⟩ := by
            simpa [Fin.lt_def] using hlt
          have h1 : (i.succAbove x).val = x.val := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
          have h2 : ((⟨i.val, by omega⟩ : Fin (r + 2)).succAbove ⟨x.val, by omega⟩).val = x.val := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
          exact h1.trans h2.symm
        · have hge' : (⟨i.val, by omega⟩ : Fin (r + 2)) ≤ (⟨x.val, by omega⟩ : Fin (r + 1)).castSucc := by
            simpa [Fin.le_def] using not_lt.mp hlt
          have h1 : (i.succAbove x).val = x.val + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; rfl
          have h2 : ((⟨i.val, by omega⟩ : Fin (r + 2)).succAbove ⟨x.val, by omega⟩).val = x.val + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ hge']; rfl
          exact h1.trans h2.symm
      simp only [stdFaceMap, ContinuousMap.coe_mk, hsub, Fin.insertNth_apply_succAbove]
    · have hmgt : ¬ ((i.succAbove x).val ≤ r + 1) := by
        have hge : i ≤ x.castSucc := by simp [Fin.le_def]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp; omega
      rw [dif_neg hx, dif_neg hmgt]

private lemma stdFace_stdBack_le {r s n : ℕ} (h : r + s = n)
    (i : Fin (n + 2)) (hi : i.val ≤ r) :
    (stdFaceMap i).comp (stdBackMap r s h) = stdBackMap (r + 1) s (by omega) := by
  ext w m
  change Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (stdBackMap r s h w).val m =
    (if hm : r + 1 ≤ m.val then w.val ⟨m.val - (r + 1), by omega⟩ else 0)
  by_cases hmi : m = i
  · subst hmi
    rw [Fin.insertNth_apply_same, dif_neg (by omega)]
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hmi
    rw [Fin.insertNth_apply_succAbove]
    change (if hx : r ≤ x.val then w.val ⟨x.val - r, by omega⟩ else 0) = _
    by_cases hx : r ≤ x.val
    · have hge : i ≤ x.castSucc := by simp [Fin.le_def]; omega
      have hsucc : (i.succAbove x).val = x.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hge]; simp
      rw [dif_pos hx, dif_pos (by omega)]
      exact congrArg w.val (Fin.ext (by dsimp only; omega))
    · have hnot : ¬ (r + 1 ≤ (i.succAbove x).val) := by
        by_cases hlt : x.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp; omega
      rw [dif_neg hx, dif_neg hnot]

private lemma stdFace_stdFront_gt {r s n : ℕ} (h : r + s = n)
    (i : Fin (n + 2)) (hi : r < i.val) :
    (stdFaceMap i).comp (stdFrontMap r (by omega : r ≤ n)) =
      stdFrontMap r (by omega : r ≤ n + 1) := by
  ext w m
  change Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (stdFrontMap r (by omega) w).val m =
    (if hm : m.val ≤ r then w.val ⟨m.val, by omega⟩ else 0)
  by_cases hmi : m = i
  · subst hmi
    rw [Fin.insertNth_apply_same, dif_neg (by omega)]
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hmi
    rw [Fin.insertNth_apply_succAbove]
    change (if hx : x.val ≤ r then w.val ⟨x.val, by omega⟩ else 0) = _
    by_cases hx : x.val ≤ r
    · have hlt : x.castSucc < i := by simp [Fin.lt_def]; omega
      have hval : (i.succAbove x).val = x.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
      rw [dif_pos hx, dif_pos (by omega)]
      exact congrArg w.val (Fin.ext (by dsimp only; omega))
    · have hnot : ¬ ((i.succAbove x).val ≤ r) := by
        by_cases hlt : x.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp; omega
      rw [dif_neg hx, dif_neg hnot]

private lemma stdFace_stdBack_gt {r s n : ℕ} (h : r + s = n)
    (i : Fin (n + 2)) (hi : r < i.val) :
    (stdFaceMap i).comp (stdBackMap r s h) =
      (stdBackMap r (s + 1) (by omega)).comp (stdFaceMap ⟨i.val - r, by omega⟩) := by
  ext w m
  change Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (stdBackMap r s h w).val m =
    (if hm : r ≤ m.val then (stdFaceMap ⟨i.val - r, by omega⟩ w).val ⟨m.val - r, by omega⟩ else 0)
  by_cases hmi : m = i
  · subst hmi
    rw [Fin.insertNth_apply_same, dif_pos (by omega)]
    simpa [stdFaceMap] using
      (Fin.insertNth_apply_same (α := fun _ => ℝ) (⟨i.val - r, by omega⟩ : Fin (s + 2)) (0 : ℝ) w.val).symm
  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hmi
    rw [Fin.insertNth_apply_succAbove]
    change (if hx : r ≤ x.val then w.val ⟨x.val - r, by omega⟩ else 0) = _
    by_cases hx : r ≤ x.val
    · have hmge : r ≤ (i.succAbove x).val := by
        by_cases hlt : x.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp; omega
      rw [dif_pos hx, dif_pos hmge]
      have hsub : (⟨(i.succAbove x).val - r, by omega⟩ : Fin (s + 2)) =
          (⟨i.val - r, by omega⟩ : Fin (s + 2)).succAbove ⟨x.val - r, by omega⟩ := by
        ext
        by_cases hlt : x.castSucc < i
        · have hlt' : (⟨x.val - r, by omega⟩ : Fin (s + 1)).castSucc < ⟨i.val - r, by omega⟩ := by
            simp only [Fin.lt_def, Fin.val_castSucc] at hlt ⊢; omega
          have h1 : (i.succAbove x).val = x.val := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
          have h2 : ((⟨i.val - r, by omega⟩ : Fin (s + 2)).succAbove ⟨x.val - r, by omega⟩).val = x.val - r := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
          change (i.succAbove x).val - r = _
          rw [h1, h2]
        · have hge' : (⟨i.val - r, by omega⟩ : Fin (s + 2)) ≤ (⟨x.val - r, by omega⟩ : Fin (s + 1)).castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc, not_lt] at hlt ⊢; omega
          have h1 : (i.succAbove x).val = x.val + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; rfl
          have h2 : ((⟨i.val - r, by omega⟩ : Fin (s + 2)).succAbove ⟨x.val - r, by omega⟩).val = (x.val - r) + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ hge']; rfl
          change (i.succAbove x).val - r = _
          rw [h1, h2]; omega
      simp only [stdFaceMap, ContinuousMap.coe_mk, hsub, Fin.insertNth_apply_succAbove]
    · have hlt : x.castSucc < i := by simp [Fin.lt_iff_val_lt_val]; omega
      have hnot : ¬ (r ≤ (i.succAbove x).val) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega
      rw [dif_neg hx, dif_neg hnot]

private lemma stdFront_last {r s n : ℕ} (h : r + s = n) :
    (stdFrontMap (r + 1) (by omega : r + 1 ≤ n + 1)).comp (stdFaceMap (Fin.last (r + 1))) =
      stdFrontMap r (by omega : r ≤ n + 1) := by
  ext w m
  change (if hm : m.val ≤ r + 1 then (stdFaceMap (Fin.last (r + 1)) w).val ⟨m.val, by omega⟩ else 0) =
    (if hm : m.val ≤ r then w.val ⟨m.val, by omega⟩ else 0)
  by_cases hmr : m.val ≤ r
  · rw [dif_pos (by omega), dif_pos hmr]
    have heq : (⟨m.val, by omega⟩ : Fin (r + 2)) = (Fin.last (r + 1)).succAbove ⟨m.val, by omega⟩ := by
      ext
      rw [Fin.succAbove_last]
      simp
    simp only [stdFaceMap, ContinuousMap.coe_mk, heq, Fin.insertNth_apply_succAbove]
  · rw [dif_neg hmr]
    by_cases hmr1 : m.val ≤ r + 1
    · rw [dif_pos hmr1]
      have heq : (⟨m.val, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := by
        ext; simp; omega
      simp only [stdFaceMap, ContinuousMap.coe_mk, heq, Fin.insertNth_apply_same]
    · rw [dif_neg hmr1]

private lemma stdBack_zero {r s n : ℕ} (h : r + s = n) :
    (stdBackMap r (s + 1) (by omega : r + (s + 1) = n + 1)).comp (stdFaceMap 0) =
      stdBackMap (r + 1) s (by omega : (r + 1) + s = n + 1) := by
  ext w m
  change (if hm : r ≤ m.val then (stdFaceMap 0 w).val ⟨m.val - r, by omega⟩ else 0) =
    (if hm : r + 1 ≤ m.val then w.val ⟨m.val - (r + 1), by omega⟩ else 0)
  by_cases hmr1 : r + 1 ≤ m.val
  · rw [dif_pos (by omega), dif_pos hmr1]
    have heq : (⟨m.val - r, by omega⟩ : Fin (s + 2)) = (0 : Fin (s + 2)).succAbove ⟨m.val - (r + 1), by omega⟩ := by
      ext; simp; omega
    simp only [stdFaceMap, ContinuousMap.coe_mk, heq, Fin.insertNth_apply_succAbove]
  · rw [dif_neg hmr1]
    by_cases hmr : r ≤ m.val
    · rw [dif_pos hmr]
      have heq : (⟨m.val - r, by omega⟩ : Fin (s + 2)) = 0 := by ext; simp; omega
      simp only [stdFaceMap, ContinuousMap.coe_mk, heq, Fin.insertNth_apply_same]
    · rw [dif_neg hmr]

/-- Alexander-Whitney Leibniz rule for `dCup` on `DCochain` (zero Koszul signs, zero casts). -/
theorem dCobdry_dCup {p : ℕ} {G X : Type*} [TopologicalSpace X] {r s n : ℕ} (h : r + s = n)
    (φ : DCochain p G X r) (ψ : DCochain p G X s) :
    dCobdry (dCup h φ ψ) =
      dCup (by omega : (r + 1) + s = n + 1) (dCobdry φ) ψ +
      ((-1 : ZMod p) ^ r) • dCup (by omega : r + (s + 1) = n + 1) φ (dCobdry ψ) := by
  funext σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dCobdry, dCup]
  have hfront_last : dFace (Fin.last (r + 1)) (dFront (r + 1) (by omega) σ) =
      dFront r (by omega) σ := by
    apply Prod.ext
    · funext k; simp [dFace, barFace, faceTuple, dFront, barFront, Fin.succAbove_last]
    · simp only [dFace, singFace, dFront, ContinuousMap.comp_assoc, stdFront_last h]
  have hback_zero : dFace 0 (dBack r (s + 1) (by omega) σ) =
      dBack (r + 1) s (by omega) σ := by
    apply Prod.ext
    · funext k
      simp only [dFace, barFace, faceTuple, dBack, barBack, Function.comp_apply]
      exact congrArg σ.1 (Fin.ext (by simp; omega))
    · simp only [dFace, singFace, dBack, ContinuousMap.comp_assoc, stdBack_zero h]
  have hrhs1 :
      (∑ i : Fin (r + 2), ((-1 : ZMod p) ^ i.val) *
        φ (dFace i (dFront (r + 1) (by omega) σ))) * ψ (dBack (r + 1) s (by omega) σ) =
      (∑ i : Fin (r + 1), ((-1 : ZMod p) ^ i.val) *
        φ (dFace i.castSucc (dFront (r + 1) (by omega) σ)) * ψ (dBack (r + 1) s (by omega) σ)) +
      ((-1 : ZMod p) ^ (r + 1)) * φ (dFront r (by omega) σ) * ψ (dBack (r + 1) s (by omega) σ) := by
    rw [Finset.sum_mul, Fin.sum_univ_castSucc, hfront_last]
    simp
  have hrhs2 :
      ((-1 : ZMod p) ^ r) *
        (φ (dFront r (by omega) σ) *
          ∑ j : Fin (s + 2), ((-1 : ZMod p) ^ j.val) * ψ (dFace j (dBack r (s + 1) (by omega) σ))) =
      ((-1 : ZMod p) ^ r) * (φ (dFront r (by omega) σ) * ψ (dBack (r + 1) s (by omega) σ)) +
      ∑ j : Fin (s + 1), ((-1 : ZMod p) ^ r) * (φ (dFront r (by omega) σ) *
        (((-1 : ZMod p) ^ j.succ.val) * ψ (dFace j.succ (dBack r (s + 1) (by omega) σ)))) := by
    rw [Fin.sum_univ_succ, hback_zero, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp
  rw [hrhs1, hrhs2]
  have hsplit :
      ∑ i : Fin (n + 2), ((-1 : ZMod p) ^ i.val) *
        (φ (dFront r (by omega) (dFace i σ)) * ψ (dBack r s h (dFace i σ))) =
      (∑ i : Fin (r + 1), ((-1 : ZMod p) ^ i.val) *
        φ (dFace i.castSucc (dFront (r + 1) (by omega) σ)) * ψ (dBack (r + 1) s (by omega) σ)) +
      (∑ j : Fin (s + 1), ((-1 : ZMod p) ^ r) * (φ (dFront r (by omega) σ) *
        (((-1 : ZMod p) ^ j.succ.val) * ψ (dFace j.succ (dBack r (s + 1) (by omega) σ))))) := by
    let A1 : Finset (Fin (n + 2)) := Finset.univ.filter fun i => i.val ≤ r
    let A2 : Finset (Fin (n + 2)) := Finset.univ.filter fun i => ¬ (i.val ≤ r)
    have hp : (Finset.univ : Finset (Fin (n + 2))) = A1 ∪ A2 := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, A1, A2, Finset.mem_filter, true_and, true_iff]
      exact Classical.em _
    have hd : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hp, Finset.sum_union hd]
    congr 1
    · refine Finset.sum_bij (fun i hi => ⟨i.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
      · intro i _
        refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_of_lt_succ i.isLt
      · intro i hi
        have hle : i.val ≤ r := (Finset.mem_filter.mp hi).2
        have hfr : dFront r (by omega) (dFace i σ) =
            dFace (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (r + 1)).castSucc (dFront (r + 1) (by omega) σ) := by
          apply Prod.ext
          · funext k
            simp only [dFront, barFront, dFace, barFace, faceTuple, Function.comp_apply]
            apply congrArg σ.1; ext
            by_cases hlt : k.val < i.val
            · have h1 : (⟨k.val, by omega⟩ : Fin (n + 1)).castSucc < i := by
                simp [Fin.lt_def, hlt]
              have h2 : k.castSucc < (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (r + 1)).castSucc := by
                simp [Fin.lt_def, hlt]
              rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; simp
            · have h1 : i ≤ (⟨k.val, by omega⟩ : Fin (n + 1)).castSucc := by
                simp [Fin.le_def]; omega
              have h2 : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (r + 1)).castSucc ≤ k.castSucc := by
                simp [Fin.le_def]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; simp
          · simp only [dFront, dFace, singFace, ContinuousMap.comp_assoc, stdFace_stdFront_le h i hle]
            rfl
        have hbk : dBack r s h (dFace i σ) = dBack (r + 1) s (by omega) σ := by
          apply Prod.ext
          · funext k
            simp only [dBack, barBack, dFace, barFace, faceTuple, Function.comp_apply]
            apply congrArg σ.1; ext
            have h1 : i ≤ (⟨r + k.val, by omega⟩ : Fin (n + 1)).castSucc := by
              simp [Fin.le_def]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ h1]; simp; omega
          · simp only [dBack, dFace, singFace, ContinuousMap.comp_assoc, stdFace_stdBack_le h i hle]
        rw [hfr, hbk, mul_assoc]
    · refine Finset.sum_bij (fun i _ => ⟨i.val - (r + 1), by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 h1 i2 h2 h12
        have g1 : r < i1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp h1).2
        have g2 : r < i2.val := Nat.lt_of_not_ge (Finset.mem_filter.mp h2).2
        have hv := congrArg Fin.val h12
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨r + 1 + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i hi
        have hgt : r < i.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hfr : dFront r (by omega) (dFace i σ) = dFront r (by omega) σ := by
          apply Prod.ext
          · funext k
            simp only [dFront, barFront, dFace, barFace, faceTuple, Function.comp_apply]
            apply congrArg σ.1; ext
            have h1 : (⟨k.val, by omega⟩ : Fin (n + 1)).castSucc < i := by
              simp [Fin.lt_def]; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ h1]; simp
          · simp only [dFront, dFace, singFace, ContinuousMap.comp_assoc, stdFace_stdFront_gt h i hgt]
        have hbk : dBack r s h (dFace i σ) =
            dFace (⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)).succ (dBack r (s + 1) (by omega) σ) := by
          apply Prod.ext
          · funext k
            simp only [dBack, barBack, dFace, barFace, faceTuple, Function.comp_apply]
            apply congrArg σ.1; ext
            by_cases hlt : r + k.val < i.val
            · have h1 : (⟨r + k.val, by omega⟩ : Fin (n + 1)).castSucc < i := by
                simp [Fin.lt_def, hlt]
              have h2 : k.castSucc < (⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)).succ := by
                simp [Fin.lt_def]; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; simp
            · have h1 : i ≤ (⟨r + k.val, by omega⟩ : Fin (n + 1)).castSucc := by
                simp [Fin.le_def]; omega
              have h2 : (⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)).succ ≤ k.castSucc := by
                simp [Fin.le_def]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; simp; omega
          · simp only [dBack, dFace, singFace, ContinuousMap.comp_assoc, stdFace_stdBack_gt h i hgt]
            have hidx : (⟨i.val - r, by omega⟩ : Fin (s + 2)) =
                (⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)).succ := by ext; simp; omega
            rw [hidx]
        rw [hfr, hbk]
        have hpow : (-1 : ZMod p) ^ i.val =
            (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ ((⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)).succ).val := by
          rw [← pow_add]
          congr 1
          simp; omega
        rw [hpow]
        ring
  rw [hsplit]
  have hcancel :
      ((-1 : ZMod p) ^ (r + 1)) * φ (dFront r (by omega) σ) * ψ (dBack (r + 1) s (by omega) σ) +
      ((-1 : ZMod p) ^ r) * (φ (dFront r (by omega) σ) * ψ (dBack (r + 1) s (by omega) σ)) = 0 := by
    rw [pow_succ]; ring
  linear_combination -hcancel

/-- Three-line relative-cup primitive patcher for two closed cocycles `u, v`. -/
def relCupPatch {p : ℕ} {G X : Type*} [TopologicalSpace X] {r s : ℕ}
    (u : DCochain p G X (r + 1)) (v : DCochain p G X (s + 1))
    (α : DCochain p G X r) (β : DCochain p G X s) : DCochain p G X (r + s + 1) :=
  dCup (by omega : r + (s + 1) = r + s + 1) α v +
  ((-1 : ZMod p) ^ (r + 1)) • dCup (by omega : (r + 1) + s = r + s + 1) (u - dCobdry α) β

lemma relCupPatch_inv {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] {r s : ℕ}
    {u : DCochain p G X (r + 1)} {v : DCochain p G X (s + 1)}
    {α : DCochain p G X r} {β : DCochain p G X s}
    (hu : DCochainInv u) (hv : DCochainInv v) (hα : DCochainInv α) (hβ : DCochainInv β) :
    DCochainInv (relCupPatch u v α β) := by
  intro g σ
  have h1 := dCup_inv (by omega : r + (s + 1) = r + s + 1) hα hv g σ
  have hsub : DCochainInv (u - dCobdry α) := fun g' τ => by
    simp only [Pi.sub_apply, hu g' τ, dCobdry_inv hα g' τ]
  have h2 := dCup_inv (by omega : (r + 1) + s = r + s + 1) hsub hβ g σ
  simp only [relCupPatch, Pi.add_apply, Pi.smul_apply, h1, h2]

theorem dCobdry_relCupPatch {p : ℕ} {G X : Type*} [TopologicalSpace X] {r s : ℕ}
    (u : DCochain p G X (r + 1)) (v : DCochain p G X (s + 1))
    (α : DCochain p G X r) (β : DCochain p G X s)
    (hu : dCobdry u = 0) (hv : dCobdry v = 0) :
    dCobdry (relCupPatch u v α β) =
      dCup (by omega : (r + 1) + (s + 1) = r + s + 2) u v -
      dCup (by omega : (r + 1) + (s + 1) = r + s + 2) (u - dCobdry α) (v - dCobdry β) := by
  have hlin_add : ∀ {k} (a b : DCochain p G X k), dCobdry (a + b) = dCobdry a + dCobdry b := by
    intro k a b; funext σ; simp [dCobdry, mul_add, Finset.sum_add_distrib]
  have hlin_sub : ∀ {k} (a b : DCochain p G X k), dCobdry (a - b) = dCobdry a - dCobdry b := by
    intro k a b; funext σ; simp [dCobdry, mul_sub, Finset.sum_sub_distrib]
  have hlin_smul : ∀ {k} (c : ZMod p) (a : DCochain p G X k), dCobdry (c • a) = c • dCobdry a := by
    intro k c a; funext σ
    simp only [dCobdry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [relCupPatch, hlin_add, hlin_smul, dCobdry_dCup, dCobdry_dCup]
  have hsub0 : dCobdry (u - dCobdry α) = 0 := by
    rw [hlin_sub, hu, dCobdry_comp, sub_self]
  rw [hv, hsub0]
  funext σ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, dCup,
    mul_zero, zero_mul, add_zero, zero_add]
  have hsign : ((-1 : ZMod p) ^ (r + 1)) * ((-1 : ZMod p) ^ (r + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    dCobdry α (dFront (r + 1) (by omega) σ) * v (dBack (r + 1) (s + 1) (by omega) σ) +
      (-1 : ZMod p) ^ (r + 1) *
        ((-1 : ZMod p) ^ (r + 1) *
          ((u (dFront (r + 1) (by omega) σ) - dCobdry α (dFront (r + 1) (by omega) σ)) *
            dCobdry β (dBack (r + 1) (s + 1) (by omega) σ)))
      = dCobdry α (dFront (r + 1) (by omega) σ) * v (dBack (r + 1) (s + 1) (by omega) σ) +
        (((-1 : ZMod p) ^ (r + 1) * (-1 : ZMod p) ^ (r + 1)) *
          ((u (dFront (r + 1) (by omega) σ) - dCobdry α (dFront (r + 1) (by omega) σ)) *
            dCobdry β (dBack (r + 1) (s + 1) (by omega) σ))) := by ring
    _ = _ := by rw [hsign, one_mul]; ring

/-! ### Graded tensor complex `TensorChain p G C n` with exact Koszul signs -/

/-- Basis index of `(E_*(G) ⊗ C_*)_n`. -/
abbrev TensorBasis (G : Type*) (C : ℕ → Type*) (n : ℕ) :=
  Σ a : Fin (n + 1), BarTuple G a.val × C (n - a.val)

/-- Graded tensor chain space `(E_*(G) ⊗ C_*)_n` over `ZMod p`. -/
abbrev TensorChain (p : ℕ) (G : Type*) (C : ℕ → Type*) (n : ℕ) :=
  TensorBasis G C n →₀ ZMod p

/-- Embed a pure basis tensor `t ⊗ s` of bidegree `(a, b)` into degree `n` (`a + b = n`). -/
def tensorSingleAt (p : ℕ) (G : Type*) {C : ℕ → Type*} {a b n : ℕ} (h : a + b = n)
    (t : BarTuple G a) (s : C b) : TensorChain p G C n :=
  Finsupp.single ⟨⟨a, by omega⟩, (t, (show n - a = b by omega) ▸ s)⟩ (1 : ZMod p)

/-- Bilinear tensor product `BarChain p G a → (C b →₀ ZMod p) → TensorChain p G C n` (`a + b = n`). -/
def tensorProdAt (p : ℕ) (G : Type*) {C : ℕ → Type*} {a b n : ℕ} (h : a + b = n) :
    BarChain p G a →ₗ[ZMod p] (C b →₀ ZMod p) →ₗ[ZMod p] TensorChain p G C n :=
  Finsupp.linearCombination (ZMod p) fun t =>
    Finsupp.linearCombination (ZMod p) fun s => tensorSingleAt p G h t s

lemma tensorProdAt_single (p : ℕ) (G : Type*) {C : ℕ → Type*} {a b n : ℕ} (h : a + b = n)
    (t : BarTuple G a) (s : C b) :
    tensorProdAt p G h (Finsupp.single t 1) (Finsupp.single s 1) = tensorSingleAt p G h t s := by
  simp [tensorProdAt]

/-- Convenience specialization `tensorProd p G a b` landing in `a + b`. -/
abbrev tensorProd (p : ℕ) (G : Type*) {C : ℕ → Type*} (a b : ℕ) :=
  tensorProdAt p G (C := C) (a := a) (b := b) (n := a + b) rfl

/-- Helper computing the total differential on a single tensor basis element `(t, s)` of bidegree `(a, b)`. -/
def tensorDiffBasis (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n + 1) (t : BarTuple G a) (s : C b) :
    TensorChain p G C n :=
  (match a, h, t with
   | 0, _, _ => 0
   | a' + 1, h', t' =>
       tensorProdAt p G (by omega : a' + b = n) (barDiff p G a' (Finsupp.single t' 1)) (Finsupp.single s 1)) +
  (match b, h, s with
   | 0, _, _ => 0
   | b' + 1, h', s' =>
       ((-1 : ZMod p) ^ a) •
         tensorProdAt p G (by omega : a + b' = n) (Finsupp.single t 1) (cDiff b' (Finsupp.single s' 1)))

/-- Total differential `∂(t ⊗ s) = (∂t) ⊗ s + (-1)^|t| · t ⊗ (∂s)` on `TensorChain`. -/
def tensorDiff (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p)) (n : ℕ) :
    TensorChain p G C (n + 1) →ₗ[ZMod p] TensorChain p G C n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    tensorDiffBasis p G cDiff (by omega : a.val + (n + 1 - a.val) = n + 1) t s

lemma tensorDiff_tensorSingleAt (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n + 1) (t : BarTuple G a) (s : C b) :
    tensorDiff p G cDiff n (tensorSingleAt p G h t s) = tensorDiffBasis p G cDiff h t s := by
  unfold tensorSingleAt tensorDiff
  rw [Finsupp.linearCombination_single, one_smul]
  have hb : n + 1 - a = b := by omega
  cases hb
  rfl

/-- Exact Koszul Leibniz formula for `tensorDiff` on `tensorProdAt` (zero casts!). -/
lemma tensorDiff_tensorProdAt_succ_succ (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    {a b n : ℕ} (h : (a + 1) + (b + 1) = n + 1)
    (x : BarChain p G (a + 1)) (y : C (b + 1) →₀ ZMod p) :
    tensorDiff p G cDiff n (tensorProdAt p G h x y) =
      tensorProdAt p G (by omega : a + (b + 1) = n) (barDiff p G a x) y +
      ((-1 : ZMod p) ^ (a + 1)) • tensorProdAt p G (by omega : (a + 1) + b = n) x (cDiff b y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 =>
    simp only [map_add, LinearMap.add_apply, ih1, ih2, smul_add]
    abel
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 =>
      simp only [map_add, ih1, ih2, smul_add]
      abel
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, tensorDiff_tensorSingleAt,
        tensorDiffBasis, smul_add]
      rw [smul_comm c1 ((-1 : ZMod p) ^ (a + 1)), smul_comm c2 ((-1 : ZMod p) ^ (a + 1))]

lemma tensorDiff_tensorProdAt_zero_succ (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    {b n : ℕ} (h : 0 + (b + 1) = n + 1)
    (x : BarChain p G 0) (y : C (b + 1) →₀ ZMod p) :
    tensorDiff p G cDiff n (tensorProdAt p G h x y) =
      tensorProdAt p G (by omega : 0 + b = n) x (cDiff b y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, tensorDiff_tensorSingleAt,
        tensorDiffBasis, zero_add, pow_zero, one_smul]

lemma tensorDiff_tensorProdAt_succ_zero (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    {a n : ℕ} (h : (a + 1) + 0 = n + 1)
    (x : BarChain p G (a + 1)) (y : C 0 →₀ ZMod p) :
    tensorDiff p G cDiff n (tensorProdAt p G h x y) =
      tensorProdAt p G (by omega : a + 0 = n) (barDiff p G a x) y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, tensorDiff_tensorSingleAt,
        tensorDiffBasis, add_zero]

theorem tensorDiff_comp (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    (hc : ∀ k, (cDiff k).comp (cDiff (k + 1)) = 0) (n : ℕ) :
    (tensorDiff p G cDiff n).comp (tensorDiff p G cDiff (n + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  have hsingle : ∀ (b : ℕ) (hab : a + b = n + 2) (s' : C b),
      tensorDiff p G cDiff n (tensorDiff p G cDiff (n + 1)
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) = 0 := by
    intro b hab s'
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b1 =>
        cases b1 with
        | zero => omega
        | succ b2 =>
          rw [tensorDiff_tensorProdAt_zero_succ, tensorDiff_tensorProdAt_zero_succ]
          have h0 := congrFun (congrArg DFunLike.coe (hc b2)) (Finsupp.single s' 1)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
          rw [h0, map_zero]
    | succ a1 =>
      cases b with
      | zero =>
        cases a1 with
        | zero => omega
        | succ a2 =>
          rw [tensorDiff_tensorProdAt_succ_zero, tensorDiff_tensorProdAt_succ_zero]
          have h0 := congrFun (congrArg DFunLike.coe (barDiff_comp p G a2)) (Finsupp.single t 1)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
          rw [h0, map_zero, LinearMap.zero_apply]
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_succ_succ, map_add, map_smul]
        cases a1 with
        | zero =>
          cases b1 with
          | zero =>
            rw [tensorDiff_tensorProdAt_zero_succ, tensorDiff_tensorProdAt_succ_zero]
            simp
          | succ b2 =>
            rw [tensorDiff_tensorProdAt_zero_succ, tensorDiff_tensorProdAt_succ_succ]
            have h0 := congrFun (congrArg DFunLike.coe (hc b2)) (Finsupp.single s' 1)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
            rw [h0, map_zero, smul_zero, add_zero]
            simp
        | succ a2 =>
          cases b1 with
          | zero =>
            rw [tensorDiff_tensorProdAt_succ_succ, tensorDiff_tensorProdAt_succ_zero]
            have h0 := congrFun (congrArg DFunLike.coe (barDiff_comp p G a2)) (Finsupp.single t 1)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
            rw [h0, map_zero, LinearMap.zero_apply, zero_add]
            rw [show (-1 : ZMod p) ^ (a2 + 1) = -((-1 : ZMod p) ^ a2) by rw [pow_succ]; ring]
            rw [show (-1 : ZMod p) ^ (a2 + 1 + 1) = (-1 : ZMod p) ^ a2 by rw [pow_succ, pow_succ]; ring]
            rw [neg_smul, neg_add_cancel]
          | succ b2 =>
            rw [tensorDiff_tensorProdAt_succ_succ, tensorDiff_tensorProdAt_succ_succ]
            have hb0 := congrFun (congrArg DFunLike.coe (barDiff_comp p G a2)) (Finsupp.single t 1)
            have hc0 := congrFun (congrArg DFunLike.coe (hc b2)) (Finsupp.single s' 1)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hb0 hc0
            rw [hb0, hc0, map_zero, LinearMap.zero_apply, map_zero, smul_zero, zero_add, add_zero]
            rw [show (-1 : ZMod p) ^ (a2 + 1) = -((-1 : ZMod p) ^ a2) by rw [pow_succ]; ring]
            rw [show (-1 : ZMod p) ^ (a2 + 1 + 1) = (-1 : ZMod p) ^ a2 by rw [pow_succ, pow_succ]; ring]
            rw [neg_smul, neg_add_cancel]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C (n + 2)) =
      tensorProdAt p G (by omega : a + (n + 2 - a) = n + 2) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  exact hsingle (n + 2 - a) (by omega) s

/-- Diagonal `G`-action on `TensorChain`. -/
def tensorAction (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*}
    (cAct : ∀ k, G → C k → C k) (n : ℕ) (g : G) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G C n :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) fun ⟨a, (t, s)⟩ =>
    ⟨a, (barTupleShift g t, cAct (n - a.val) g s)⟩

/-- Apply a graded linear map `f` on the right factor of `TensorChain` (`id ⊗ f`). -/
def tensorMapRight (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p)) (n : ℕ) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G D n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    tensorProdAt p G (by omega : a.val + (n - a.val) = n) (Finsupp.single t 1) (f (n - a.val) (Finsupp.single s 1))

lemma tensorMapRight_tensorProdAt (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n) (x : BarChain p G a) (y : C b →₀ ZMod p) :
    tensorMapRight p G f n (tensorProdAt p G h x y) =
      tensorProdAt p G h x (f b y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single]
      congr 2
      unfold tensorSingleAt tensorMapRight
      rw [Finsupp.linearCombination_single, one_smul]
      have hb : n - a = b := by omega
      cases hb
      rfl

lemma tensorMapRight_comp_tensorDiff (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    (dDiff' : ∀ k, (D (k + 1) →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (hf : ∀ k, (f k).comp (cDiff k) = (dDiff' k).comp (f (k + 1))) (n : ℕ) :
    (tensorMapRight p G f n).comp (tensorDiff p G cDiff n) =
      (tensorDiff p G dDiff' n).comp (tensorMapRight p G f (n + 1)) := by
  apply Finsupp.lhom_ext'
  rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C (n + 1)) =
      tensorProdAt p G (by omega : a + (n + 1 - a) = n + 1) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  have hmain : ∀ (b : ℕ) (hab : a + b = n + 1) (s' : C b),
      tensorMapRight p G f n (tensorDiff p G cDiff n
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) =
      tensorDiff p G dDiff' n (tensorMapRight p G f (n + 1)
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) := by
    intro b hab s'
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_zero_succ, tensorMapRight_tensorProdAt,
          tensorMapRight_tensorProdAt, tensorDiff_tensorProdAt_zero_succ]
        have hfc := congrFun (congrArg DFunLike.coe (hf b1)) (Finsupp.single s' 1)
        simpa using congrArg (tensorProdAt p G (by omega : 0 + b1 = n) (Finsupp.single t 1)) hfc
    | succ a1 =>
      cases b with
      | zero =>
        rw [tensorDiff_tensorProdAt_succ_zero, tensorMapRight_tensorProdAt,
          tensorMapRight_tensorProdAt, tensorDiff_tensorProdAt_succ_zero]
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_succ_succ, map_add, map_smul,
          tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt,
          tensorMapRight_tensorProdAt, tensorDiff_tensorProdAt_succ_succ]
        have hfc := congrFun (congrArg DFunLike.coe (hf b1)) (Finsupp.single s' 1)
        simp only [LinearMap.comp_apply] at hfc
        rw [hfc]
  exact hmain (n + 1 - a) (by omega) s

end BlagojevicTverberg
end
