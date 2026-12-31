import Mathlib
import Conjectures.SampleCompression.LocalRankRounding

namespace PiSeven
open Finset
noncomputable section
variable {X C : Type} [Fintype X] [Fintype C] [Nonempty C]
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
def zero (X : Type) : F X := fun _ => false
def fit (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
def realS (s : Y X) := ∃ h ∈ ({zero X} : Set (F X)), fit s h
def pts (s : Y X) : Finset X := by classical exact s.image Prod.fst
def tagged (s : Finset X) : Y X := s.map ⟨fun x => (x,false),fun _ _ h => (Prod.mk.inj h).1⟩
def big (n : ℕ) (f : C → F X) : Prop :=
  ∀ x : X, (univ.filter (fun c => f c x = true)).card * (2*n) ≤ Fintype.card C
def avoid (n : ℕ) (G : Finset X → Prop) (f : C → F X) : Prop :=
  ∀ D : Finset X → C, ∃ s : Finset X, G s ∧ s.card = n ∧
    ∀ t ⊆ s, t.card < n → ∃ x ∈ s, x ∉ t ∧ f (D t) x = true
def covers (w : Y X → F X → ℝ) : Prop := by
  classical
  exact (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
    ∀ s, realS s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ 2),
      ∑ h, if fit s h then w U h else 0

theorem coversAlt (w : Y X → F X → ℝ) (hw : covers w) : (by
  classical
  exact (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
    ∀ s, realS s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ 2),
      ∑ h, if (∀ z ∈ s, h z.1 = z.2) then w U h else 0) := by
  classical
  refine ⟨hw.1,hw.2.1,fun s h => (hw.2.2 s h).trans (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun g _ => ?_
  unfold fit
  split_ifs <;> rfl


theorem chooseAll (rank : (by
  classical
  exact ∀ (I S T : Type) [Fintype I] [Fintype S] [Fintype T]
    (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ),
    let supp := fun p : I → ℝ => Finset.univ.filter fun i => 0 < p i
    let mass := fun (p : I → ℝ) (t : T) => ∑ i, if g i = t then p i else 0
    let score := fun (p : I → ℝ) (s : S) => ∑ i, A s i * p i
    let fixed := fun (p : I → ℝ) (s : S) => ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
    let good := fun p : I → ℝ => (∀ i, 0 ≤ p i) ∧ (∀ t, mass p t = 1) ∧
      ∀ s, fixed p s ∨ L s ≤ score p s
    let fiber := fun (q : I → ℝ) (t : T) => (supp q).filter fun i => g i = t
    let touch := fun (q : I → ℝ) (s : S) (t : T) => ∃ i ∈ fiber q t, A s i = 1
    let mv := fun v : I → ℝ => (∀ i, v i ≠ 0 → 0 < p i) ∧ (∀ t, mass v t = 0)
    let row := fun (s : S) (v : {v : I → ℝ // mv v}) => score v.val s
    let sparse : Prop := ∀ t : T, ∀ B : Finset S,
      (∀ s ∈ B, ¬fixed p s ∧ touch p s t) →
      LinearIndependent ℝ (fun s : ↥B => row s.val) → (∑ s ∈ B, 1 / L s) ≤ 1
    good p → (∀ s i, A s i = 0 ∨ A s i = 1) → (∀ s, 0 < L s) →
    sparse →
    ∃ D : T → I, (∀ t, g (D t) = t ∧ D t ∈ supp p) ∧ ∀ s, ∃ t, A s (D t) = 1))
    {T R S : Type} [Fintype T] [Fintype R] [Fintype S]
    (L : S → ℝ) (hL : ∀ s, 0 < L s)
    (hit : S → T × R → Prop) [d : ∀ s i, Decidable (hit s i)] (q : T × R → ℝ)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ t, ∑ h : R, q (t,h) = 1)
    (hc : ∀ s, (∃ t, ∀ h, 0 < q (t,h) → hit s (t,h)) ∨
      L s ≤ ∑ i, if hit s i then q i else 0)
    (hs : ∀ t : T, ∀ B : Finset S,
      (∀ s ∈ B, ¬(∃ u, ∀ h, 0 < q (u,h) → hit s (u,h)) ∧ ∃ h, 0 < q (t,h) ∧ hit s (t,h)) →
      LinearIndependent ℝ (fun s : ↥B => fun v :
        {v : T × R → ℝ // (∀ i, v i ≠ 0 → 0 < q i) ∧ ∀ u, ∑ h, v (u,h) = 0} =>
         ∑ i, if hit s.val i then v.val i else 0) →
      (∑ s ∈ B, 1 / L s) ≤ 1) :
    ∃ D : T → R, (∀ t, 0 < q (t,D t)) ∧ ∀ s, ∃ t, hit s (t,D t) := by
  classical
  let A : S → T × R → ℝ := fun s i => if hit s i then 1 else 0
  have ih (s : S) (i : T × R) : A s i = 1 ↔ hit s i := by simp [A]
  have hab : ∀ s i, A s i = 0 ∨ A s i = 1 := by
    intro s i
    unfold A
    split <;> simp
  have mass (v : T × R → ℝ) (t : T) :
      (∑ i : T × R, if i.1 = t then v i else 0) = ∑ h, v (t,h) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have score (v : T × R → ℝ) (s : S) :
      (∑ i, A s i * v i) = ∑ i, if hit s i then v i else 0 := by
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hit s i <;> simp [A,hi]
  have a := rank (T × R) S T Prod.fst A L q
  dsimp only at a
  have res : ∃ D : T → T × R, (∀ t, (D t).1 = t ∧
      D t ∈ univ.filter (fun i => 0 < q i)) ∧ ∀ s, ∃ t, A s (D t) = 1 := by
    refine a ⟨h0, fun t => (mass q t).trans (h1 t), ?_⟩ hab hL ?_
    · intro s
      rcases hc s with ⟨t,ht⟩ | h
      · refine Or.inl ⟨t, ?_⟩
        rintro ⟨u,r⟩ h0 (e : u = t)
        subst u
        exact (ih _ _).mpr (ht r (mem_filter.mp h0).2)
      · right
        rwa [score]
    · intro t B hB hlin
      apply hs t B
      · intro s h
        obtain ⟨hn, ⟨⟨u,r⟩,hm,hh⟩⟩ := hB s h
        have e : u = t := (mem_filter.mp hm).2
        subst u
        refine ⟨?_,r,(mem_filter.mp (mem_filter.mp hm).1).2,(ih _ _).mp hh⟩
        rintro ⟨i,hf⟩
        apply hn
        refine ⟨i, ?_⟩
        rintro ⟨j,z⟩ hj (e : j = i)
        subst j
        exact (ih _ _).mpr (hf z (mem_filter.mp hj).2)
      · rw [Fintype.linearIndependent_iff] at hlin ⊢
        intro c hc
        apply hlin c
        funext v
        have hv (u : T) : (∑ h, v.val (u,h)) = 0 := (mass v.val u).symm.trans (v.property.2 u)
        have hg := congrFun hc (⟨v.val, v.property.1, hv⟩ :
          {w : T × R → ℝ // (∀ i, w i ≠ 0 → 0 < q i) ∧ ∀ u, ∑ h, w (u,h) = 0})
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, score] using hg
  obtain ⟨D,hd,ht⟩ := res
  have e (t : T) : (t,(D t).2) = D t := Prod.ext (hd t).1.symm rfl
  refine ⟨fun t => (D t).2, fun t => ?_, fun s => ?_⟩
  · rw [e]
    exact (mem_filter.mp (hd t).2).2
  · obtain ⟨t,h⟩ := ht s
    exact ⟨t, by rw [e]; exact (ih _ _).mp h⟩

abbrev layW (m L : ℕ) := {B : Finset (Fin m) // B.card ≤ L}

def layG {W : Type} (G : Finset X → Prop) (s : Finset (X ⊕ W)) : Prop :=
  G s.toLeft ∧ s.toRight.card ≤ 1

def layF (m L : ℕ) (f : C → F X) (c : C × Fin m) : F (X ⊕ layW m L) :=
  Sum.elim (f c.1) (fun B => decide (c.2 ∈ B.val))

omit [Fintype X] [Nonempty C] in
lemma layBig {n m L : ℕ} (f : C → F X) (hf : big n f) (hm : 2*n*L ≤ m) :
    big n (layF m L f) := by
  intro x
  rw [Fintype.card_prod, Fintype.card_fin, ← univ_product_univ]
  cases x with
  | inl x =>
    change ((univ ×ˢ (univ : Finset (Fin m))).filter
      (fun c : C × Fin m => f c.1 x = true)).card * (2*n) ≤ _
    rw [filter_product_left (fun c => f c x = true), card_product, card_univ, Fintype.card_fin,
      mul_right_comm]
    exact Nat.mul_le_mul_right _ (hf x)
  | inr B =>
    change (((univ : Finset C) ×ˢ univ).filter
      (fun c : C × Fin m => decide (c.2 ∈ B.val) = true)).card * (2*n) ≤ _
    rw [filter_product_right (fun j => decide (j ∈ B.val) = true), card_product, card_univ,
      mul_assoc]
    apply Nat.mul_le_mul_left
    have hB : (univ.filter (fun j => decide (j ∈ B.val) = true)) = B.val := by
      ext j; simp
    rw [hB, mul_comm]
    exact (Nat.mul_le_mul_left _ B.property).trans hm

omit [Fintype X] in
lemma layBad {W : Type} (G : Finset X → Prop)
    (hb : ∀ s, ¬G s → ∃ t ⊆ s, t.card ≤ 2 ∧ ¬G t)
    (s : Finset (X ⊕ W)) (hs : ¬layG G s) :
    ∃ t ⊆ s, t.card ≤ 2 ∧ ¬layG G t := by
  by_cases h : G s.toLeft
  · have hR : 2 ≤ s.toRight.card :=
      Nat.lt_of_not_ge (fun h' => hs ⟨h,h'⟩)
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq hR
    refine ⟨(∅ : Finset X).disjSum A, disjSum_subset.mpr ⟨empty_subset _,hA⟩, ?_, ?_⟩
    · rw [card_disjSum, card_empty, hcard, zero_add]
    · intro h'
      have hk := h'.2
      rw [toRight_disjSum, hcard] at hk
      exact (by decide : ¬(2:ℕ) ≤ 1) hk
  · obtain ⟨A,hA,hcard,hbad⟩ := hb s.toLeft h
    refine ⟨A.disjSum (∅ : Finset W), disjSum_subset.mpr ⟨hA, empty_subset _⟩, ?_, ?_⟩
    · rw [card_disjSum, card_empty, add_zero]
      exact hcard
    · intro h'
      exact hbad (by simpa only [toLeft_disjSum] using h'.1)

omit [Fintype C] [Nonempty C] in
lemma layAvoid {k m L : ℕ} (G : Finset X → Prop) (f : C → F X)
    (ha : avoid k G f) (hL : Fintype.card (Finset X) ≤ L) :
    avoid (k+1) (layG G) (layF m L f) := by
  classical
  intro D
  let d := fun t : Finset X => (D (t.disjSum (∅ : Finset (layW m L)))).2
  let B : layW m L := ⟨univ.image d, card_image_le.trans (card_univ.le.trans hL)⟩
  let D₀ := fun t : Finset X => (D (t.disjSum {B})).1
  obtain ⟨s,hs,hk,hblock⟩ := ha D₀
  refine ⟨s.disjSum {B}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [toLeft_disjSum]
    exact hs
  · rw [toRight_disjSum,card_singleton]
  · rw [card_disjSum,hk,card_singleton]
  intro t ht hct
  obtain ⟨htl,htr⟩ := subset_disjSum.mp ht
  rcases subset_singleton_iff.mp htr with hem | hB
  · have he : t = t.toLeft.disjSum (∅ : Finset (layW m L)) :=
      eq_disjSum_iff.mpr ⟨rfl,hem⟩
    refine ⟨Sum.inr B, inr_mem_disjSum.mpr (mem_singleton_self _), ?_, ?_⟩
    · rw [← mem_toRight, hem]
      exact notMem_empty _
    · change decide ((D t).2 ∈ B.val) = true
      apply decide_eq_true
      exact mem_image.mpr ⟨t.toLeft,mem_univ _,congrArg (fun A => (D A).2) he.symm⟩
  · have he : t = t.toLeft.disjSum {B} := eq_disjSum_iff.mpr ⟨rfl,hB⟩
    have hk' : t.toLeft.card < k := by
      rw [← card_toLeft_add_card_toRight, hB, card_singleton] at hct
      exact Nat.lt_of_succ_lt_succ hct
    obtain ⟨x,hxs,hxt,hf⟩ := hblock t.toLeft htl hk'
    refine ⟨Sum.inl x, inl_mem_disjSum.mpr hxs, fun h => hxt (mem_toLeft.mpr h), ?_⟩
    change f (D t).1 x = true
    rw [he]
    exact hf

theorem buildG (n k : ℕ) (h : k ≤ n) :
    ∃ (X C : Type) (_ : Fintype X) (_ : Fintype C) (_ : Nonempty C)
      (G : Finset X → Prop) (f : C → F X),
      (∀ s, G s → s.card ≤ k) ∧ (∀ s t, t ⊆ s → G s → G t) ∧
      (∀ s, ¬G s → ∃ t ⊆ s, t.card ≤ 2 ∧ ¬G t) ∧ big n f ∧ avoid k G f := by
  classical
  induction k with
  | zero =>
    refine ⟨Empty, Unit, inferInstance, inferInstance, inferInstance,
      (fun _ => True), (fun _ => zero Empty), ?_, ?_, ?_, ?_, ?_⟩
    · intro s _
      rw [Finset.eq_empty_of_isEmpty s, card_empty]
    · exact fun _ _ _ _ => trivial
    · intro s hs
      exact (hs trivial).elim
    · intro x
      exact Empty.elim x
    · intro D
      exact ⟨∅, trivial, card_empty, fun t _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ k ih =>
    obtain ⟨X,C,hX,hC,hne,G,f,hs,hd,hb,hf,ha⟩ := ih (Nat.le_of_succ_le h)
    let L := Fintype.card (Finset X)
    let m := 2*n*L + 1
    let W := layW m L
    refine ⟨X ⊕ W, C × Fin m, inferInstance, inferInstance, inferInstance,
      layG G, layF m L f, ?_, ?_, layBad G hb, layBig f hf (Nat.le_succ _), layAvoid G f ha le_rfl⟩
    · intro s hg
      rw [← card_toLeft_add_card_toRight]
      exact Nat.add_le_add (hs _ hg.1) hg.2
    · intro s t hts hg
      exact ⟨hd _ _ (toLeft_subset_toLeft hts) hg.1,
        (card_le_card (toRight_subset_toRight hts)).trans hg.2⟩

omit [Fintype X] in
theorem dfMem {t : Finset X} {x : X} {b : Bool} :
    (x,b) ∈ tagged t ↔ x ∈ t ∧ b = false := by
  rw [tagged, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change (a,false) = (x,b) at he
    cases he
    exact ⟨ha, rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨x,hx,rfl⟩

omit [Fintype X] in
theorem dfReal (t : Finset X) : realS (tagged t) := by
  refine ⟨zero X, Set.mem_singleton _, ?_⟩
  rintro ⟨x,b⟩ h
  exact (dfMem.mp h).2.symm

omit [Fintype X] in
theorem dfSub {s : Finset X} {U : Y X} (h : U ⊆ tagged s) : pts U ⊆ s := by
  classical
  intro x hx
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
  exact (dfMem.mp (h hab)).1

omit [Fintype X] in
theorem dfTag {s : Finset X} {U : Y X} (h : U ⊆ tagged s) : U = tagged (pts U) := by
  classical
  ext ⟨x,b⟩
  rw [dfMem]
  constructor
  · intro hx
    exact ⟨Finset.mem_image.mpr ⟨(x,b), hx, rfl⟩, (dfMem.mp (h hx)).2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have hb := (dfMem.mp (h hab)).2
    subst b
    exact hab

omit [Fintype C] in
theorem defeat (n r M : ℕ) (hr : r < n) (hM : M ≤ n)
    (G : Finset X → Prop) (f : C → F X) (hd : ∀ s t, t ⊆ s → G s → G t) (ha : avoid n G f)
    (w : Y X → F X → ℝ) (hw : ∀ U h, G (pts U) → 0 < w U h → ∃ c, h = f c)
    (D : {U : Y X // U.card = r ∧ realS U} → F X)
    (src : ∀ t, ∃ U ⊆ t.val, ∃ h, 0 < w U h ∧ ∀ x, (∀ y : Bool, (x,y) ∉ t.val) → D t x = h x)
    (ok : ∀ s : Y X, M ≤ s.card → realS s → ∃ t, t.val ⊆ s ∧ fit s (D t)) : False := by
  classical
  let T := {U : Y X // U.card = r ∧ realS U}
  have pick (t : Finset X) : ∃ c : C, ∀ a : T, a.val = tagged t → G t →
      ∀ x ∉ t, D a x = f c x := by
    by_cases he : ∃ a : T, a.val = tagged t ∧ G t
    · obtain ⟨a, hat, ht⟩ := he
      obtain ⟨U, hU, h, hpos, hh⟩ := src a
      rw [hat] at hU
      obtain ⟨c, hc⟩ := hw U h (hd t _ (dfSub hU) ht) hpos
      refine ⟨c, ?_⟩
      intro a' ha' _ x hx
      have heq : a' = a := Subtype.ext (ha'.trans hat.symm)
      rw [heq, ← hc]
      apply hh
      intro y hy
      rw [hat] at hy
      exact hx (dfMem.mp hy).1
    · exact ⟨Classical.arbitrary C, fun a ha ht => (he ⟨a, ha, ht⟩).elim⟩
  choose D₀ hD using pick
  obtain ⟨s, hs, hsn, havoid⟩ := ha D₀
  obtain ⟨a, ha', hfit⟩ := ok (tagged s) (by simpa [tagged, hsn] using hM) (dfReal s)
  have hat : a.val = tagged (pts a.val) := dfTag ha'
  have hsub : pts a.val ⊆ s := dfSub ha'
  have hcard : (pts a.val).card = r := by
    have hc := congrArg Finset.card hat
    rw [a.property.1, tagged, Finset.card_map] at hc
    exact hc.symm
  obtain ⟨x, hx, hxt, hbad⟩ := havoid _ hsub (hcard.trans_lt hr)
  have hp : D a x = false := hfit (x,false) (dfMem.mpr ⟨hx, rfl⟩)
  rw [hD _ a hat (hd s _ hsub hs) x hxt, hbad] at hp
  contradiction

open scoped Classical

def tabDraw (G : Finset X → Prop) (f : C → F X) (U : Y X) (c : C) : F X :=
  if G (pts U) then f c else zero X

def tabW (G : Finset X → Prop) (f : C → F X) (U : Y X) (h : F X) : ℝ :=
  ∑ c, if h = tabDraw G f U c then 1 / (Fintype.card C : ℝ) else 0

def tabHit (w : Y X → F X → ℝ) (s U : Y X) : ℝ :=
  ∑ h, if fit s h then w U h else 0

omit [Nonempty C] in
theorem tabPush (G : Finset X → Prop) (f : C → F X) (U : Y X) (φ : F X → ℝ) :
    ∑ h, φ h * tabW G f U h = ∑ c, φ (tabDraw G f U c) * (1 / (Fintype.card C : ℝ)) := by
  simp only [tabW, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tabTotal (G : Finset X → Prop) (f : C → F X) (U : Y X) :
    ∑ h, tabW G f U h = 1 := by
  have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, mul_inv_cancel₀ hn] using tabPush G f U (fun _ => 1)

omit [Nonempty C] in
theorem tabEval (G : Finset X → Prop) (f : C → F X) (s U : Y X) :
    tabHit (tabW G f) s U =
      ∑ c, if fit s (tabDraw G f U c) then 1 / (Fintype.card C : ℝ) else 0 := by
  simpa only [tabHit, ite_mul, one_mul, zero_mul] using
    tabPush G f U (fun h => if fit s h then 1 else 0)

omit [Nonempty C] in
theorem tabNonneg (G : Finset X → Prop) (f : C → F X) (U : Y X) (h : F X) :
    0 ≤ tabW G f U h := by
  refine Finset.sum_nonneg fun _ _ => ?_
  split <;> positivity

omit [Nonempty C] in
theorem tabHitNonneg (G : Finset X → Prop) (f : C → F X) (s U : Y X) :
    0 ≤ tabHit (tabW G f) s U := by
  rw [tabEval]
  refine Finset.sum_nonneg fun _ _ => ?_
  split <;> positivity

omit [Nonempty C] in
theorem tabSupport (G : Finset X → Prop) (f : C → F X) (U : Y X) (h : F X)
    (hu : G (pts U)) (hp : 0 < tabW G f U h) : ∃ c, h = f c := by
  by_contra! H
  have h0 : tabW G f U h = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [tabDraw, hu, ite_true, H c, ite_false]
  exact hp.ne' h0

omit [Fintype X] in
theorem tabZero {s : Y X} (hr : realS s) : fit s (zero X) := by
  obtain ⟨h, hh, hfit⟩ := hr
  rw [Set.mem_singleton_iff.mp hh] at hfit
  exact hfit

omit [Fintype X] in
theorem tabSubset {s : Y X} (hr : realS s) {t : Finset X} (ht : t ⊆ pts s) :
    tagged t ⊆ s := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨⟨y,b⟩, hy, heq⟩ := Finset.mem_image.mp (ht hx)
  have h := tabZero hr (y,b) hy
  change y = x at heq
  change false = b at h
  subst y
  subst b
  exact hy

omit [Fintype X] in
theorem tabPts (t : Finset X) : pts (tagged t) = t := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    change y = x at h
    exact h ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨(x,false), Finset.mem_map.mpr ⟨x,hx,rfl⟩, rfl⟩

omit [Fintype X] [Nonempty C] in
theorem tabCount (n : ℕ) (hn : 0 < n) (f : C → F X) (hf : big n f)
    (s : Y X) (hr : realS s) (hs : (pts s).card ≤ n) :
    Fintype.card C ≤ (Finset.univ.filter (fun c => fit s (f c))).card * 2 := by
  let bad (x : X) := Finset.univ.filter (fun c => f c x = true)
  let D := Finset.univ.filter (fun c => ¬fit s (f c))
  have hD : D ⊆ (pts s).biUnion bad := by
    intro c hc
    obtain ⟨_,hc'⟩ := Finset.mem_filter.mp hc
    unfold fit at hc'
    push Not at hc'
    obtain ⟨z,hz,hne⟩ := hc'
    have hz0 := tabZero hr z hz
    change false = z.2 at hz0
    rw [← hz0] at hne
    exact Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_image.mpr ⟨z,hz,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hne⟩⟩
  have hle : D.card * 2 ≤ Fintype.card C := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      D.card * 2 * n = D.card * (2*n) := Nat.mul_assoc _ _ _
      _ ≤ (∑ x ∈ pts s, (bad x).card) * (2*n) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hD).trans Finset.card_biUnion_le)
      _ = ∑ x ∈ pts s, (bad x).card * (2*n) := Finset.sum_mul _ _ _
      _ ≤ ∑ _x ∈ pts s, Fintype.card C := Finset.sum_le_sum (fun x _ => hf x)
      _ = (pts s).card * Fintype.card C := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * Fintype.card C := Nat.mul_le_mul_right _ hs
      _ = Fintype.card C * n := Nat.mul_comm _ _
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun c => fit s (f c))
  rw [Finset.card_univ] at hcard
  change _ + D.card = _ at hcard
  omega

theorem tabCertain (G : Finset X → Prop) (f : C → F X) (s U : Y X)
    (hall : ∀ c, fit s (tabDraw G f U c)) : tabHit (tabW G f) s U = 1 := by
  have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [tabEval]
  simp only [hall, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, mul_inv_cancel₀ hn]

theorem tabHalf (n : ℕ) (hn : 0 < n) (G : Finset X → Prop) (f : C → F X)
    (hf : big n f) (s : Y X) (hr : realS s) (hs : (pts s).card ≤ n) (U : Y X) :
    (1:ℝ)/2 ≤ tabHit (tabW G f) s U := by
  by_cases hu : G (pts U)
  · have H : (Fintype.card C : ℝ) ≤
        ((Finset.univ.filter (fun c => fit s (f c))).card : ℝ) * 2 := by
      exact_mod_cast tabCount n hn f hf s hr hs
    have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
    rw [tabEval]
    simp only [tabDraw, hu, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) hc, one_mul]
    exact H
  · rw [tabCertain G f s U (fun c => by simpa only [tabDraw, hu, ite_false] using tabZero hr)]
    norm_num

theorem table (n : ℕ) (hn : 0 < n) (G : Finset X → Prop) (f : C → F X)
    (hs : ∀ s, G s → s.card ≤ n) (hb : ∀ s, ¬G s → ∃ t ⊆ s, t.card ≤ 2 ∧ ¬G t)
    (hf : big n f) : ∃ w : Y X → F X → ℝ, covers w ∧
    ∀ U h, G (pts U) → 0 < w U h → ∃ c, h = f c := by
  refine ⟨tabW G f, ⟨tabNonneg G f, tabTotal G f, ?_⟩, tabSupport G f⟩
  intro s hr
  let K := s.powerset.filter (fun U => U.card ≤ 2)
  change (1:ℝ) ≤ ∑ U ∈ K, tabHit (tabW G f) s U
  have hK (U : Y X) (hu : U ⊆ s) (hc : U.card ≤ 2) : U ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hc⟩
  have hzero : (∅ : Y X) ∈ K := hK ∅ (Finset.empty_subset _) (by simp)
  have hone (U : Y X) (hm : U ∈ K) (he : tabHit (tabW G f) s U = 1) :
      (1:ℝ) ≤ ∑ t ∈ K, tabHit (tabW G f) s t := by
    rw [← he]
    exact Finset.single_le_sum (fun t _ => tabHitNonneg G f s t) hm
  by_cases hg : G (pts s)
  · by_cases hs0 : s = ∅
    · refine hone ∅ hzero (tabCertain G f s ∅ ?_)
      intro c z hz
      simp [hs0] at hz
    · obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
      have hsing : ({z} : Y X) ∈ K := hK {z} (Finset.singleton_subset_iff.mpr hz) (by simp)
      have hsub : ({∅, {z}} : Finset (Y X)) ⊆ K :=
        Finset.insert_subset hzero (Finset.singleton_subset_iff.mpr hsing)
      have hhalf := tabHalf n hn G f hf s hr (hs _ hg)
      calc
        (1:ℝ) = 1/2 + 1/2 := by norm_num
        _ ≤ tabHit (tabW G f) s ∅ + tabHit (tabW G f) s {z} :=
          by linarith only [hhalf ∅, hhalf {z}]
        _ = ∑ U ∈ ({∅, {z}} : Finset (Y X)), tabHit (tabW G f) s U := by
          rw [Finset.sum_insert (by simp), Finset.sum_singleton]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun U _ _ => tabHitNonneg G f s U)
  · obtain ⟨t,ht,hcard,hbad⟩ := hb (pts s) hg
    have htK : tagged t ∈ K :=
      hK _ (tabSubset hr ht) (by simpa only [tagged, Finset.card_map] using hcard)
    refine hone _ htK (tabCertain G f s (tagged t) ?_)
    intro c
    simpa only [tabDraw, tabPts, hbad, ite_false] using tabZero hr

end
end PiSeven

open PiSeven

theorem Conjectures.Cuts.Refutec3ae28f452312ec8a13d268c : ¬ (by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    let goal := fun w : Y → F → ℝ =>
      ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let I := T × F
      let S := {s : Y // M ≤ s.card ∧ real s}
      let L := fun s : S => ((s.val.card-k).choose (r-k) : ℝ) / 2^r
      let hit := fun (s : S) (i : I) => i.1.val ⊆ s.val ∧ fit s.val i.2
      let score := fun (q : I → ℝ) (s : S) => ∑ i, if hit s i then q i else 0
      ∃ q : I → ℝ,
        let fixed := fun s : S => ∃ t : T, ∀ h : F, 0 < q (t,h) → hit s (t,h)
        let mv := fun v : I → ℝ =>
          (∀ i, v i ≠ 0 → 0 < q i) ∧ ∀ t : T, ∑ h : F, v (t,h) = 0
        (∀ i, 0 ≤ q i) ∧ (∀ t : T, ∑ h : F, q (t,h) = 1) ∧
        (∀ i, 0 < q i → fit i.1.val i.2 ∧
          ∃ U ⊆ i.1.val, U.card ≤ k ∧ ∃ h, 0 < w U h ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ i.1.val) → i.2 x = h x) ∧
        (∀ s, fixed s ∨ L s ≤ score q s) ∧
        ∀ t : T, ∀ B : Finset S,
          (∀ s ∈ B, ¬fixed s ∧ ∃ h, 0 < q (t,h) ∧ hit s (t,h)) →
          LinearIndependent ℝ (fun s : ↥B => fun v : {v : I → ℝ // mv v} => score v.val s.val) →
          (∑ s ∈ B, 1 / L s) ≤ 1
    ∀ w, W w → goal w) := by
  classical
  intro h
  obtain ⟨b,hb,Hb⟩ := h 2 (by decide)
  obtain ⟨X,C,ix,ic,nc,G,f,hsize,hdown,hbad,hprob,havoid⟩ := buildG b b le_rfl
  obtain ⟨w,hw,hsrc⟩ := table b hb G f hsize hbad hprob
  have hvc : ∀ U : Finset X, (∀ z : X → Bool,
      ∃ g ∈ ({zero X} : Set (F X)), ∀ x ∈ U, g x = z x) → U.card ≤ 1 := by
    intro U hU
    obtain ⟨g,hg,hz⟩ := hU (fun _ => true)
    obtain rfl := Set.mem_singleton_iff.mp hg
    rw [Finset.card_le_one]
    exact fun x hx _ _ => by cases hz x hx
  have hall := Hb X {zero X} 1 2 (by decide) (by decide) (by decide) hvc
  have hw' := coversAlt w hw
  obtain ⟨r,M,hr,hrm,hm,q,h0,h1,src,hc,hs⟩ := hall w hw'
  let F := X → Bool
  let fit := fun (s : Y X) (h : F) => ∀ z ∈ s, h z.1 = z.2
  let dm (u : F) : Decidable (u ∈ ({zero X} : Set F)) := Classical.propDecidable _
  let real := fun s : Y X => ∃ h ∈ ({zero X} : Set F), fit s h
  let T := {U : Y X // U.card = r ∧ real U}
  let S := {s : Y X // M ≤ s.card ∧ real s}
  let L := fun s : S => ((s.val.card-2).choose (r-2) : ℝ) / 2^r
  have hl (s : S) : 0 < L s := by
    have hcard : r ≤ s.val.card := hrm.le.trans s.property.1
    apply div_pos _ (by positivity)
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hcard 2)
  let hit : S → T × F → Prop := fun s i => i.1.val ⊆ s.val ∧ fit s.val i.2
  obtain ⟨D,hD,hcov⟩ := chooseAll Conjectures.SampleCompression.LocalRankRounding L hl hit q h0 h1 hc hs
  have hm' : M ≤ b := by simpa using hm
  apply defeat b r M (lt_of_lt_of_le hrm hm') hm' G f hdown havoid w hsrc D
  · intro t
    obtain ⟨_,U,hu,_,g,hg,hh⟩ := src (t,D t) (hD t)
    exact ⟨U,hu,g,hg,hh⟩
  · intro s hs hreal
    exact hcov ⟨s,hs,hreal⟩
