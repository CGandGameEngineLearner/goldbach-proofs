import Mathlib

namespace For494
open scoped Classical

lemma mass {A Y : Type} [Fintype A] (C : Finset A) (M : Finset Y)
    (ok : Y → A → Prop) (w : Y → A → ℝ)
    (hn : ∀ U h, 0 ≤ w U h) (hs : ∀ U, ∑ h, w U h = 1)
    (hr : ∀ h ∈ C, (1:ℝ) ≤ ∑ U ∈ M, if ok U h then w U h else 0) :
    C.card ≤ M.card ∧
    (M.card ≤ C.card → ∀ U ∈ M, ∀ h, 0 < w U h → h ∈ C ∧ ok U h) := by
  let t (U : Y) (h : A) : ℝ := if h ∈ C ∧ ok U h then w U h else 0
  have htw (U : Y) (h : A) : t U h ≤ w U h := by
    unfold t
    split
    · exact le_rfl
    · exact hn U h
  have hcol (U : Y) (_ : U ∈ M) : (∑ h, t U h) ≤ 1 :=
    (Finset.sum_le_sum fun h _ => htw U h).trans_eq (hs U)
  have hrow : (C.card : ℝ) ≤ ∑ U ∈ M, ∑ h, t U h := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ C, (1 : ℝ) := by simp
      _ ≤ ∑ h ∈ C, ∑ U ∈ M, t U h := Finset.sum_le_sum fun h hh => by
        simpa [t, hh] using hr h hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun h _ _ =>
        Finset.sum_nonneg fun U _ => by
          unfold t
          split
          · exact hn U h
          · exact le_rfl
  have htotal := Finset.sum_le_sum hcol
  have hc : (C.card : ℝ) ≤ M.card := by simpa using hrow.trans htotal
  refine ⟨by exact_mod_cast hc, ?_⟩
  intro hsize U hU h hh
  have hrev : (M.card : ℝ) ≤ C.card := by exact_mod_cast hsize
  have heq := htotal.antisymm (by simpa using hrev.trans hrow)
  have heqU := (Finset.sum_eq_sum_iff_of_le hcol).mp heq U hU
  have hsum : (∑ a, t U a) = ∑ a, w U a := heqU.trans (hs U).symm
  have ht := (Finset.sum_eq_sum_iff_of_le (fun a _ => htw U a)).mp hsum h (Finset.mem_univ _)
  by_contra hbad
  exact hh.ne (by simpa [t, hbad] using ht)

theorem Force : (by
  classical
  exact ∀ (n : ℕ) (hn : 5 ≤ n),
    let X := Fin n
    let nxt := fun i : X => (⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 5) hn)⟩ : X)
    let H : Set (X → Bool) := {h |
      (∀ x, h x = false) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i ∨ x = nxt i)}
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    let sh := fun U : Finset X =>
      ∀ z : F, ∃ h ∈ H, ∀ x ∈ U, h x = z x
    ((∀ U, sh U → U.card ≤ 2) ∧ ∃ U, sh U ∧ U.card = 2) ∧
    (¬∃ w, W 0 w) ∧
    (∀ w, W 1 w → ∀ U : Y, U.card ≤ 1 → ∀ h, 0 < w U h → h ∈ H ∧ fit U h)) := by
  classical
  intro n hn X nxt H Y F fit real W sh
  have hsucc (i : X) : (nxt i).val = if i.val + 1 < n then i.val + 1 else 0 := by
    change (i.val + 1) % n = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  have hne (i : X) : nxt i ≠ i := by
    intro hi
    have := hsucc i
    rw [hi] at this
    split at this <;> omega
  have htwo (i j : X) (hij : i = nxt j) (hji : j = nxt i) : False := by
    have hi := hsucc i
    have hj := hsucc j
    rw [← hji] at hi
    rw [← hij] at hj
    split at hi <;> split at hj <;> omega
  let blank : F := fun _ => false
  let row (i : X) (b : Bool) : F := fun x => decide (x = i ∨ b = true ∧ x = nxt i)
  have row_iff (i : X) (b : Bool) (x : X) :
      row i b x = true ↔ x = i ∨ b = true ∧ x = nxt i := by simp [row]
  have hblank : blank ∈ H := Or.inl (fun _ => rfl)
  have hrow (i : X) (b : Bool) : row i b ∈ H := by
    cases b
    · exact Or.inr (Or.inl ⟨i, fun x => by simp [row_iff]⟩)
    · exact Or.inr (Or.inr ⟨i, fun x => by simp [row_iff]⟩)
  have hvc : (∀ U, sh U → U.card ≤ 2) ∧ ∃ U, sh U ∧ U.card = 2 := by
    constructor
    · intro U hU
      obtain ⟨h, hh, hx⟩ := hU (fun _ => true)
      rcases hh with hb | ⟨i, hi⟩ | ⟨i, hi⟩
      · have he : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hmem => by
          have ht := hx x hmem
          rw [hb x] at ht
          contradiction
        simp [he]
      · have hs : U ⊆ {i} := fun x hmem =>
          Finset.mem_singleton.mpr ((hi x).mp (hx x hmem))
        exact (Finset.card_le_card hs).trans (by simp)
      · have hs : U ⊆ {i, nxt i} := fun x hmem => by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using (hi x).mp (hx x hmem)
        exact (Finset.card_le_card hs).trans_eq (Finset.card_pair (hne i).symm)
    · let i : X := ⟨0, by omega⟩
      refine ⟨{i, nxt i}, ?_, Finset.card_pair (hne i).symm⟩
      intro z
      by_cases hi : z i = true
      · refine ⟨row i (z (nxt i)), hrow _ _, ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> apply Bool.eq_iff_iff.mpr <;> simp [row_iff, hi, hne]
      · by_cases hj : z (nxt i) = true
        · refine ⟨row (nxt i) false, hrow _ _, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> apply Bool.eq_iff_iff.mpr <;>
            simp [row_iff, hi, hj, (hne i).symm]
        · refine ⟨blank, hblank, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> apply Bool.eq_iff_iff.mpr <;> simp [blank, hi, hj]
  let code : Option (X × Bool) → F := fun t =>
    match t with
    | none => blank
    | some (i,b) => row i b
  have hdiff (i : X) (b : Bool) : row i b ≠ blank := by
    intro he
    have hx := (row_iff i b i).mpr (Or.inl rfl)
    rw [he] at hx
    contradiction
  have hcode : Function.Injective code := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · exact ((hdiff j c) h.symm).elim
    · exact ((hdiff i b) h).elim
    change row i b = row j c at h
    have hij : i = j := by
      by_contra hnij
      have hi := (row_iff i b i).mpr (Or.inl rfl)
      have hj := (row_iff j c j).mpr (Or.inl rfl)
      rw [h] at hi
      rw [← h] at hj
      exact htwo i j (((row_iff j c i).mp hi).resolve_left hnij).2
        (((row_iff i b j).mp hj).resolve_left (Ne.symm hnij)).2
    subst j
    have hbc : b = c := by
      have ht := congrFun h (nxt i)
      apply Bool.eq_iff_iff.mpr
      simpa only [row_iff, hne, false_or, and_true] using (Bool.eq_iff_iff.mp ht)
    rw [hbc]
  let C := Finset.univ.image code
  have hc : C.card = n * 2 + 1 := by
    unfold C
    rw [Finset.card_image_of_injective _ hcode, Finset.card_univ,
      Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hclass : ∀ h ∈ C, h ∈ H := by
    intro h hh
    obtain ⟨(_ | ⟨i,b⟩), _, rfl⟩ := Finset.mem_image.mp hh
    · exact hblank
    · exact hrow _ _
  have hmass (k : ℕ) (w : Y → F → ℝ) (hw : W k w)
      (M : Finset Y) (hm : ∀ U : Y, U.card ≤ k → U ∈ M) :
      C.card ≤ M.card ∧
      (M.card ≤ C.card → ∀ U ∈ M, ∀ h, 0 < w U h → h ∈ C ∧ fit U h) := by
    apply mass C M fit w hw.1 hw.2.1
    intro h hh
    let s : Y := Finset.univ.image (fun x : X => (x, h x))
    have hf : fit s h := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      rfl
    have hf' (a : F) (ha : fit s a) : a = h := by
      funext x
      exact ha (x, h x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    refine (hw.2.2 s ⟨h, hclass h hh, hf⟩).trans ?_
    let L := s.powerset.filter (fun U => U.card ≤ k)
    have hsub : L ⊆ M := fun U hU => hm U (Finset.mem_filter.mp hU).2
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => by
      split
      · exact hw.1 U h
      · exact le_rfl))
    apply Finset.sum_le_sum
    intro U hU
    have hfit : fit U h := fun z hz =>
      hf z (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hz)
    rw [ite_eq_left hfit, Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
    · rw [ite_eq_left hf]
    · exact fun a _ ha => ite_eq_right (fun ht => ha (hf' a ht))
  refine ⟨hvc, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    have hj := (hmass 0 w hw {∅} (fun U hU =>
      Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)))).1
    rw [hc, Finset.card_singleton] at hj
    omega
  · intro w hw U hU h hh
    let M : Finset Y := insert ∅ (Finset.univ.image (fun x : X × Bool => ({x} : Y)))
    have hm (t : Y) (ht : t.card ≤ 1) : t ∈ M := by
      rcases Nat.eq_zero_or_pos t.card with hz | hp
      · exact Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp hz))
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm ht hp)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
    have hsize : M.card ≤ C.card := by
      rw [hc]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_image_le.trans_eq (by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool])
    obtain ⟨hC, hfit⟩ := (hmass 1 w hw M hm).2 hsize U (hm U hU) h hh
    exact ⟨hclass h hC, hfit⟩

end For494

namespace Cy494
noncomputable section
open scoped Classical

variable {X : Type} [Nonempty X]

def dcFit (s : Finset (X × Bool)) (f : X → Bool) := ∀ z ∈ s, f z.1 = z.2

def dcPt (i : X) : X → Bool := fun x => decide (x = i)

def dcEdge (nxt : X → X) (i : X) : X → Bool := fun x => decide (x = i ∨ x = nxt i)

def dcKey (nxt : X → X) (U : Finset (X × Bool)) : X → Bool :=
  if h : U.Nonempty then
    if h.choose.2 then dcEdge nxt h.choose.1 else dcPt (Function.invFun nxt h.choose.1)
  else fun _ => false

lemma dcKey_single (nxt : X → X) (i : X) (b : Bool) :
    dcKey nxt {(i,b)} = if b then dcEdge nxt i else dcPt (Function.invFun nxt i) := by
  have h : ( {(i,b)} : Finset (X × Bool)).Nonempty := ⟨(i,b), by simp⟩
  have e : h.choose = (i,b) := Finset.mem_singleton.mp h.choose_spec
  rw [dcKey, dite_eq_left h, e]

def dcD (nxt : X → X) (s : Finset (X × Bool)) : X → Bool :=
  if h : ∃ i, (i,true) ∈ s ∧ dcFit s (dcEdge nxt i) then dcEdge nxt h.choose
  else if h : ∃ i, (i,true) ∈ s then dcPt h.choose
  else fun _ => false

omit [Nonempty X] in
lemma dcD_edge {nxt : X → X} {s : Finset (X × Bool)} {i : X}
    (hi : (i,true) ∈ s) (hf : dcFit s (dcEdge nxt i)) :
    dcD nxt s = dcEdge nxt i := by
  have h : ∃ i, (i,true) ∈ s ∧ dcFit s (dcEdge nxt i) := ⟨i,hi,hf⟩
  rw [dcD, dite_eq_left h]
  by_cases he : h.choose = i
  · rw [he]
  have ha : h.choose = nxt i :=
    (of_decide_eq_true (show decide (h.choose = i ∨ h.choose = nxt i) = true from
      hf _ h.choose_spec.1)).resolve_left he
  have hb : i = nxt h.choose :=
    (of_decide_eq_true (show decide (i = h.choose ∨ i = nxt h.choose) = true from
      h.choose_spec.2 _ hi)).resolve_left (Ne.symm he)
  funext x
  simp only [dcEdge, ← ha, ← hb, or_comm]

omit [Nonempty X] in
lemma dcD_pt {nxt : X → X} {s : Finset (X × Bool)} {i : X}
    (hi : (i,true) ∈ s) (hn : (nxt i,false) ∈ s) (hf : dcFit s (dcPt i)) :
    dcD nxt s = dcPt i := by
  have uniq : ∀ j, (j,true) ∈ s → j = i :=
    fun j hj => of_decide_eq_true (show decide (j=i) = true from hf _ hj)
  have he : ¬∃ j, (j,true) ∈ s ∧ dcFit s (dcEdge nxt j) := by
    rintro ⟨j,hj,hfit⟩
    rw [uniq j hj] at hfit
    have hh : dcEdge nxt i (nxt i) = false := hfit _ hn
    simp [dcEdge] at hh
  have h : ∃ j, (j,true) ∈ s := ⟨i,hi⟩
  rw [dcD, dite_eq_right he, dite_eq_left h, uniq _ h.choose_spec]

omit [Nonempty X] in
lemma dcD_zero (nxt : X → X) {s : Finset (X × Bool)} (hf : dcFit s (fun _ => false)) :
    dcD nxt s = fun _ => false := by
  have h : ¬∃ i, (i,true) ∈ s := by
    rintro ⟨i,hi⟩
    exact Bool.false_ne_true (hf _ hi)
  have he : ¬∃ i, (i,true) ∈ s ∧ dcFit s (dcEdge nxt i) :=
    fun ⟨i,hi,_⟩ => h ⟨i,hi⟩
  rw [dcD, dite_eq_right he, dite_eq_right h]

lemma dcSmall {nxt : X → X} (hn : Function.Injective nxt) (s : Finset (X × Bool))
    (hr : ∃ h : X → Bool, ((∀ x, h x = false) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i ∨ x = nxt i)) ∧ dcFit s h) :
    ∃ T ⊆ s, T.card ≤ 2 ∧ ∃ U ⊆ T, U.card ≤ 1 ∧ dcFit s (dcKey nxt U) ∧
      ∀ t, T ⊆ t → t ⊆ s → dcD nxt t = dcKey nxt U := by
  by_cases he : ∃ i, (i,true) ∈ s ∧ dcFit s (dcEdge nxt i)
  · obtain ⟨i,hi,hf⟩ := he
    refine ⟨{(i,true)}, Finset.singleton_subset_iff.mpr hi, by simp,
      {(i,true)}, Finset.Subset.refl _, by simp, ?_⟩
    rw [dcKey_single, ite_eq_left rfl]
    exact ⟨hf, fun t ht hts => dcD_edge (Finset.singleton_subset_iff.mp ht)
      (fun z hz => hf z (hts hz))⟩
  by_cases hp : ∃ i, (i,true) ∈ s
  · obtain ⟨i,hi⟩ := hp
    have uniq : ∀ x, (x,true) ∈ s → x = i := by
      obtain ⟨h, hh, hs⟩ := hr
      have htrue : h i = true := hs _ hi
      intro x hx
      have htrue' : h x = true := hs _ hx
      rcases hh with hz | ⟨j,hj⟩ | ⟨j,hj⟩
      · exact (Bool.false_ne_true ((hz i).symm.trans htrue)).elim
      · exact ((hj x).mp htrue').trans ((hj i).mp htrue).symm
      · have hj0 : (j,true) ∉ s := by
          intro hpos
          have eq : dcEdge nxt j = h := by
            funext y
            rw [Bool.eq_iff_iff, hj]
            simp [dcEdge]
          exact he ⟨j,hpos,eq.symm ▸ hs⟩
        have e₁ := ((hj x).mp htrue').resolve_left (fun hxj => hj0 (hxj ▸ hx))
        have e₂ := ((hj i).mp htrue).resolve_left (fun hij => hj0 (hij ▸ hi))
        exact e₁.trans e₂.symm
    have hf : dcFit s (dcPt i) := by
      rintro ⟨x,_|_⟩ hx
      · have ne : x ≠ i := by
          rintro rfl
          obtain ⟨h, _, hs⟩ := hr
          exact Bool.false_ne_true ((hs _ hx).symm.trans (hs _ hi))
        simp [dcPt, ne]
      · simp [dcPt, uniq _ hx]
    have hneg : (nxt i,false) ∈ s := by
      by_contra hneg
      apply he
      refine ⟨i,hi,?_⟩
      rintro ⟨x,_|_⟩ hx
      · have hne : x ≠ nxt i := fun h => hneg (h ▸ hx)
        simpa [dcEdge, dcPt, hne] using hf _ hx
      · simp [dcEdge, uniq _ hx]
    refine ⟨{(i,true),(nxt i,false)}, Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hneg⟩, by simp,
      {(nxt i,false)}, by simp, by simp, ?_⟩
    rw [dcKey_single, ite_eq_right Bool.false_ne_true, Function.leftInverse_invFun hn i]
    refine ⟨hf, ?_⟩
    intro t ht hts
    exact dcD_pt (ht (by simp)) (ht (by simp)) (fun z hz => hf _ (hts hz))
  · have hf : dcFit s (fun _ => false) := by
      rintro ⟨x,_|_⟩ hx
      · rfl
      · exact (hp ⟨x,hx⟩).elim
    refine ⟨∅, by simp, by simp, ∅, by simp, by simp, ?_⟩
    rw [dcKey, dite_eq_right (by simp)]
    exact ⟨hf,fun _ _ hts => dcD_zero nxt (fun z hz => hf z (hts hz))⟩

theorem dcBoth : (by
  classical
  exact ∀ (n : ℕ) (hn : 5 ≤ n),
    let X := Fin n
    let nxt := fun i : X => (⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 5) hn)⟩ : X)
    let H : Set (X → Bool) := {h |
      (∀ x, h x = false) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i ∨ x = nxt i)}
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    ∃ w, W 1 w ∧
      ∃ D : Y → F,
        (∀ t : Y, t.card = 2 → real t → fit t (D t) ∧
          ∃ U ⊆ t, U.card ≤ 1 ∧ ∃ h, 0 < w U h ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ t) → D t x = h x) ∧
        ∀ s : Y, 3 ≤ s.card → real s → ∃ t ⊆ s, t.card = 2 ∧ fit s (D t)) := by
  intro n hn X nxt H Y F fit real W
  have : Nonempty X := ⟨⟨0, by omega⟩⟩
  have ni : Function.Injective nxt := by
    intro i j e
    have hv : (i.val+1) % n = (j.val+1) % n := congrArg Fin.val e
    apply Fin.ext
    have modv (k : X) : (k.val+1) % n = if k.val+1 < n then k.val+1 else 0 := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show k.val+1 = n by omega, Nat.mod_self]
    rw [modv, modv] at hv
    split_ifs at hv <;> omega
  let w : Y → F → ℝ := fun U h => if h = dcKey nxt U then 1 else 0
  have wn (U : Y) (h : F) : 0 ≤ w U h := by unfold w; split <;> norm_num
  refine ⟨w, ⟨wn, fun U => by simp [w], ?_⟩, dcD nxt, ?_, ?_⟩
  · intro s hs
    obtain ⟨T,hTs,_,U,hUT,hc,hf,_⟩ := dcSmall ni s hs
    have hu : U ∈ s.powerset.filter (fun U => U.card ≤ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUT.trans hTs),hc⟩
    have hnn (V : Y) (h : F) : 0 ≤ if fit s h then w V h else 0 := by
      split
      · exact wn V h
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum (f := fun V => ∑ h, if fit s h then w V h else 0)
      (fun V _ => Finset.sum_nonneg (fun h _ => hnn V h)) hu)
    refine le_trans ?_ (Finset.single_le_sum (f := fun h => if fit s h then w U h else 0)
      (fun h _ => hnn U h) (Finset.mem_univ (dcKey nxt U)))
    have hd : fit s (dcKey nxt U) := hf
    simp [hd,w]
  · intro t _ ht
    obtain ⟨T,hTt,_,U,hUT,hc,hf,hD⟩ := dcSmall ni t ht
    rw [hD t hTt (Finset.Subset.refl _)]
    exact ⟨hf, U, hUT.trans hTt, hc, dcKey nxt U, by simp [w], fun _ _ => rfl⟩
  · intro s hcard hs
    obtain ⟨T,hTs,hT,U,_,_,hf,hD⟩ := dcSmall ni s hs
    obtain ⟨t,hTt,hts,ht⟩ := Finset.exists_subsuperset_card_eq hTs hT (by omega)
    refine ⟨t,hts,ht,?_⟩
    rw [hD t hTt hts]
    exact hf

theorem dcOne : (by
  classical
  exact ∀ (n : ℕ) (hn : 5 ≤ n),
    let X := Fin n
    let nxt := fun i : X => (⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 5) hn)⟩ : X)
    let H : Set (X → Bool) := {h |
      (∀ x, h x = false) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i ∨ x = nxt i)}
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    ∃ w, W 1 w) := by
  intro n hn
  obtain ⟨w, hw, _⟩ := dcBoth n hn
  exact ⟨w,hw⟩

end
end Cy494

theorem Conjectures.SampleCompression.CycleCriticalSupport : (by
  classical
  exact ∀ (n : ℕ) (hn : 5 ≤ n),
    let X := Fin n
    let nxt := fun i : X => (⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 5) hn)⟩ : X)
    let H : Set (X → Bool) := {h |
      (∀ x, h x = false) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i) ∨
      (∃ i : X, ∀ x, h x = true ↔ x = i ∨ x = nxt i)}
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    let sh := fun U : Finset X =>
      ∀ z : F, ∃ h ∈ H, ∀ x ∈ U, h x = z x
    ((∀ U, sh U → U.card ≤ 2) ∧ ∃ U, sh U ∧ U.card = 2) ∧
    (¬∃ w, W 0 w) ∧ (∃ w, W 1 w) ∧
    (∀ w, W 1 w → ∀ U : Y, U.card ≤ 1 → ∀ h, 0 < w U h → h ∈ H ∧ fit U h) ∧
    ∃ w, W 1 w ∧
      ∃ D : Y → F,
        (∀ t : Y, t.card = 2 → real t → fit t (D t) ∧
          ∃ U ⊆ t, U.card ≤ 1 ∧ ∃ h, 0 < w U h ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ t) → D t x = h x) ∧
        ∀ s : Y, 3 ≤ s.card → real s → ∃ t ⊆ s, t.card = 2 ∧ fit s (D t)) := by
  classical
  intro n hn
  obtain ⟨hvc,hzero,hforce⟩ := For494.Force n hn
  exact ⟨hvc,hzero,Cy494.dcOne n hn,hforce,Cy494.dcBoth n hn⟩
