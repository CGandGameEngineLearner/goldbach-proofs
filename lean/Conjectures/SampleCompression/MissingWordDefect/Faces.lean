import Mathlib

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

/-- The Sauer count at dimension strictly below k. -/
def small (U : Finset X) (k : ℕ) : Finset (Finset X) :=
  U.powerset.filter fun T => T.card < k

/-- A word on T is identified with its positive set. -/
def gaps (H : Finset (Finset X)) (T : Finset X) : Finset (Finset X) :=
  T.powerset \ H.image (fun h => T ∩ h)

/-- All rows live on U and no k sites are shattered. -/
def Low (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  H ⊆ U.powerset ∧ ∀ T ⊆ U, T.card = k → (gaps H T).Nonempty

def MaximalSize (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  Low U k H ∧ H.card = (small U k).card

/-- One gap per k-set, and no further row can be inserted. -/
def Sharp (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  H ⊆ U.powerset ∧
  (∀ T ⊆ U, T.card < k → gaps H T = ∅) ∧
  (∀ T ⊆ U, T.card = k → (gaps H T).card = 1) ∧
  (∀ h ⊆ U, h ∉ H → ∃ T ⊆ U, T.card = k ∧ T ∩ h ∈ gaps H T)

/-- Each permissible key makes an outside prediction error. -/
def Bad (U : Finset X) (k : ℕ) (H : Finset (Finset X)) (h : Finset X) : Prop :=
  ∀ I ⊆ U, I.card + 1 = k →
    ∃ z ∈ U, z ∉ I ∧ ∃ w ∈ gaps H (insert z I), (z ∈ w ↔ z ∈ h)

def Flag (U : Finset X) (L : ℕ → Finset (Finset X)) : Prop :=
  (∀ k, MaximalSize U k (L k)) ∧ ∀ k, L k ⊆ L (k+1)

/-- A bad instance equipped for extension in both parameters. -/
def Seed (U : Finset X) (d : ℕ) (H : Finset (Finset X)) (h : Finset X)
    (L : ℕ → Finset (Finset X)) : Prop :=
  Sharp U (d+1) H ∧ H.card + 2 = (small U (d+1)).card ∧ h ∈ H ∧
  Bad U (d+1) H h ∧ Flag U L ∧ L d ⊆ H ∧ H ⊆ L (d+2) ∧ h ∉ L d

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

theorem gap_iff : w ∈ gaps H T ↔ w ⊆ T ∧ ∀ v ∈ H, T ∩ v ≠ w := by
  simp [gaps]

theorem no_gap (h : w ⊆ T) : w ∉ gaps H T ↔ ∃ v ∈ H, T ∩ v = w := by
  simp [gaps, h]

theorem gap_anti (h : A ⊆ B) : gaps B T ⊆ gaps A T := by
  intro w hw
  obtain ⟨s,f⟩ := gap_iff.mp hw
  exact gap_iff.mpr ⟨s, fun v hv => f v (h hv)⟩

omit [DecidableEq X] in
theorem mem_small : T ∈ small U k ↔ T ⊆ U ∧ T.card < k := by
  simp [small]

theorem Low.restrict (lo : Low U k H) (h : A ⊆ H) : Low U k A := by
  refine ⟨h.trans lo.1, ?_⟩
  intro T s n
  obtain ⟨w,hw⟩ := lo.2 _ s n
  exact ⟨w,gap_anti h hw⟩

theorem Low.owned (lo : Low U k H) (h : a ∈ H) : a ⊆ U :=
  mem_powerset.mp (lo.1 h)

/-- The upper half of the sandwich bound, with the ambient domain explicit. -/
theorem Low.sauer (h : Low U k H) : H.card ≤ (small U k).card := by
  apply (card_le_card_shatterer H).trans
  apply card_le_card
  intro S hS
  have shattered := mem_shatterer.mp hS
  obtain ⟨w,hw,sub⟩ := shattered.exists_superset
  have s := sub.trans (h.owned hw)
  refine mem_small.mpr ⟨s, ?_⟩
  by_contra! e
  obtain ⟨T,t,r⟩ := exists_subset_card_eq e
  obtain ⟨m,hm⟩ := h.2 T (t.trans s) r
  obtain ⟨q,hq,b⟩ := (shattered.mono_right t) (gap_iff.mp hm).1
  exact (gap_iff.mp hm).2 _ hq b

theorem Sharp.low (h : Sharp U k H) : Low U k H := by
  refine ⟨h.1, fun T s r => card_pos.mp ?_⟩
  rw [h.2.2.1 _ s r]
  decide

theorem Low.zero (h : Low U 0 H) : H = ∅ := by
  simpa [small] using h.sauer

/-- A row violating no gap would enlarge the family at the same bound. -/
theorem MaximalSize.closed (h : MaximalSize U k H) (s : a ⊆ U) (ha : a ∉ H) :
    ∃ T ⊆ U, T.card = k ∧ T ∩ a ∈ gaps H T := by
  by_contra! hnone
  have more : Low U k (insert a H) := by
    refine ⟨insert_subset (mem_powerset.mpr s) h.1.1, ?_⟩
    intro T u t
    obtain ⟨w,hw⟩ := h.1.2 T u t
    refine ⟨w,gap_iff.mpr ⟨(gap_iff.mp hw).1, ?_⟩⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · intro he
      exact hnone T u t (he.symm ▸ hw)
    · exact (gap_iff.mp hw).2 _ hv
  have b := more.sauer
  rw [card_insert_of_notMem ha,h.2] at b
  omega

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

/-- Build two layers at the new site. -/
def layers (i : X) (A B : Finset (Finset X)) :=
  A ∪ B.image (insert i)

theorem mem_layers : a ∈ layers i A B ↔ a ∈ A ∨ ∃ b ∈ B, insert i b = a := by
  simp [layers]

omit [DecidableEq X] in
theorem away (hi : i ∉ U) (s : a ⊆ U) : i ∉ a := fun q => hi (s q)

theorem layer_sub (s : A ⊆ U.powerset) (t : B ⊆ U.powerset) :
    layers i A B ⊆ (insert i U).powerset := by
  intro a ha
  apply mem_powerset.mpr
  rcases mem_layers.mp ha with ha | ⟨v,hv,rfl⟩
  · exact (mem_powerset.mp (s ha)).trans (subset_insert ..)
  · exact insert_subset_insert i (mem_powerset.mp (t hv))

theorem layer_card (hi : i ∉ U) (s : A ⊆ U.powerset) (t : B ⊆ U.powerset) :
    (layers i A B).card = A.card + B.card := by
  have e : Disjoint A (B.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro a ha h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact away hi (mem_powerset.mp (s ha)) (mem_insert_self i b)
  unfold layers
  rw [card_union_of_disjoint e, card_image_of_injOn]
  intro a ha b hb h
  have f := congrArg (fun c : Finset X => c.erase i) h
  simpa [away hi (mem_powerset.mp (t ha)),away hi (mem_powerset.mp (t hb))] using f

theorem peel_row (s : a ⊆ insert i U) : a.erase i ⊆ U := by
  intro x hx
  have h := mem_erase.mp hx
  exact (mem_insert.mp (s h.2)).resolve_left h.1

theorem split_row (s : a ⊆ insert i U) :
    a ⊆ U ∨ ∃ b ⊆ U, insert i b = a := by
  by_cases h : i ∈ a
  · exact .inr ⟨_, peel_row s, insert_erase h⟩
  · exact .inl (by simpa [h] using peel_row s)

omit [DecidableEq X] in
theorem small_sub : small U k ⊆ U.powerset := fun _ h => mem_powerset.mpr (mem_small.mp h).1

theorem small_card (hi : i ∉ U) :
    (small (insert i U) (k+1)).card = (small U (k+1)).card + (small U k).card := by
  rw [← layer_card hi small_sub small_sub]
  congr 1
  ext a
  rw [mem_small, mem_layers]
  constructor
  · rintro ⟨s,t⟩
    rcases split_row s with q | ⟨b,q,rfl⟩
    · exact .inl (mem_small.mpr ⟨q,t⟩)
    · rw [card_insert_of_notMem (away hi q)] at t
      exact .inr ⟨_,mem_small.mpr ⟨q, Nat.lt_of_succ_lt_succ t⟩,rfl⟩
  · intro e
    refine ⟨mem_powerset.mp (layer_sub small_sub small_sub (mem_layers.mpr e)), ?_⟩
    rcases e with h|⟨b,h,rfl⟩
    · exact (mem_small.mp h).2
    obtain ⟨s,t⟩ := mem_small.mp h
    rw [card_insert_of_notMem (away hi s)]
    exact Nat.succ_lt_succ t

def project (U : Finset X) (H : Finset (Finset X)) :=
  H.image (fun h => U ∩ h)

def twin (i : X) (U : Finset X) (H : Finset (Finset X)) :=
  U.powerset.filter (fun h => h ∈ H ∧ insert i h ∈ H)

theorem mem_twin : a ∈ twin i U H ↔ a ⊆ U ∧ a ∈ H ∧ insert i a ∈ H := by
  simp [twin]

theorem inter_layer (hi : i ∉ U) (s : a ⊆ insert i U) :
    U ∩ a = a.erase i := by
  ext x
  simp only [mem_inter, mem_erase]
  exact ⟨fun h => ⟨by rintro rfl; exact hi h.1,h.2⟩,
    fun h => ⟨(mem_insert.mp (s h.2)).resolve_left h.1,h.2⟩⟩

theorem mem_project (hi : i ∉ U) (s : H ⊆ (insert i U).powerset) :
    a ∈ project U H ↔ a ⊆ U ∧ (a ∈ H ∨ insert i a ∈ H) := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    refine ⟨inter_subset_left, ?_⟩
    rw [inter_layer hi (mem_powerset.mp (s hb))]
    by_cases e : i ∈ b
    · exact .inr (by rwa [insert_erase e])
    · exact .inl (by rwa [erase_eq_of_notMem e])
  · rintro ⟨t,ha|ha⟩
    · exact mem_image.mpr ⟨a,ha,inter_eq_right.mpr t⟩
    · refine mem_image.mpr ⟨_,ha,?_⟩
      rw [inter_layer hi (insert_subset_insert i t), erase_insert (away hi t)]

theorem split_card (hi : i ∉ U) (s : H ⊆ (insert i U).powerset) :
    H.card = (project U H).card + (twin i U H).card := by
  let L := U.powerset.filter (fun a => a ∈ H)
  let R := U.powerset.filter (fun a => insert i a ∈ H)
  have e : H = layers i L R := by
    ext a
    rw [mem_layers]
    constructor
    · intro ha
      rcases split_row (mem_powerset.mp (s ha)) with t|⟨b,t,rfl⟩
      · exact .inl (mem_filter.mpr ⟨mem_powerset.mpr t,ha⟩)
      · exact .inr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr t,ha⟩,rfl⟩
    · rintro (ha|⟨b,hb,rfl⟩)
      · exact (mem_filter.mp ha).2
      · exact (mem_filter.mp hb).2
  have p : project U H = L ∪ R := by
    ext a
    simp [mem_project hi s,L,R,and_or_left]
  have q : twin i U H = L ∩ R := by
    ext a
    simp [mem_twin,L,R,and_assoc,and_left_comm]
  rw [p,q,card_union_add_card_inter, e, layer_card hi (show L ⊆ _ from filter_subset ..)
    (show R ⊆ _ from filter_subset ..)]

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

theorem project_sub : project U H ⊆ U.powerset := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  exact mem_powerset.mpr inter_subset_left

theorem project_self (h : H ⊆ U.powerset) : project U H = H := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rwa [inter_eq_right.mpr (mem_powerset.mp (h hb))]
  · intro ha
    exact mem_image.mpr ⟨_,ha,inter_eq_right.mpr (mem_powerset.mp (h ha))⟩

theorem project_project (s : T ⊆ U) : project T (project U H) = project T H := by
  simp only [project,image_image,Function.comp_def,← inter_assoc,inter_eq_left.mpr s]

theorem project_gap (s : T ⊆ U) : gaps (project U H) T = gaps H T := by
  change T.powerset \ project T (project U H) = T.powerset \ project T H
  rw [project_project s]

theorem Low.project (h : Low U k H) (s : T ⊆ U) : Low T k (GapFaces.project T H) := by
  refine ⟨project_sub,fun I t r => ?_⟩
  rw [project_gap t]
  exact h.2 I (t.trans s) r

theorem inter_both (i : X) (a b : Finset X) :
    insert i a ∩ insert i b = insert i (a ∩ b) := by
  ext x
  simp [or_and_left]

/-- A forbidden word descends to the class having both extensions. -/
theorem gap_twin (hi : i ∉ U) (hw : w ∈ gaps H (insert i T)) :
    w.erase i ∈ gaps (twin i U H) T := by
  obtain ⟨l,f⟩ := gap_iff.mp hw
  refine gap_iff.mpr ⟨peel_row l, ?_⟩
  intro v hv eq
  obtain ⟨vU,v0,v1⟩ := mem_twin.mp hv
  by_cases q : i ∈ w
  · apply f _ v1
    rw [inter_both,eq,insert_erase q]
  · apply f _ v0
    rw [insert_inter_of_notMem (away hi vU),eq,erase_eq_of_notMem q]

theorem Low.twin (hi : i ∉ U) (h : Low (insert i U) (k+1) H) :
    Low U k (GapFaces.twin i U H) := by
  refine ⟨filter_subset .., ?_⟩
  intro T s r
  obtain ⟨w,hw⟩ := h.2 (insert i T) (insert_subset_insert i s)
    ((card_insert_of_notMem (away hi s)).trans (congrArg Nat.succ r))
  exact ⟨_,gap_twin hi hw⟩

theorem Low.twin_bound (hi : i ∉ U) (h : Low (insert i U) (k+1) H)
    {r : ℕ} (size : (small (insert i U) (k+1)).card ≤ H.card + r) :
    (small U k).card ≤ (GapFaces.twin i U H).card + r := by
  have p := (h.project (subset_insert i U)).sauer
  rw [small_card hi,split_card hi h.1] at size
  omega

/-- Projection cannot increase the deficit from the Sauer bound. -/
theorem Low.deficit (h : Low U (k+1) H) {r : ℕ}
    (size : (small U (k+1)).card ≤ H.card + r) (s : T ⊆ U) :
    (small T (k+1)).card ≤ (GapFaces.project T H).card + r := by
  induction U using Finset.strongInductionOn generalizing H with
  | _ U ih =>
    by_cases e : T = U
    · subst U
      rwa [project_self h.1]
    obtain ⟨i,hi,ht⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨s,e⟩)
    have t : T ⊆ U.erase i := subset_erase.mpr ⟨s,ht⟩
    have g : Low (insert i (U.erase i)) (k+1) H := by rwa [insert_erase hi]
    have a := (Low.twin (notMem_erase i U) g).sauer
    have cnt := split_card (notMem_erase i U) g.1
    have cap : (small U (k+1)).card =
        (small (U.erase i) (k+1)).card + (small (U.erase i) k).card := by
      simpa [insert_erase hi] using small_card (k := k) (notMem_erase i U)
    have need : (small (U.erase i) (k+1)).card ≤
        (GapFaces.project (U.erase i) H).card + r := by omega
    have q := ih _ (erase_ssubset hi) (h.project (erase_subset i U)) need t
    rwa [project_project t] at q

end GapFaces

namespace GapFaces

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {k d : ℕ}
  {H A B : Finset (Finset X)} {U T I a w : Finset X}

theorem MaximalSize.project (m : MaximalSize U k H) (s : T ⊆ U) :
    MaximalSize T k (GapFaces.project T H) := by
  have p := m.1.project s
  refine ⟨p,le_antisymm p.sauer ?_⟩
  cases k with
  | zero => simp [small]
  | succ k =>
    simpa using m.1.deficit (r := 0) (by simpa only [Nat.add_zero] using m.2.ge) s

omit [DecidableEq X] in
theorem small_of_short (n : U.card < k) : small U k = U.powerset := by
  apply Finset.Subset.antisymm small_sub
  intro a ha
  have h := mem_powerset.mp ha
  exact mem_small.mpr ⟨h,(card_le_card h).trans_lt n⟩

theorem small_of_eq (n : U.card = k) : small U k = U.powerset.erase U := by
  ext a
  rw [mem_small,mem_erase,mem_powerset]
  constructor
  · rintro ⟨s,t⟩
    exact ⟨fun eq => by rw [eq,n] at t; exact lt_irrefl _ t,s⟩
  · exact fun h => ⟨h.2,(card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.2,h.1⟩)).trans_eq n⟩

theorem MaximalSize.sharp (m : MaximalSize U k H) : Sharp U k H := by
  refine ⟨m.1.1,?_,?_,fun a s t => m.closed s t⟩
  · intro T s n
    have e := (m.project s).2
    rw [small_of_short n] at e
    have q : GapFaces.project T H = T.powerset := eq_of_subset_of_card_le project_sub e.ge
    change T.powerset \ GapFaces.project T H = ∅
    simp [q]
  · intro T s n
    have e := (m.project s).2
    rw [small_of_eq n,card_erase_of_mem (mem_powerset.mpr (Subset.refl _))] at e
    change (T.powerset \ GapFaces.project T H).card = 1
    rw [card_sdiff_of_subset project_sub,e]
    have pos : 0 < T.powerset.card := card_pos.mpr ⟨T,mem_powerset.mpr (Subset.refl _)⟩
    omega

theorem MaximalSize.twin (hi : i ∉ U) (m : MaximalSize (insert i U) (k+1) H) :
    MaximalSize U k (GapFaces.twin i U H) := by
  have t := Low.twin hi m.1
  refine ⟨t,le_antisymm t.sauer ?_⟩
  simpa using Low.twin_bound hi m.1 (r := 0) (by simpa only [Nat.add_zero] using m.2.ge)

end GapFaces
