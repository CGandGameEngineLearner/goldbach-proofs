import Mathlib

theorem Conjectures.SampleCompression.SignedCoordinateInvariance : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  exact ∀ (X Y : Type) [Fintype X] [Fintype Y] (e : X ≃ Y) (flip : Y → Bool)
    (H : Set (X → Bool)) (d k : ℕ),
    let G : Set (Y → Bool) := Set.image
      (fun h : X → Bool => fun y : Y => Bool.xor (h (e.symm y)) (flip y)) H
    (vc X H d ↔ vc Y G d) ∧ (comp X H k ↔ comp Y G k)) := by
  classical
  intro vc real comp X Y _ _ e flip H d k G
  have cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
    cases a <;> cases b <;> rfl
  have transport (A B : Type) (p : B ≃ A) (t : B → Bool)
      (P : Set (A → Bool)) (Q : Set (B → Bool))
      (pull : ∀ g ∈ Q, ∃ h ∈ P, ∀ y, h (p y) = Bool.xor (g y) (t y)) :
      (vc A P d → vc B Q d) ∧ (comp A P k → comp B Q k) := by
    constructor
    · intro hv D hD
      rw [← Finset.card_map (f := p.toEmbedding) (s := D)]
      apply hv
      intro f
      obtain ⟨g, hg, agree⟩ := hD (fun y => Bool.xor (f (p y)) (t y))
      obtain ⟨h, hh, eq⟩ := pull g hg
      refine ⟨h, hh, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      change h (p y) = f (p y)
      rw [eq, agree y hy, cancel]
    · rintro ⟨enc, dec, ok⟩
      let u : (B × Bool) ≃ (A × Bool) := {
        toFun := fun z => (p z.1, Bool.xor z.2 (t z.1))
        invFun := fun z => (p.symm z.1, Bool.xor z.2 (t (p.symm z.1)))
        left_inv := by rintro ⟨y,b⟩; simp [cancel]
        right_inv := by rintro ⟨x,b⟩; simp [cancel] }
      let up (S : Finset (B × Bool)) := S.map u.toEmbedding
      let down (T : Finset (A × Bool)) := T.map u.symm.toEmbedding
      have undo (T) : up (down T) = T := by
        ext z
        simp [up, down, Finset.mem_map]
      refine ⟨fun S => down (enc (up S)), fun M y => Bool.xor (dec (up M) (p y)) (t y), ?_⟩
      rintro S ⟨g, hg, agree⟩
      obtain ⟨h, hh, eq⟩ := pull g hg
      have hr : ∃ h ∈ P, ∀ x b, (x,b) ∈ up S → h x = b := by
        refine ⟨h, hh, ?_⟩
        intro x b hb
        obtain ⟨⟨y,c⟩, hy, he⟩ := Finset.mem_map.mp hb
        change (p y, Bool.xor c (t y)) = (x,b) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [eq, agree y c hy]
      obtain ⟨sub, size, correct⟩ := ok (up S) hr
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (sub ha)
        change u.symm (u w) ∈ S
        rwa [u.symm_apply_apply]
      · simpa only [down, Finset.card_map] using size
      · intro y b hy
        have hm : (p y, Bool.xor b (t y)) ∈ up S :=
          Finset.mem_map.mpr ⟨(y,b), hy, rfl⟩
        change Bool.xor (dec (up (down (enc (up S)))) (p y)) (t y) = b
        rw [undo, correct _ _ hm, cancel]
  have fwd := transport X Y e.symm flip H G (by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, fun y => (cancel _ _).symm⟩)
  have rev := transport Y X e (fun x => flip (e x)) G H (by
    intro h hh
    refine ⟨fun y => Bool.xor (h (e.symm y)) (flip y), ⟨h, hh, rfl⟩, ?_⟩
    intro x
    simp)
  exact ⟨⟨fwd.1, rev.1⟩, ⟨fwd.2, rev.2⟩⟩
