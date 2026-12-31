import Mathlib

/-!
Coordinate replication for Boolean classes of VC dimension at most two.

The saturation argument adapts the cloning principle in Frankl et al.,
*VC-saturated set systems*, Proposition 4. Here a surjection describes all
copies at once. The proof compares sections that differ at one coordinate.
The final lemma also permits single flips of the replicated baseline.
-/

namespace PairRep

open scoped Classical

variable {X Y : Type}

/-- Every triple of distinct coordinates omits some Boolean word. -/
def VC2 (H : Set (X → Bool)) : Prop :=
  ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
    ∃ u v w : Bool, ∀ h ∈ H, h x = u → h y = v → h z = w → False

def Sat (H : Set (X → Bool)) : Prop :=
  ∀ f, VC2 (insert f H) → f ∈ H

def Separated (H : Set (X → Bool)) : Prop :=
  ∀ h ∈ H, ∀ k ∈ H, ∀ x : X, (∀ z, z ≠ x → h z = k z) → h = k

def pull (q : Y → X) (H : Set (X → Bool)) : Set (Y → Bool) :=
  {f | ∃ h ∈ H, f = h ∘ q}

def Aug (H : Set (X → Bool)) (a : X → Bool) : Set (X → Bool) :=
  {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}

variable {H : Set (X → Bool)} {q : Y → X}

/-- Equivalence with the finite-sample shattering bound. -/
theorem vc2_iff_finset : VC2 H ↔
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ 2 := by
  constructor
  · intro hv D covers
    by_contra! hlarge
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlarge
    obtain ⟨u, v, w, miss⟩ := hv x y z hxy hxz hyz
    obtain ⟨h, hh, fit⟩ := covers (fun t => if t = x then u else if t = y then v else w)
    apply miss h hh
    · simpa using fit x hx
    · simpa [hxy.symm] using fit y hy
    · simpa [hxz.symm, hyz.symm] using fit z hz
  · intro hv x y z hxy hxz hyz
    by_contra! hall
    have count : ({x, y, z} : Finset X).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxz, hyz⟩
    apply (show ¬ ({x, y, z} : Finset X).card ≤ 2 by omega)
    apply hv
    intro f
    obtain ⟨h, hh, hx, hy, hz, _⟩ := hall (f x) (f y) (f z)
    refine ⟨h, hh, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

theorem VC2.mono {G : Set (X → Bool)} (hv : VC2 H) (hGH : G ⊆ H) : VC2 G := by
  intro x y z hxy hxz hyz
  obtain ⟨u, v, w, miss⟩ := hv x y z hxy hxz hyz
  exact ⟨u, v, w, fun f hf => miss f (hGH hf)⟩

/-- On three different fibers, transfer the trace to the base class.
On a repeated fiber it suffices to rule out one completion of the labels 1 and 0. -/
theorem vc2_transfer (q : Y → X) {K : Set (Y → Bool)} (hv : VC2 H)
    (same : ∀ x y z, x ≠ z → y ≠ z → q x = q y →
      ∃ b : Bool, ∀ f ∈ K, f x = true → f y = false → f z ≠ b)
    (diff : ∀ x y z, q x ≠ q y → q x ≠ q z → q y ≠ q z →
      ∀ f ∈ K, ∃ h ∈ H, h (q x) = f x ∧ h (q y) = f y ∧ h (q z) = f z) :
    VC2 K := by
  intro x y z hxy hxz hyz
  by_cases exy : q x = q y
  · obtain ⟨b, miss⟩ := same x y z hxz hyz exy
    exact ⟨true, false, b, miss⟩
  by_cases exz : q x = q z
  · obtain ⟨b, miss⟩ := same x z y hxy hyz.symm exz
    exact ⟨true, b, false, fun f hf u v w => miss f hf u w v⟩
  by_cases eyz : q y = q z
  · obtain ⟨b, miss⟩ := same y z x hxy.symm hxz.symm eyz
    exact ⟨b, true, false, fun f hf u v w => miss f hf v w u⟩
  obtain ⟨u, v, w, miss⟩ := hv (q x) (q y) (q z) exy exz eyz
  refine ⟨u, v, w, ?_⟩
  intro f hf hx hy hz
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := diff x y z exy exz eyz f hf
  exact miss h hh (h₁.trans hx) (h₂.trans hy) (h₃.trans hz)

theorem vc2_pull (q : Y → X) (hv : VC2 H) : VC2 (pull q H) := by
  refine vc2_transfer q hv ?_ ?_
  · intro x y z _ _ eq
    refine ⟨false, ?_⟩
    rintro _ ⟨h, _, rfl⟩ hx hy _
    exact Bool.noConfusion (hx.symm.trans ((congrArg h eq).trans hy))
  · rintro x y z _ _ _ _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl, rfl, rfl⟩

/-- Each choice of one representative per fiber restricts a permissible
new row to a row of the saturated base class. -/
theorem section_mem (hs : Sat H) {f : Y → Bool} (hf : VC2 (insert f (pull q H)))
    (s : X → Y) (hsec : ∀ x, q (s x) = x) : f ∘ s ∈ H := by
  apply hs
  apply (vc2_pull s hf).mono
  intro g hg
  rcases hg with rfl | hg
  · exact ⟨f, Or.inl rfl, rfl⟩
  · refine ⟨g ∘ q, Or.inr ⟨g, hg, rfl⟩, ?_⟩
    funext x
    simp [hsec]

theorem sat_pull (hq : Function.Surjective q) (hs : Sat H) (hd : Separated H) :
    Sat (pull q H) := by
  intro f hf
  let s (x : X) := (hq x).choose
  have hr (x : X) : q (s x) = x := (hq x).choose_spec
  have base := section_mem hs hf s hr
  refine ⟨f ∘ s, base, ?_⟩
  funext y
  let t (x : X) := if x = q y then y else s x
  have ht (x : X) : q (t x) = x := by
    by_cases he : x = q y
    · subst x
      simp [t]
    · simp [t, he, hr]
  have eq : f ∘ s = f ∘ t := by
    apply hd _ base _ (section_mem hs hf t ht) (q y)
    intro z hz
    simp [t, hz]
  simpa [t] using (congrFun eq (q y)).symm

theorem maximal_pull (hq : Function.Surjective q) (hv : VC2 H) (hs : Sat H)
    (hd : Separated H) :
    VC2 (pull q H) ∧ ∀ K, pull q H ⊆ K → VC2 K → K = pull q H := by
  refine ⟨vc2_pull q hv, ?_⟩
  intro K hsub hk
  refine Set.Subset.antisymm ?_ hsub
  intro f hf
  exact sat_pull hq hs hd f (hk.mono (Set.insert_subset hf hsub))

/-- For a repeated fiber, unequal labels already spend the single flip.
For three different fibers, a flip projects to one flip or no flip. -/
theorem vc2_aug_pull (q : Y → X) {a : X → Bool} (hv : VC2 (Aug H a)) :
    VC2 (Aug (pull q H) (a ∘ q)) := by
  refine vc2_transfer q hv ?_ ?_
  · intro x y z hxz hyz eq
    refine ⟨!(a (q z)), ?_⟩
    intro f hf hx hy hz
    have ne : f x ≠ f y := by simp [hx, hy]
    rcases hf with ⟨h, _, rfl⟩ | rfl | ⟨t, rfl⟩
    · exact ne (congrArg h eq)
    · exact ne (congrArg a eq)
    · have hzt : z ≠ t := by
        rintro rfl
        apply ne
        simp [hxz, hyz, eq]
      exact (Bool.eq_not_iff.mp hz) (by simp [hzt])
  · intro x y z hxy hxz hyz f hf
    rcases hf with ⟨h, hh, rfl⟩ | rfl | ⟨t, rfl⟩
    · exact ⟨h, Or.inl hh, rfl, rfl, rfl⟩
    · exact ⟨a, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
    · by_cases ht : t = x ∨ t = y ∨ t = z
      · refine ⟨_, Or.inr (Or.inr ⟨q t, rfl⟩), ?_⟩
        have ex : q x = q t ↔ x = t := by grind
        have ey : q y = q t ↔ y = t := by grind
        have ez : q z = q t ↔ z = t := by grind
        simp [ex, ey, ez]
      · refine ⟨a, Or.inr (Or.inl rfl), ?_⟩
        have ex : x ≠ t := fun e => ht (Or.inl e.symm)
        have ey : y ≠ t := fun e => ht (Or.inr (Or.inl e.symm))
        have ez : z ≠ t := fun e => ht (Or.inr (Or.inr e.symm))
        simp [ex, ey, ez]

def Good (X : Type) (K : Set (X → Bool)) : Prop :=
  ∃ a : X → Bool, ∀ D : Finset X,
    (∀ f : X → Bool, ∃ h ∈ Aug K a, ∀ x ∈ D, h x = f x) → D.card ≤ 2

theorem good_pull (q : Y → X) (hg : Good X H) : Good Y (pull q H) := by
  obtain ⟨a, ha⟩ := hg
  exact ⟨a ∘ q, vc2_iff_finset.mp (vc2_aug_pull q (vc2_iff_finset.mpr ha))⟩

end PairRep
