import Mathlib

/-
MIT License

Copyright (c) 2026 David Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner.Search

variable {X T : Type*} [DecidableEq X]

 
def IsCover (A : X → Finset T) (C : Finset X) : Prop := ∀ t : T, ∃ x ∈ C, t ∈ A x

 
def IsMinCover (A : X → Finset T) (C : Finset X) : Prop :=
  IsCover A C ∧ ∀ C' : Finset X, C' ⊂ C → ¬ IsCover A C'

 
def InE (A : X → Finset T) (K : ℕ) (S R C : Finset X) : Prop :=
  IsMinCover A C ∧ S ⊆ C ∧ C \ S ⊆ R ∧ C.card ≤ K

theorem IsCover.mono {A : X → Finset T} {C C' : Finset X} (h : IsCover A C) (hsub : C ⊆ C') :
    IsCover A C' := by
  intro t
  obtain ⟨x, hx, ht⟩ := h t
  exact ⟨x, hsub hx, ht⟩

 

 
theorem eq_of_inE_of_cover {A : X → Finset T} {K : ℕ} {S R C : Finset X}
    (hS : IsCover A S) (hC : InE A K S R C) : C = S := by
  by_contra hne
  have hss : S ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hC.2.1, fun h => hne h.symm⟩
  exact hC.1.2 S hss hS

 
theorem inE_insert_iff {A : X → Finset T} {K : ℕ} {S R : Finset X} {x : X} (hx : x ∈ R)
    (C : Finset X) :
    InE A K (insert x S) (R.erase x) C ↔ InE A K S R C ∧ x ∈ C := by
  constructor
  · rintro ⟨hmin, hS, hR, hK⟩
    have hxC : x ∈ C := hS (Finset.mem_insert_self x S)
    refine ⟨⟨hmin, (Finset.subset_insert x S).trans hS, ?_, hK⟩, hxC⟩
    intro y hy
    rw [Finset.mem_sdiff] at hy
    by_cases hyx : y = x
    · rw [hyx]; exact hx
    · have hy' : y ∈ C \ insert x S := by
        rw [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨hy.1, fun h => h.elim hyx hy.2⟩
      exact Finset.mem_of_mem_erase (hR hy')
  · rintro ⟨⟨hmin, hS, hR, hK⟩, hxC⟩
    refine ⟨hmin, Finset.insert_subset hxC hS, ?_, hK⟩
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, hR (Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩)⟩

 
theorem inE_erase_iff {A : X → Finset T} {K : ℕ} {S R : Finset X} {x : X} (hxS : x ∉ S)
    (C : Finset X) :
    InE A K S (R.erase x) C ↔ InE A K S R C ∧ x ∉ C := by
  constructor
  · rintro ⟨hmin, hS, hR, hK⟩
    refine ⟨⟨hmin, hS, fun y hy => Finset.mem_of_mem_erase (hR hy), hK⟩, fun hxC => ?_⟩
    have h := hR (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)
    exact (Finset.mem_erase.mp h).1 rfl
  · rintro ⟨⟨hmin, hS, hR, hK⟩, hxC⟩
    refine ⟨hmin, hS, fun y hy => Finset.mem_erase.mpr ⟨?_, hR hy⟩, hK⟩
    intro hyx
    rw [hyx] at hy
    exact hxC (Finset.mem_sdiff.mp hy).1

 
inductive Run (A : X → Finset T) (K : ℕ) : Finset X → Finset X → List (Finset X) → Prop
  | prune {S R : Finset X} (h : ∀ C, ¬ InE A K S R C) : Run A K S R []
  | delete {S R R' : Finset X} {out : List (Finset X)} (hsub : R' ⊆ R)
      (h : ∀ C, InE A K S R C → C \ S ⊆ R') (hrun : Run A K S R' out) : Run A K S R out
  | emit {S R : Finset X} (hmin : IsMinCover A S) (hK : S.card ≤ K) : Run A K S R [S]
  | skip {S R : Finset X} (hcov : IsCover A S) (hno : ¬ (IsMinCover A S ∧ S.card ≤ K)) :
      Run A K S R []
  | split {S R : Finset X} {out₁ out₂ : List (Finset X)} (x : X) (hx : x ∈ R) (hxS : x ∉ S)
      (h₁ : Run A K (insert x S) (R.erase x) out₁) (h₂ : Run A K S (R.erase x) out₂) :
      Run A K S R (out₁ ++ out₂)


 
theorem Run.sound_complete {A : X → Finset T} {K : ℕ} {S R : Finset X} {out : List (Finset X)}
    (h : Run A K S R out) : out.Nodup ∧ ∀ C, C ∈ out ↔ InE A K S R C := by
  induction h with
  | prune h =>
    exact ⟨List.nodup_nil, fun C => ⟨fun hC => by simp at hC, fun hC => absurd hC (h C)⟩⟩
  | delete hsub h _ ih =>
    refine ⟨ih.1, fun C => (ih.2 C).trans ⟨?_, ?_⟩⟩
    · rintro ⟨hmin, hS, hR, hK⟩
      exact ⟨hmin, hS, hR.trans hsub, hK⟩
    · intro hC
      exact ⟨hC.1, hC.2.1, h C hC, hC.2.2.2⟩
  | emit hmin hK =>
    refine ⟨List.nodup_singleton _, fun C => ?_⟩
    rw [List.mem_singleton]
    constructor
    · intro hCS
      rw [hCS]
      exact ⟨hmin, Finset.Subset.refl _, by simp, hK⟩
    · intro hC
      exact eq_of_inE_of_cover hmin.1 hC
  | skip hcov hno =>
    refine ⟨List.nodup_nil, fun C => ⟨fun hC => by simp at hC, fun hC => ?_⟩⟩
    have hCS := eq_of_inE_of_cover hcov hC
    rw [hCS] at hC
    exact absurd ⟨hC.1, hC.2.2.2⟩ hno
  | split x hx hxS _ _ ih₁ ih₂ =>
    refine ⟨List.Nodup.append ih₁.1 ih₂.1 ?_, fun C => ?_⟩
    · intro C h1 h2
      exact ((inE_erase_iff hxS C).mp ((ih₂.2 C).mp h2)).2
        ((inE_insert_iff hx C).mp ((ih₁.2 C).mp h1)).2
    · rw [List.mem_append, ih₁.2 C, ih₂.2 C, inE_insert_iff hx C, inE_erase_iff hxS C]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hxC : x ∈ C
        · exact Or.inl ⟨h, hxC⟩
        · exact Or.inr ⟨h, hxC⟩


 
theorem no_candidate {A : X → Finset T} {K : ℕ} {S R : Finset X} (u : T)
    (huS : ∀ x ∈ S, u ∉ A x) (huR : ∀ x ∈ R, u ∉ A x) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  obtain ⟨x, hxC, hux⟩ := hC.1.1 u
  by_cases hxS : x ∈ S
  · exact huS x hxS hux
  · exact huR x (hC.2.2.1 (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)) hux

 
theorem no_slot {A : X → Finset T} {K : ℕ} {S R : Finset X} (hnc : ¬ IsCover A S)
    (hK : K ≤ S.card) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  have hCS : C = S := (Finset.eq_of_subset_of_card_le hC.2.1 (hC.2.2.2.trans hK)).symm
  rw [hCS] at hC
  exact hnc hC.1.1

 

section Gain

variable [DecidableEq T]

 
def gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (x : X) : ℕ :=
  ∑ t ∈ U.filter (fun t => t ∈ A x), w t


 
def IsTop (f : X → ℕ) (R : Finset X) (s b : ℕ) : Prop :=
  ∀ Y : Finset X, Y ⊆ R → Y.card ≤ s → ∑ y ∈ Y, f y ≤ b

 
theorem weight_le_sum_gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y : Finset X)
    (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) :
    ∑ t ∈ U, w t ≤ ∑ x ∈ Y, gain A w U x := by
  have hswap : ∑ x ∈ Y, gain A w U x = ∑ t ∈ U, ∑ x ∈ Y, (if t ∈ A x then w t else 0) := by
    unfold gain
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨x, hx, htx⟩ := hcov t ht
  calc w t = (if t ∈ A x then w t else 0) := by rw [if_pos htx]
    _ ≤ ∑ x ∈ Y, (if t ∈ A x then w t else 0) :=
        Finset.single_le_sum (f := fun x => if t ∈ A x then w t else 0)
          (fun _ _ => Nat.zero_le _) hx

 
theorem bound_B (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X) (s b : ℕ)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x)
    (htop : IsTop (gain A w U) R s b) : ∑ t ∈ U, w t ≤ b :=
  (weight_le_sum_gain A w U Y hcov).trans (htop Y hY hcard)

 
theorem bound_E (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X) (s b : ℕ) (x : X)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) (hx : x ∈ Y)
    (htop : IsTop (gain A w U) R (s - 1) b) : ∑ t ∈ U, w t ≤ gain A w U x + b := by
  have h1 := weight_le_sum_gain A w U Y hcov
  have h2 : gain A w U x + ∑ y ∈ Y.erase x, gain A w U y = ∑ y ∈ Y, gain A w U y :=
    Finset.add_sum_erase Y (gain A w U) hx
  have hc : (Y.erase x).card ≤ s - 1 := by
    rw [Finset.card_erase_of_mem hx]; omega
  have h3 := htop (Y.erase x) ((Finset.erase_subset x Y).trans hY) hc
  omega

variable [Fintype T]

 
def uncov (A : X → Finset T) (S : Finset X) : Finset T :=
  Finset.univ.filter (fun t => ∀ x ∈ S, t ∉ A x)

theorem cover_of_inE {A : X → Finset T} {K : ℕ} {S R C : Finset X} (hC : InE A K S R C) :
    ∀ t ∈ uncov A S, ∃ x ∈ C \ S, t ∈ A x := by
  intro t ht
  obtain ⟨x, hxC, htx⟩ := hC.1.1 t
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hxC, fun hxS => ?_⟩, htx⟩
  exact (Finset.mem_filter.mp ht).2 x hxS htx

theorem card_sdiff_le_slots {K : ℕ} {S C : Finset X} (hS : S ⊆ C) (hK : C.card ≤ K) :
    (C \ S).card ≤ K - S.card := by
  have h := Finset.card_sdiff_add_card_eq_card hS
  omega

 
theorem prune_B {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card) b)
    (hfail : b < ∑ t ∈ uncov A S, w t) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  have h := bound_B A w (uncov A S) (C \ S) R (K - S.card) b hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) htop
  omega

 
theorem prune_E {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (x : X) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card - 1) b)
    (hfail : gain A w (uncov A S) x + b < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x := by
  intro C hC y hy
  refine Finset.mem_erase.mpr ⟨?_, hC.2.2.1 hy⟩
  intro hyx
  rw [hyx] at hy
  have h := bound_E A w (uncov A S) (C \ S) R (K - S.card) b x hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) hy htop
  omega


 
theorem Run.of_prune_B {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card) b)
    (hfail : b < ∑ t ∈ uncov A S, w t) : Run A K S R [] :=
  Run.prune (prune_B w b htop hfail)

theorem Run.of_prune_E {A : X → Finset T} {K : ℕ} {S R : Finset X} {out : List (Finset X)}
    (w : T → ℕ) (x : X) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card - 1) b)
    (hfail : gain A w (uncov A S) x + b < ∑ t ∈ uncov A S, w t)
    (hrun : Run A K S (R.erase x) out) : Run A K S R out :=
  Run.delete (Finset.erase_subset x R) (prune_E w x b htop hfail) hrun

end Gain

 

section Symmetry

variable {G : Type*} [Group G] [MulAction G X] [MulAction G T]

 
def act (g : G) (C : Finset X) : Finset X := C.image (fun y => g • y)

theorem mem_act {g : G} {C : Finset X} {y : X} : y ∈ act g C ↔ g⁻¹ • y ∈ C := by
  unfold act
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy, inv_smul_smul]
    exact hx
  · intro h
    exact ⟨g⁻¹ • y, h, smul_inv_smul g y⟩

theorem smul_mem_act {g : G} {C : Finset X} {x : X} : g • x ∈ act g C ↔ x ∈ C := by
  rw [mem_act, inv_smul_smul]

theorem act_mul (g' g : G) (C : Finset X) : act g' (act g C) = act (g' * g) C := by
  ext y
  simp only [mem_act, mul_inv_rev, mul_smul]

theorem card_act (g : G) (C : Finset X) : (act g C).card = C.card :=
  Finset.card_image_of_injective C (MulAction.injective g)

theorem act_subset {g : G} {C D : Finset X} (h : C ⊆ D) : act g C ⊆ act g D :=
  Finset.image_subset_image h

 
theorem isMinCover_iff_erase {A : X → Finset T} {C : Finset X} :
    IsMinCover A C ↔ IsCover A C ∧ ∀ x ∈ C, ¬ IsCover A (C.erase x) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx => h2 _ (Finset.erase_ssubset hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun C' hC' hcov => ?_⟩
    obtain ⟨x, hxC, hxC'⟩ := Finset.exists_of_ssubset hC'
    exact h2 x hxC (hcov.mono (Finset.subset_erase.mpr ⟨hC'.1, hxC'⟩))

theorem isCover_act {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x)
    {C : Finset X} (hC : IsCover A C) (g : G) : IsCover A (act g C) := by
  intro t
  obtain ⟨x, hx, ht⟩ := hC (g⁻¹ • t)
  refine ⟨g • x, smul_mem_act.mpr hx, ?_⟩
  have h := (hA g x (g⁻¹ • t)).mpr ht
  rw [smul_inv_smul] at h
  exact h

 
theorem isMinCover_act {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x)
    {C : Finset X} (hC : IsMinCover A C) (g : G) : IsMinCover A (act g C) := by
  rw [isMinCover_iff_erase] at hC ⊢
  refine ⟨isCover_act hA hC.1 g, fun y hy hcov => ?_⟩
  have hx : g⁻¹ • y ∈ C := mem_act.mp hy
  apply hC.2 (g⁻¹ • y) hx
  intro t
  obtain ⟨z, hz, htz⟩ := hcov (g • t)
  obtain ⟨hzy, hzC⟩ := Finset.mem_erase.mp hz
  refine ⟨g⁻¹ • z, Finset.mem_erase.mpr ⟨fun h => hzy (MulAction.injective g⁻¹ h),
    mem_act.mp hzC⟩, ?_⟩
  have h := hA g (g⁻¹ • z) t
  rw [smul_inv_smul] at h
  exact h.mp htz


 
theorem orbit_representatives_complete {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x) (K : ℕ)
    (Vis : Set (Finset X)) (hroot : (∅ : Finset X) ∈ Vis)
    (hstep : ∀ S ∈ Vis, ¬ IsCover A S → S.card < K →
      ∃ u : T, (∀ x ∈ S, u ∉ A x) ∧
        ∀ x : X, u ∈ A x → ∃ g : G, act g (insert x S) ∈ Vis)
    (C : Finset X) (hC : IsMinCover A C) (hCK : C.card ≤ K) :
    ∃ g : G, act g C ∈ Vis := by
  have key : ∀ k, k ≤ C.card → ∃ g : G, ∃ S ∈ Vis, S ⊆ act g C ∧ S.card = k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1, ∅, hroot, Finset.empty_subset _, Finset.card_empty⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, S, hSV, hSsub, hScard⟩ := ih (by omega)
      have hmin := isMinCover_act hA hC g
      have hcardC : (act g C).card = C.card := card_act g C
      have hne : S ≠ act g C := by
        intro h
        rw [h, hcardC] at hScard
        omega
      have hnc : ¬ IsCover A S :=
        hmin.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hne⟩)
      obtain ⟨u, hu, hext⟩ := hstep S hSV hnc (by omega)
      obtain ⟨x, hxC, hux⟩ := hmin.1 u
      have hxS : x ∉ S := fun h => hu x h hux
      obtain ⟨g', hg'⟩ := hext x hux
      refine ⟨g' * g, act g' (insert x S), hg', ?_, ?_⟩
      · rw [← act_mul]
        exact act_subset (Finset.insert_subset hxC hSsub)
      · rw [card_act, Finset.card_insert_eq_ite, if_neg hxS, hScard]
  obtain ⟨g, S, hSV, hSsub, hScard⟩ := key C.card le_rfl
  have hSeq : S = act g C :=
    Finset.eq_of_subset_of_card_le hSsub (le_of_eq (by rw [card_act, hScard]))
  rw [hSeq] at hSV
  exact ⟨g, hSV⟩

end Symmetry

end LRSevenPort.LonelyRunner.Search
