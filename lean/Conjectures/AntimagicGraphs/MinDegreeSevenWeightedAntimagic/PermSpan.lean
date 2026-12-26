import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.PermLabels

/-! Linear algebra for augmented columns whose last coordinate equals one. -/
namespace WAM.Perm

variable {ι E : Type} [AddCommGroup E] [Module K E]

def cols (s : Finset ι) (g : ι → E) : Submodule K E :=
  Submodule.span K (g '' ↑s)

variable {s : Finset ι} {g : ι → E} {t : E →ₗ[K] K} {a : ℕ} {r : ι}
    {l : ι → ℕ} {x : E} {P : E → K}

lemma mem_cols (g : ι → E) (hr : r ∈ s) : g r ∈ cols s g :=
  Submodule.subset_span ⟨r, hr, rfl⟩

lemma sum_mem_cols (s : Finset ι) (g : ι → E) : (∑ i ∈ s, g i) ∈ cols s g :=
  (cols s g).sum_mem fun _ hi => mem_cols g hi

lemma wt_mem (s : Finset ι) (g : ι → E) (l : ι → ℕ) : wt s g l ∈ cols s g :=
  (cols s g).sum_mem fun _ hi => (cols s g).smul_mem _ (mem_cols g hi)

lemma wt_t (ht : ∀ i ∈ s, t (g i) = 1) (hl : lab a s l) :
    t (wt s g l) = total a s.card := by
  rw [wt, map_sum, ← hl.sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, ht i hi, smul_eq_mul, mul_one]

lemma sum_t (ht : ∀ i ∈ s, t (g i) = 1) : t (∑ i ∈ s, g i) = (s.card : K) := by
  rw [map_sum]
  exact (Finset.sum_congr rfl ht).trans (by simp)

lemma slice_singleton (ht : ∀ i ∈ s, t (g i) = 1)
    (h : ∀ i ∈ s, g i = g r) (hx : x ∈ cols s g) : x = t x • g r := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [ht i hi, one_smul, h i hi]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    calc
      _ = t y • g r + t z • g r := congrArg₂ (· + ·) hy hz
      _ = _ := by module
  | smul b y _ hy =>
    rw [map_smul, smul_eq_mul, mul_smul]
    exact congrArg (b • ·) hy

lemma nonconstant_cols (ht : ∀ i ∈ s, t (g i) = 1)
    (hx : x ∈ cols s g) (hx' : t x = total a s.card) (hne : P x ≠ 0)
    (h : misses a s g P) (r : ι) : ∃ i ∈ s, g i ≠ g r := by
  by_contra! he
  obtain ⟨l, hl⟩ := lab_exists a s
  have hw := slice_singleton ht he (wt_mem s g l)
  rw [wt_t ht hl] at hw
  have hxw := slice_singleton ht he hx
  rw [hx'] at hxw
  exact hne ((congrArg P (hxw.trans hw.symm)).trans (h l hl))

section Erase
variable [DecidableEq ι]

lemma cols_erase (hr : g r ∈ cols (s.erase r) g) : cols (s.erase r) g = cols s g := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (show ↑(s.erase r) ⊆ (s : Set ι) from
      fun _ hi => Finset.mem_of_mem_erase hi))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases he : i = r
    · rwa [he]
    · exact mem_cols g (Finset.mem_erase.mpr ⟨he, hi⟩)

lemma exists_removable (h : Module.finrank K (cols s g) < s.card) :
    ∃ r ∈ s, cols (s.erase r) g = cols s g := by
  by_contra! hh
  have hl : LinearIndepOn K g (s : Set ι) := by
    apply linearIndepOn_iff_notMem_span.mpr
    intro i hi hm
    rw [← Finset.coe_erase] at hm
    exact hh i hi (cols_erase hm)
  have hr : Module.finrank K (cols s g) = s.card := by
    rw [cols, Set.image_eq_range]
    exact (finrank_span_eq_card hl).trans (Fintype.card_coe s)
  omega

lemma removable_of_sum (hr : r ∈ s) (he : ∑ i ∈ s, g i = (s.card : K) • g r)
    {j : ι} (hj : j ∈ s) (hne : g j ≠ g r) : cols (s.erase j) g = cols s g := by
  have hrj : r ∈ s.erase j :=
    Finset.mem_erase.mpr ⟨fun h => hne (congrArg g h.symm), hr⟩
  apply cols_erase
  have hm := (cols (s.erase j) g).smul_mem (s.card : K) (mem_cols g hrj)
  rw [← he, ← s.sum_erase_add g hj] at hm
  have hb := (cols (s.erase j) g).sub_mem hm (sum_mem_cols _ _)
  convert hb using 1
  abel

end Erase

lemma cols_map (s : Finset ι) (g : ι → E) (f : E →ₗ[K] E) :
    cols s (f ∘ g) = (cols s g).map f := by
  rw [cols, cols, Submodule.map_span, Set.image_image]
  rfl

lemma project_lt {u : E} (hu : u ∈ cols s g) (φ : E →ₗ[K] K) (hφ : φ u = 1) :
    cols s ((LinearMap.id - φ.smulRight u : E →ₗ[K] E) ∘ g) < cols s g := by
  rw [cols_map]
  apply lt_of_le_not_ge
  · rintro _ ⟨y, hy, rfl⟩
    exact (cols s g).sub_mem hy ((cols s g).smul_mem _ hu)
  · intro h
    obtain ⟨y, _, he⟩ := h hu
    change y - φ y • u = u at he
    have hh := congrArg φ he
    rw [map_sub, map_smul, smul_eq_mul, hφ, mul_one, sub_self] at hh
    exact zero_ne_one hh

lemma wt_map (s : Finset ι) (g : ι → E) (l : ι → ℕ) (f : E →ₗ[K] E) :
    wt s (f ∘ g) l = f (wt s g l) := by
  simp only [wt, map_sum, map_smul, Function.comp_apply]

lemma period_smul {u : E} {c : K} (hu : u ∈ cols s g) (htu : t u = 0)
    (h : ∀ y ∈ cols s g, t y = c → P (y + u) = P y)
    (hx : x ∈ cols s g) (htx : t x = c) (b : K) :
    P (x + b • u) = P x := by
  suffices ∀ n : ℕ, P (x + (n : K) • u) = P x by
    simpa using this b.val
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show x + ((n : K) + 1) • u = x + (n : K) • u + u by module]
    have hm := (cols s g).sub_mem hx ((cols s g).neg_mem ((cols s g).smul_mem (n : K) hu))
    rw [sub_neg_eq_add] at hm
    exact (h _ hm (by simp [htx, htu])).trans ih

end WAM.Perm
