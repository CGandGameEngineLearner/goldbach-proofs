import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.PermSpan

/-! A hypothetical polynomial obstruction and the two induction steps. -/
namespace WAM.Perm

variable {ι E : Type} [AddCommGroup E] [Module K E]

/-- A function missing every permutation sum, but nonzero somewhere on their
affine slice. The rank counts the extra coordinate used for the total. -/
structure Miss (a : ℕ) (s : Finset ι) (g : ι → E) (t : E →ₗ[K] K)
    (P : E → K) (d : ℕ) : Prop where
  ones : ∀ i ∈ s, t (g i) = 1
  deg : Deg d P
  vanish : misses a s g P
  witness : ∃ x ∈ cols s g, t x = total a s.card ∧ P x ≠ 0
  bound : Module.finrank K (cols s g) + d ≤ s.card + 1

def Endpoint (s : Finset ι) (g : ι → E) (d : ℕ) : Prop :=
  Module.finrank K (cols s g) + d = s.card + 1 ∧
    (s.card : K) = 0 ∧ (∑ i ∈ s, g i) = 0

def Step (ι : Type) (a : ℕ) (t : E →ₗ[K] K) (b : ℕ) : Prop :=
  ∀ (s : Finset ι) (g : ι → E) (P : E → K) (d : ℕ),
    s.card + Module.finrank K (cols s g) < b → Miss a s g t P d → Endpoint s g d

variable {s : Finset ι} {g : ι → E} {t : E →ₗ[K] K} {a d : ℕ} {r : ι}
    {P : E → K}

lemma Miss.nonempty (h : Miss a s g t P d) : s.Nonempty := by
  by_contra hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hh] at h
  obtain ⟨x, hx, _, hne⟩ := h.witness
  have hx0 : x = 0 := by simpa [cols] using hx
  obtain ⟨l, hl⟩ := lab_exists a (∅ : Finset ι)
  exact hne (by simpa [hx0, wt] using h.vanish l hl)

lemma Miss.pos (h : Miss a s g t P d) : 0 < d := by
  cases d with
  | zero =>
    obtain ⟨x, _, _, hne⟩ := h.witness
    obtain ⟨l, hl⟩ := lab_exists a s
    exact (hne ((h.deg x (wt s g l)).trans (h.vanish l hl))).elim
  | succ => omega

variable [FiniteDimensional K E]

/-- Remove a period in the fixed-total slice by a rank-lowering projection. -/
lemma Miss.no_period (h : Miss a s g t P d)
    (ih : Step ι a t (s.card + Module.finrank K (cols s g)))
    {u : E} (hu : u ∈ cols s g) (htu : t u = 0)
    (hp : ∀ y ∈ cols s g, t y = total a s.card → P (y + u) = P y) :
    u = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hne
  let f : E →ₗ[K] E := LinearMap.id - φ.smulRight u
  have hr : Module.finrank K (cols s (f ∘ g)) < Module.finrank K (cols s g) :=
    Submodule.finrank_lt_finrank_of_lt (project_lt hu φ hφ)
  have hf (y : E) : f y = y - φ y • u := rfl
  have htf (y : E) : t (f y) = t y := by simp [hf, htu]
  have hpf (y : E) (hy : y ∈ cols s g) (hty : t y = total a s.card) : P (f y) = P y := by
    rw [hf, sub_eq_add_neg, ← neg_smul]
    exact period_smul hu htu hp hy hty _
  have hb := h.bound
  have hnew : Miss a s (f ∘ g) t P d := by
    refine ⟨fun i hi => (htf (g i)).trans (h.ones i hi), h.deg, ?_, ?_, by omega⟩
    · intro l hl
      rw [wt_map, hpf _ (wt_mem _ _ _) (wt_t h.ones hl)]
      exact h.vanish l hl
    · obtain ⟨x, hx, htx, hn⟩ := h.witness
      refine ⟨f x, ?_, (htf _).trans htx, by rwa [hpf x hx htx]⟩
      rw [cols_map]
      exact ⟨x, hx, rfl⟩
  have he := (ih s (f ∘ g) P d (by omega) hnew).1
  omega

variable [DecidableEq ι]

lemma cast_card_erase (hr : r ∈ s) :
    (s.card : K) = ((s.erase r).card : K) + 1 := by
  have hh : s.card = (s.erase r).card + 1 := by
    have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨r, hr⟩)
    rw [Finset.card_erase_of_mem hr]
    omega
  exact (congrArg (fun b : ℕ => (b : K)) hh).trans (Nat.cast_succ _)

omit [FiniteDimensional K E] in
lemma lower_slice (ht : ∀ i ∈ s, t (g i) = 1) (hr : r ∈ s)
    (he : cols (s.erase r) g = cols s g) {x : E}
    (hx : x ∈ cols s g) (htx : t x = total a s.card) :
    x - ((a : K) + (s.card : K)) • g r ∈ cols (s.erase r) g ∧
    t (x - ((a : K) + (s.card : K)) • g r) = total a (s.erase r).card := by
  rw [he, map_sub, map_smul, smul_eq_mul, ht r hr, mul_one, htx, total_erase a hr]
  exact ⟨(cols s g).sub_mem hx ((cols s g).smul_mem _ (mem_cols g hr)), by ring⟩

/-- The derivative from inserting a maximum versus a minimum vanishes on
the entire slice. For degree one this needs no removability assumption. -/
lemma Miss.translates (h : Miss a s g t P (d + 1))
    (ih : Step ι a t (s.card + Module.finrank K (cols s g)))
    (hr : r ∈ s) (hred : cols (s.erase r) g = cols s g ∨ d = 0) :
    (∑ i ∈ s, g i) = (s.card : K) • g r := by
  let U : E := (∑ i ∈ s, g i) + (a : K) • g r
  let V : E := ((a : K) + (s.card : K)) • g r
  let Q : E → K := fun x => P (x + U) - P (x + V)
  have hQ : Deg d Q := h.deg.diff U V
  have hv : misses a (s.erase r) g Q := by
    intro l hl
    exact sub_eq_zero.mpr ((h.vanish.low hr hl).trans (h.vanish.high hr hl).symm)
  have hz (y : E) (hy : y ∈ cols s g) (hty : t y = total a s.card) : Q (y - V) = 0 := by
    rcases hred with he | he
    · by_contra hn
      obtain ⟨hy', ht'⟩ := lower_slice h.ones hr he hy hty
      have hcard := Finset.card_erase_of_mem hr
      have hb := h.bound
      have hnew : Miss a (s.erase r) g t Q d :=
        ⟨fun i hi => h.ones i (Finset.mem_of_mem_erase hi), hQ, hv,
          ⟨y - V, hy', ht', hn⟩, by rw [he]; omega⟩
      have hp := Finset.card_pos.mpr h.nonempty
      obtain ⟨_, hd, hsum⟩ := ih _ _ _ _ (by rw [he]; omega) hnew
      have huv : U = V := by
        unfold U V
        rw [← s.sum_erase_add g hr, hsum, cast_card_erase hr, hd]
        module
      exact hn (by simp [Q, huv])
    · subst d
      obtain ⟨l, hl⟩ := lab_exists a (s.erase r)
      exact (hQ _ (wt (s.erase r) g l)).trans (hv l hl)
  have huv : U - V = (∑ i ∈ s, g i) - (s.card : K) • g r := by
    unfold U V
    module
  have hp : U - V = 0 := by
    apply h.no_period ih
    · rw [huv]
      exact (cols s g).sub_mem (sum_mem_cols _ _) ((cols s g).smul_mem _ (mem_cols g hr))
    · rw [huv, map_sub, sum_t h.ones, map_smul, smul_eq_mul, h.ones r hr, mul_one, sub_self]
    · intro y hy hty
      have hw : P (y - V + U) = P (y - V + V) := sub_eq_zero.mp (hz y hy hty)
      rw [show y + (U - V) = y - V + U by abel, hw, sub_add_cancel]
  exact sub_eq_zero.mp (huv.symm.trans hp)

end WAM.Perm
