
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValJumps
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A valuation basis and the lower ramification test

With normalized value groups, all nonzero elements of the base have
value in `eℤ`. The powers of a uniformizer with exponents below `e`
therefore have pairwise distinct values modulo the base value group.
In degree `e` these powers are also a basis of the valuation ring over
the base valuation ring. This proves the lower ramification test on
*all* integral elements from the single uniformizer calculation.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
  (v : AddValuation L (WithTop ℤ)) {e : ℕ} {π : L}

/-- The restriction of the upstairs valuation to the base takes
nonzero values in the subgroup of multiples of `e`. -/
def Scaled (e : ℕ) : Prop :=
  ∀ c : K, c ≠ 0 → ∃ z : ℤ, v (algebraMap K L c) = ↑((e : ℤ) * z)

variable {K v}

theorem Scaled.term (h : Scaled K v e) (hπ : v π = 1)
    {c : K} (hc : c ≠ 0) (i : Fin e) :
    ∃ z : ℤ, v (algebraMap K L c) = ↑((e : ℤ) * z) ∧
      v (c • π ^ i.val) = ↑((i.val : ℤ) + e * z) := by
  obtain ⟨z, hz⟩ := h c hc
  refine ⟨z, hz, ?_⟩
  rw [Algebra.smul_def, v.map_mul, v.map_pow, hπ, hz, nsmul_one, add_comm,
    WithTop.coe_add, WithTop.coe_natCast]

theorem Scaled.term_index (h : Scaled K v e) (hπ : v π = 1)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {i j : Fin e}
    (heq : v (a • π ^ i.val) = v (b • π ^ j.val)) : i = j := by
  obtain ⟨r, _, hr⟩ := h.term hπ ha i
  obtain ⟨s, _, hs⟩ := h.term hπ hb j
  rw [hr, hs, WithTop.coe_inj] at heq
  have heq' := congrArg (fun x : ℤ => x % e) heq
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heq'
  omega

/-- A coefficientwise lower bound is necessary as well as sufficient.
No two nonzero terms can cancel at the minimum value. -/
theorem Scaled.term_bound (h : Scaled K v e) (hπ : v π = 1)
    (c : Fin e → K) (i : Fin e) :
    v (∑ j, c j • π ^ j.val) ≤ v (c i • π ^ i.val) := by
  let f := fun j : Fin e => c j • π ^ j.val
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Finset.univ (fun k => v (f k))
    ⟨i, Finset.mem_univ _⟩
  change v (∑ k, f k) ≤ v (f i)
  by_cases htop : v (f j) = ⊤
  · exact le_trans le_top (htop ▸ hmin i (Finset.mem_univ _))
  have hj' : c j ≠ 0 := fun hj0 => htop (by simp [f, hj0])
  have hrest : v (f j) < v (∑ k ∈ Finset.univ.erase j, f k) := by
    apply v.map_lt_sum htop
    intro k hk
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hk
    apply lt_of_le_of_ne (hmin k hin)
    intro heq
    have hk' : c k ≠ 0 := fun hk0 => htop (by rw [heq]; simp [f, hk0])
    exact hne (h.term_index hπ hk' hj' heq.symm)
  rw [← Finset.add_sum_erase Finset.univ f hj, v.map_add_eq_of_lt_left hrest]
  exact hmin i (Finset.mem_univ _)

theorem Scaled.independent (h : Scaled K v e) (hπ : v π = 1) :
    LinearIndependent K (fun i : Fin e => π ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  have hle := h.term_bound hπ c i
  obtain ⟨z, _, hz⟩ := h.term hπ hi i
  rw [hc, v.map_zero, hz] at hle
  exact WithTop.coe_ne_top (top_unique hle)

theorem Scaled.le_degree [FiniteDimensional K L] (h : Scaled K v e) (hπ : v π = 1) :
    e ≤ Module.finrank K L := by
  simpa only [Fintype.card_fin] using (h.independent hπ).fintype_card_le_finrank

theorem Scaled.integral_expansion (h : Scaled K v e) (hπ : v π = 1)
    (hd : e = Module.finrank K L) (he : 0 < e) {x : L} (hx : 0 ≤ v x) :
    ∃ c : Fin e → K, (∑ i, c i • π ^ i.val) = x ∧
      ∀ i, 0 ≤ v (algebraMap K L (c i)) := by
  let : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (h.independent hπ)
    ((Fintype.card_fin e).trans hd)
  let c := fun i => b.repr x i
  have hsum : (∑ i, c i • π ^ i.val) = x := by
    have hb := b.sum_repr x
    have hb' : ⇑b = fun i : Fin e => π ^ i.val :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    rw [hb'] at hb
    exact hb
  refine ⟨c, hsum, ?_⟩
  intro i
  by_cases hi : c i = 0
  · simp [hi]
  obtain ⟨z, hz, hz'⟩ := h.term hπ hi i
  have hle := h.term_bound hπ c i
  rw [hsum, hz'] at hle
  have hc := hx.trans hle
  rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hc
  rw [hz, ← WithTop.coe_zero, WithTop.coe_le_coe]
  apply mul_nonneg (by omega)
  by_contra! hn
  have hm : (e : ℤ) * z ≤ (e : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [mul_neg, mul_one] at hm
  omega

/-- The lower numbering criterion on the whole valuation ring. -/
def LowerAt (v : AddValuation L (WithTop ℤ)) (s : L ≃ₐ[K] L) (i : ℕ) : Prop :=
  ∀ x : L, 0 ≤ v x → ↑((i : ℤ) + 1) ≤ v (s x - x)

theorem integral_power_displacement {s : L ≃ₐ[K] L} {i : ℕ} (hπ : v π = 1)
    (h : ↑((i : ℤ) + 1) ≤ v (s π - π)) (d : ℕ) :
    ↑((i : ℤ) + 1) ≤ v (s (π ^ d) - π ^ d) := by
  have hπ' : 0 ≤ v π := by rw [hπ]; exact zero_le_one
  have hs : 0 ≤ v (s π) := by
    rw [← sub_add_cancel (s π) π]
    exact v.map_le_add ((show (0 : WithTop ℤ) ≤ ↑((i : ℤ) + 1) by
      rw [← WithTop.coe_zero, WithTop.coe_le_coe]; omega).trans h) hπ'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, map_mul, show s (π ^ d) * s π - π ^ d * π =
      (s (π ^ d) - π ^ d) * s π + π ^ d * (s π - π) by ring]
    apply v.map_le_add
    · rw [v.map_mul]
      exact ih.trans (le_add_of_nonneg_right hs)
    · rw [v.map_mul, v.map_pow]
      exact h.trans (le_add_of_nonneg_left (nsmul_nonneg hπ' d))

theorem Scaled.lowerAt_iff (h : Scaled K v e) (hπ : v π = 1)
    (hd : e = Module.finrank K L) (he : 0 < e) (s : L ≃ₐ[K] L) (i : ℕ) :
    LowerAt v s i ↔ ↑((i : ℤ) + 1) ≤ v (s π - π) := by
  refine ⟨fun hl => hl π (by rw [hπ]; exact zero_le_one), ?_⟩
  intro hv x hx
  obtain ⟨c, hc, hc'⟩ := h.integral_expansion hπ hd he hx
  rw [← hc, map_sum, ← Finset.sum_sub_distrib]
  apply v.map_le_sum
  intro j _
  rw [Algebra.smul_def, map_mul, s.commutes, ← mul_sub, v.map_mul]
  exact (integral_power_displacement hπ hv j.val).trans (le_add_of_nonneg_left (hc' j))

end LanglandsGaloisGeo.HasseArfSatake.Valuation
