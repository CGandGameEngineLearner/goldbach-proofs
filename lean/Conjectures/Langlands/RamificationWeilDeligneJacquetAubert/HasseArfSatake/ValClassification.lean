
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValLaurent

/-!
# Exact filtration of an arbitrary Artin–Schreier class over a finite Laurent field

An integral representative gives trivial inertia. Otherwise the single
positive break is the least pole order among all representatives. This
distinguishes unramified extensions from the tame break at zero.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

open HahnSeries IntermediateField

variable {K k L : Type*} [Field K] [Field k] [Field L] {e p : ℕ}
  {v : AddValuation L (WithTop ℤ)} {y w : L}

/-- Translating a field generator by an element of the base preserves generation. -/
theorem translate_generator [Algebra K L] (hgen : K⟮y⟯ = ⊤) (b : K) :
    K⟮y - algebraMap K L b⟯ = ⊤ := by
  apply top_unique
  rw [← hgen, adjoin_le_iff, Set.singleton_subset_iff]
  have hx := IntermediateField.mem_adjoin_simple_self K (y - algebraMap K L b)
  have hx' := IntermediateField.add_mem _ hx
    (IntermediateField.algebraMap_mem K⟮y - algebraMap K L b⟯ b)
  rwa [sub_add_cancel] at hx'

theorem artinSchreier_integral [Fact p.Prime] (hw : 0 ≤ v w) (h : y ^ p - y = w) :
    0 ≤ v y := by
  by_contra! hn
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hn)
  have han : a < 0 := by
    rw [← ha, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hn
    exact hn
  have hpole : v (y ^ p) < v y := by
    rw [v.map_pow, ← ha, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_lt_coe]
    have hp := (Fact.out (p := p.Prime)).one_lt
    simpa only [one_mul] using mul_lt_mul_of_neg_right (show (1 : ℤ) < p by omega) han
  rw [← h, v.map_sub_eq_of_lt_left hpole] at hw
  exact (hpole.trans hn).not_ge hw

/-- Trivial inertia for an integral Artin–Schreier parameter, including
the split case where the generator already lies in the base field. -/
theorem artinSchreier_unramified [Algebra K L] [Fact p.Prime] [CharP K p]
    (hgen : K⟮y⟯ = ⊤) {a : K} (ha : 0 ≤ v (algebraMap K L a))
    (h : y ^ p - y = algebraMap K L a) (s : L ≃ₐ[K] L) (i : ℕ) :
    LowerAt v s i ↔ s = 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  constructor
  · intro hl
    by_contra hs
    have hzero : v (s y - y) = 0 :=
      artinSchreier_translation v h s.toRingEquiv (s.commutes a) (generator_moved hgen s hs)
    have hle := hl y (artinSchreier_integral ha h)
    rw [hzero, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle
    omega
  · rintro rfl x _
    simp

variable [Algebra k⟦ℤ⟧ L]

/-- Normalization of the extended valuation on the literal Laurent series field.
The restriction is determined by the first nonzero coefficient. -/
def ExtendsOrder (k : Type*) [Field k] [Algebra k⟦ℤ⟧ L]
    (v : AddValuation L (WithTop ℤ)) (e : ℕ) : Prop :=
  ∀ f : k⟦ℤ⟧, f ≠ 0 → v (algebraMap k⟦ℤ⟧ L f) = ↑((e : ℤ) * f.order)

theorem ExtendsOrder.scaled (hv : ExtendsOrder k v e) : Scaled k⟦ℤ⟧ v e :=
  fun f hf => ⟨f.order, hv f hf⟩

theorem ExtendsOrder.uniformizer (hv : ExtendsOrder k v e) :
    v (algebraMap k⟦ℤ⟧ L (single 1 1)) = ↑(e : ℤ) := by
  rw [hv _ (single_ne_zero one_ne_zero), order_single one_ne_zero, mul_one]

theorem ExtendsOrder.integral (hv : ExtendsOrder k v e) {f : k⟦ℤ⟧} (hf : pole f = 0) :
    0 ≤ v (algebraMap k⟦ℤ⟧ L f) := by
  by_cases hz : f = 0
  · simp [hz]
  rw [hv f hz, ← WithTop.coe_zero, WithTop.coe_le_coe]
  unfold pole at hf
  exact mul_nonneg (by omega) (by omega)

theorem ExtendsOrder.pole (hv : ExtendsOrder k v e) {f : k⟦ℤ⟧} (hf : 0 < pole f) :
    v (algebraMap k⟦ℤ⟧ L f) = ↑(-((pole f : ℤ) * e)) := by
  rw [hv f (pole_ne_zero hf), pole_order hf, mul_neg, mul_comm]

variable [FiniteDimensional k⟦ℤ⟧ L] [Fact p.Prime] [CharP k p]

/-- All Artin–Schreier equations over a Laurent series field with finite residue field. -/
theorem artinSchreier_laurent [Finite k] (hv : ExtendsOrder k v e)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    {f : k⟦ℤ⟧} (h : y ^ p - y = algebraMap k⟦ℤ⟧ L f) :
    IsGalois k⟦ℤ⟧ L ∧
    (0 < reducedPole p f → Nat.card (L ≃ₐ[k⟦ℤ⟧] L) = p ∧ e = p) ∧
    ∀ s : L ≃ₐ[k⟦ℤ⟧] L, ∀ i : ℕ, LowerAt v s i ↔
      s = 1 ∨ 0 < reducedPole p f ∧ i ≤ reducedPole p f := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k⟦ℤ⟧ L).injective p
  obtain ⟨b, hb⟩ := reducedPole_attained p f
  have hgen' := translate_generator hgen b
  have h' : (y - algebraMap k⟦ℤ⟧ L b) ^ p - (y - algebraMap k⟦ℤ⟧ L b) =
      algebraMap k⟦ℤ⟧ L (f - (b ^ p - b)) := by
    rw [sub_pow_char, map_sub, map_sub, map_pow, ← h]
    ring
  refine ⟨artinSchreier_galois hgen h, ?_⟩
  rcases Nat.eq_zero_or_pos (reducedPole p f) with hz | hpos
  · have ha := hv.integral (hb.trans hz)
    refine ⟨fun hpos => (hpos.ne' hz).elim, ?_⟩
    intro s i
    rw [artinSchreier_unramified hgen' ha h' s i, hz]
    simp
  · have hc := reducedPole_coprime f hpos
    have hp : 0 < pole (f - (b ^ p - b)) := hb.symm ▸ hpos
    rw [← hb] at hc
    obtain ⟨_, hcard, heq, hl⟩ := artinSchreier_pole_lower hv.scaled he hπ hv.uniformizer
      hgen' hp hc (hv.pole hp) h'
    refine ⟨fun _ => ⟨hcard, heq⟩, ?_⟩
    intro s i
    rw [hl, hb, and_iff_right hpos]

/-- The monomial Kummer example over the Laurent series field. -/
theorem kummer_laurent (hv : ExtendsOrder k v e)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    {n : ℕ} (hn : 0 < n) (hc : n.Coprime p) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (h : y ^ n = algebraMap k⟦ℤ⟧ L (single 1 1)) :
    IsGalois k⟦ℤ⟧ L ∧ Nat.card (L ≃ₐ[k⟦ℤ⟧] L) = n ∧ e = n ∧
    ∀ s : L ≃ₐ[k⟦ℤ⟧] L, ∀ i : ℕ, LowerAt v s i ↔ s = 1 ∨ i ≤ 0 := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  exact kummer_lower hv.scaled he hπ hv.uniformizer hgen hn hc
    (hζ.map_of_injective (algebraMap k k⟦ℤ⟧).injective) h

end LanglandsGaloisGeo.HasseArfSatake.Valuation
