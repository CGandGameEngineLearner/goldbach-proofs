
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValClassification

/-!
# Detecting inertia and the exact jump for every Kummer parameter

Suppose inertia were trivial. Each nonidentity automorphism can be
separated from the identity by an integral test element modulo the
maximal ideal. Eliminating one conjugate at a time then shows that
the trace pairing detects the initial term of a uniformizer. If
`e > 1`, all such traces have valuation at least two, a contradiction.

For a Kummer generator, a parameter of order divisible by `n` allows
rescaling to a unit. A nontrivial automorphism cannot fix that unit
modulo the maximal ideal. Together these arguments decide whether the
tame jump is present even for mixed extensions.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

open IntermediateField HahnSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AddValuation L (WithTop ℤ)} {e n p : ℕ} {a t : K} {y π : L}

/-- Elimination step for the independence of distinct residue embeddings.
At each step, multiply the coefficient of `g` by `g z - s z` to remove
the conjugate `s`, while the coefficient of the identity is multiplied
by a unit. -/
theorem separate_identity
    (hsep : ∀ s : L ≃ₐ[K] L, s ≠ 1 → ∃ z, 0 ≤ v z ∧ 0 ≤ v (s z) ∧ v (z - s z) = 0)
    (S : Finset (L ≃ₐ[K] L)) (hS : 1 ∉ S) (f : (L ≃ₐ[K] L) → L)
    (h : ∀ x, 0 ≤ v x → 1 < v (f 1 * x + ∑ g ∈ S, f g * g x)) :
    1 < v (f 1) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using h 1 v.map_one.ge
  | @insert s S hs ih =>
    rw [Finset.mem_insert, not_or] at hS
    obtain ⟨hne, hS⟩ := hS
    obtain ⟨z, hz, hsz, hunit⟩ := hsep s (Ne.symm hne)
    let F := fun g : L ≃ₐ[K] L => f g * (g z - s z)
    have hF : v (F 1) = v (f 1) := by
      change v (f 1 * (z - s z)) = _
      rw [v.map_mul, hunit, add_zero]
    rw [← hF]
    apply ih hS F
    intro x hx
    have heq : F 1 * x + ∑ g ∈ S, F g * g x =
        (f 1 * (z * x) + ∑ g ∈ insert s S, f g * g (z * x)) -
        s z * (f 1 * x + ∑ g ∈ insert s S, f g * g x) := by
      have hsum : (∑ g ∈ S, F g * g x) =
          (∑ g ∈ S, f g * g (z * x)) - s z * ∑ g ∈ S, f g * g x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro g _
        dsimp only [F]
        rw [map_mul]
        ring
      rw [hsum, Finset.sum_insert hs, Finset.sum_insert hs, map_mul]
      change f 1 * (z - s z) * x + _ = _
      ring
    rw [heq, sub_eq_add_neg]
    apply v.map_lt_add (h _ (by rw [v.map_mul]; exact add_nonneg hz hx))
    rw [v.map_neg, v.map_mul]
    exact (h _ hx).trans_le (le_add_of_nonneg_left hsz)

variable [FiniteDimensional K L] [IsGalois K L]

/-- The Galois sum of an element of positive value is in the base maximal
ideal, hence it has valuation at least `e` upstairs. -/
theorem trace_large (hv : Scaled K v e)
    (hinv : ∀ (s : L ≃ₐ[K] L) x, v (s x) = v x) (he : 1 < e)
    (x : L) (hx : 0 < v x) : 1 < v (∑ s : L ≃ₐ[K] L, s x) := by
  have hbase : (∑ s : L ≃ₐ[K] L, s x) ∈ (⊥ : IntermediateField K L) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro g
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun s : L ≃ₐ[K] L => s x)
  have hpos : 0 < v (∑ s : L ≃ₐ[K] L, s x) :=
    v.map_lt_sum (by simp) (fun s _ => by rwa [hinv])
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hbase
  rw [← hb] at hpos ⊢
  by_cases hb' : b = 0
  · simp [hb']
  obtain ⟨z, hz⟩ := hv b hb'
  rw [hz, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
  rw [hz, WithTop.one_lt_coe]
  have hz' : 0 < z := by
    by_contra! hn
    exact hpos.not_ge (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hn)
  have hle : (e : ℤ) * 1 ≤ (e : ℤ) * z := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [mul_one] at hle
  omega

theorem nontrivial_inertia (hv : Scaled K v e)
    (hinv : ∀ (s : L ≃ₐ[K] L) x, v (s x) = v x) (he : 1 < e)
    (hπ : v π = 1) : ∃ s : L ≃ₐ[K] L, s ≠ 1 ∧ LowerAt v s 0 := by
  classical
  by_contra! htriv
  have hsep : ∀ s : L ≃ₐ[K] L, s ≠ 1 → ∃ z, 0 ≤ v z ∧ 0 ≤ v (s z) ∧ v (z - s z) = 0 := by
    intro s hs
    have hnot := htriv s hs
    unfold LowerAt at hnot
    push Not at hnot
    obtain ⟨z, hz, hsz⟩ := hnot
    have hz' : 0 ≤ v (s z) := by rwa [hinv]
    refine ⟨z, hz, hz', ?_⟩
    rw [v.map_sub_swap]
    have hlo := v.map_le_sub hz' hz
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hsz)
    rw [← hd, WithTop.coe_lt_coe] at hsz
    rw [← hd, ← WithTop.coe_zero, WithTop.coe_le_coe] at hlo
    rw [← hd, WithTop.coe_eq_zero]
    omega
  have hlt := separate_identity hsep (Finset.univ.erase 1) (Finset.notMem_erase _ _)
    (fun s => s π) (by
      intro x hx
      have hpos : 0 < v (π * x) := by
        rw [v.map_mul, hπ]
        exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hx)
      have hlarge := trace_large hv hinv he (π * x) hpos
      rw [← Finset.add_sum_erase Finset.univ (fun s : L ≃ₐ[K] L => s (π * x))
        (Finset.mem_univ 1)] at hlarge
      simpa only [AlgEquiv.one_apply, map_mul] using hlarge)
  exact (lt_irrefl (1 : WithTop ℤ)) (by simpa only [AlgEquiv.one_apply, hπ] using hlt)

section Kummer

variable {k : Type*} [Field k] [Algebra k⟦ℤ⟧ L]
  [Fact p.Prime] [CharP k p] {f : k⟦ℤ⟧}

theorem radical_order (hv : ExtendsOrder k v e) (hf : f ≠ 0)
    (hn : 0 < n) (hy : y ^ n = algebraMap k⟦ℤ⟧ L f) :
    ∃ z : ℤ, v y = ↑z ∧ (n : ℤ) * z = e * f.order := by
  have hy' : y ≠ 0 := fun hz => hf ((algebraMap k⟦ℤ⟧ L).injective
    (by rw [← hy, hz, zero_pow hn.ne', map_zero]))
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hy')
  refine ⟨z, hz.symm, ?_⟩
  have h := (congrArg v hy).trans (hv f hf)
  rwa [v.map_pow, ← hz, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h

/-- If `n` divides the order, rescale by a Laurent monomial so the conjugate
ratio is tested on a unit of the valuation ring. -/
theorem kummer_inertia_trivial (hv : ExtendsOrder k v e)
    (hgen : k⟦ℤ⟧⟮y⟯ = ⊤) (hn : 0 < n) (hc : n.Coprime p)
    (hf : f ≠ 0) (hy : y ^ n = algebraMap k⟦ℤ⟧ L f) (hd : (n : ℤ) ∣ f.order)
    (s : L ≃ₐ[k⟦ℤ⟧] L) (hs : LowerAt v s 0) : s = 1 := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k⟦ℤ⟧ L).injective p
  obtain ⟨z, hz, hnz⟩ := radical_order hv hf hn hy
  obtain ⟨d, hd⟩ := hd
  rw [hd, mul_left_comm (e : ℤ)] at hnz
  have heq : z = (e : ℤ) * d := mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) hnz
  let b := algebraMap k⟦ℤ⟧ L (single d 1)
  have hb : v b = ↑z := by
    rw [show b = algebraMap k⟦ℤ⟧ L (single d 1) by rfl,
      hv _ (single_ne_zero one_ne_zero), order_single one_ne_zero, heq]
  have hunit : v (y / b) = 0 := by
    rw [v.map_div, hz, hb]
    change (↑(z - z) : WithTop ℤ) = 0
    rw [sub_self, WithTop.coe_zero]
  have hsp : s b = b := s.commutes _
  by_contra hne
  have hratio : (s y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, hy, s.commutes]
    exact div_self (hy ▸ pow_ne_zero n (nonzero_of_value v hz))
  have hsep := tame_separation v hn hratio
    (mt (div_eq_one_iff_eq (nonzero_of_value v hz)).mp (generator_moved hgen s hne))
    (value_natCast v hc)
  have htest := hs (y / b) hunit.ge
  have hfactor : s (y / b) - y / b = (s y / y - 1) * (y / b) := by
    rw [map_div₀, hsp, div_sub_one (nonzero_of_value v hz), ← mul_div_assoc,
      div_mul_cancel₀ _ (nonzero_of_value v hz), sub_div]
  rw [hfactor, v.map_mul, hsep, hunit] at htest
  simp at htest
  exact zero_lt_one.not_ge htest

variable [FiniteDimensional k⟦ℤ⟧ L]

/-- Exact support of the lower ramification filtration, for every nonzero
Kummer parameter. If the order is divisible by `n`, even inertia is trivial.
Otherwise the unique jump occurs at zero. -/
theorem kummer_laurent_support [IsGalois k⟦ℤ⟧ L] (hv : ExtendsOrder k v e)
    (hinv : ∀ (s : L ≃ₐ[k⟦ℤ⟧] L) x, v (s x) = v x)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    (hn : 0 < n) (hc : n.Coprime p) (hf : f ≠ 0) (hy : y ^ n = algebraMap k⟦ℤ⟧ L f)
    (i : ℕ) :
    (∃ s : L ≃ₐ[k⟦ℤ⟧] L, s ≠ 1 ∧ LowerAt v s i) ↔
      i = 0 ∧ ¬ (n : ℤ) ∣ f.order := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  constructor
  · rintro ⟨s, hs, hlow⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨rfl, fun hd => hs (kummer_inertia_trivial hv hgen hn hc hf hy hd s hlow)⟩
    · exact (hs ((kummer_tame hπ hgen hn hc hy s i hi).mp hlow)).elim
  · rintro ⟨rfl, hd⟩
    apply nontrivial_inertia hv.scaled hinv _ hπ.choose_spec
    by_contra! hle
    obtain ⟨z, _, hz⟩ := radical_order hv hf hn hy
    rw [show e = 1 by omega, Int.natCast_one, one_mul] at hz
    exact hd ⟨z, hz.symm⟩

/-- The usual Kummer root-of-unity hypothesis supplies Galoisness. -/
theorem kummer_laurent_arbitrary (hv : ExtendsOrder k v e)
    (hinv : ∀ (s : L ≃ₐ[k⟦ℤ⟧] L) x, v (s x) = v x)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    (hn : 0 < n) (hc : n.Coprime p) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (hf : f ≠ 0) (hy : y ^ n = algebraMap k⟦ℤ⟧ L f) :
    IsGalois k⟦ℤ⟧ L ∧ ∀ i : ℕ,
      (∃ s : L ≃ₐ[k⟦ℤ⟧] L, s ≠ 1 ∧ LowerAt v s i) ↔
        i = 0 ∧ ¬ (n : ℤ) ∣ f.order := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  have hn' : (n : k⟦ℤ⟧) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p n]
    exact (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mp hc.symm
  have hg := kummer_galois hgen hn hn' hf
    (hζ.map_of_injective (algebraMap k k⟦ℤ⟧).injective) hy
  exact ⟨hg, kummer_laurent_support hv hinv he hπ hgen hn hc hf hy⟩

end Kummer

end LanglandsGaloisGeo.HasseArfSatake.Valuation
