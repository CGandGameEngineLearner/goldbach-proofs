
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValGalois

/-!
# Exact lower ramification groups in equal characteristic

The hypotheses concern the field generator, normalized valuations,
and the base characteristic. Both the ramification index and the order
of the Galois group are computed. In the tame case `n = 1` is allowed
in the group formula but gives no nontrivial jump.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AddValuation L (WithTop ℤ)} {e n m p : ℕ} {a t ζ : K} {y : L}

theorem lower_of_displacement (hv : Scaled K v e) (he : 0 < e)
    (hd : e = Module.finrank K L) {π : L} (hπ : v π = 1)
    (hmove : ∀ s : L ≃ₐ[K] L, s ≠ 1 → v (s π - π) = ↑((m : ℤ) + 1)) :
    ∀ s : L ≃ₐ[K] L, ∀ i : ℕ, LowerAt v s i ↔ s = 1 ∨ i ≤ m := by
  intro s i
  rw [hv.lowerAt_iff hπ hd he]
  by_cases hs : s = 1
  · simp [hs]
  · rw [hmove s hs, WithTop.coe_le_coe, or_iff_right hs]
    omega

variable [FiniteDimensional K L] [Fact p.Prime] [CharP K p]

theorem artinSchreier_pole_lower (hv : Scaled K v e) (he : 0 < e)
    (hπ : ∃ π : L, v π = 1) (ht : v (algebraMap K L t) = ↑(e : ℤ))
    (hgen : K⟮y⟯ = ⊤) (hm : 0 < m) (hc : m.Coprime p)
    (ha : v (algebraMap K L a) = ↑(-((m : ℤ) * e)))
    (h : y ^ p - y = algebraMap K L a) :
    IsGalois K L ∧ Nat.card (L ≃ₐ[K] L) = p ∧ e = p ∧
    ∀ s : L ≃ₐ[K] L, ∀ i : ℕ, LowerAt v s i ↔ s = 1 ∨ i ≤ m := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hg := artinSchreier_galois hgen h
  have hd := artinSchreier_degree hgen h
  have hle := hv.le_degree hπ.choose_spec
  have hep := hle.trans hd
  have heq := (artinSchreier_pole_value v he hep hm hc ha h).1
  have hdim := le_antisymm hle (hd.trans heq.ge)
  obtain ⟨π, hval, hmove⟩ := artinSchreier_pole_jump v
    (fun s : L ≃ₐ[K] L => s.toRingEquiv) he hep hm hc ht ha h
    (fun s => s.commutes t) (fun s => s.commutes a) (generator_moved hgen)
  exact ⟨hg, (IsGalois.card_aut_eq_finrank K L).trans (hdim.symm.trans heq),
    heq, lower_of_displacement hv he hdim hval hmove⟩

/-- Exact lower groups for `yᵖ - y = t⁻ᵐ` with positive prime-to-`p` pole. -/
theorem artinSchreier_lower (hv : Scaled K v e) (he : 0 < e)
    (hπ : ∃ π : L, v π = 1) (ht : v (algebraMap K L t) = ↑(e : ℤ))
    (hgen : K⟮y⟯ = ⊤) (hm : 0 < m) (hc : m.Coprime p)
    (h : y ^ p - y = (algebraMap K L t ^ m)⁻¹) :
    IsGalois K L ∧ Nat.card (L ≃ₐ[K] L) = p ∧ e = p ∧
    ∀ s : L ≃ₐ[K] L, ∀ i : ℕ, LowerAt v s i ↔ s = 1 ∨ i ≤ m := by
  apply artinSchreier_pole_lower (a := (t ^ m)⁻¹) hv he hπ ht hgen hm hc
  · rw [map_inv₀, map_pow]
    exact inverse_value v ht m
  · rwa [map_inv₀, map_pow]

/-- Exact lower groups for `yⁿ = t`. The primitive root in `K` guarantees
that this simple extension already contains all the conjugates. -/
theorem kummer_lower (hv : Scaled K v e) (he : 0 < e)
    (hπ : ∃ π : L, v π = 1) (ht : v (algebraMap K L t) = ↑(e : ℤ))
    (hgen : K⟮y⟯ = ⊤) (hn : 0 < n) (hc : n.Coprime p)
    (hζ : IsPrimitiveRoot ζ n) (h : y ^ n = algebraMap K L t) :
    IsGalois K L ∧ Nat.card (L ≃ₐ[K] L) = n ∧ e = n ∧
    ∀ s : L ≃ₐ[K] L, ∀ i : ℕ, LowerAt v s i ↔ s = 1 ∨ i ≤ 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hn' : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p n]
    exact (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mp hc.symm
  have ht' : t ≠ 0 := fun hz => nonzero_of_value v ht (by rw [hz, map_zero])
  have hg := kummer_galois hgen hn hn' ht' hζ h
  have hd := kummer_degree hgen hn h
  have hle := hv.le_degree hπ.choose_spec
  have hen := hle.trans hd
  have heq := (kummer_value v he hen ht h).1
  have hdim := le_antisymm hle (hd.trans heq.ge)
  obtain ⟨π, hval, hmove⟩ := kummer_jump v
    (fun s : L ≃ₐ[K] L => s.toRingEquiv) he hen hc ht h
    (fun s => s.commutes t) (generator_moved hgen)
  refine ⟨hg, (IsGalois.card_aut_eq_finrank K L).trans (hdim.symm.trans heq),
    heq, lower_of_displacement hv he hdim hval ?_⟩
  intro s hs
  simpa using hmove s hs

end LanglandsGaloisGeo.HasseArfSatake.Valuation
