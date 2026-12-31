
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Direct
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValInertia


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Valuation
open IntermediateField HahnSeries Filtration
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AddValuation L (WithTop ℤ)}

def ramificationGroup (hinv : ∀ (s : L ≃ₐ[K] L) x, v (s x) = v x)
    (i : ℕ) : Subgroup (L ≃ₐ[K] L) where
  carrier := {s | LowerAt v s i}
  one_mem' := by intro x _; simp
  mul_mem' := by
    intro s t hs ht x hx
    change _ ≤ v (s (t x) - x)
    rw [← sub_add_sub_cancel (s (t x)) (t x) x]
    exact v.map_le_add (hs _ (by rwa [hinv])) (ht _ hx)
  inv_mem' := by
    intro s hs x hx
    have h := hs (s⁻¹ x) (by rwa [hinv])
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x, ← neg_sub, v.map_neg] at h
    exact h

theorem fixed_of_all (s : L ≃ₐ[K] L) (hs : ∀ i, LowerAt v s i) : s = 1 := by
  have hu (x : L) (hx : 0 ≤ v x) : s x = x := by
    by_contra h
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (sub_ne_zero.mpr h))
    have := hs a.toNat x hx
    rw [← ha, WithTop.coe_le_coe] at this
    omega
  ext x
  by_cases hx : 0 ≤ v x
  · exact hu _ hx
  · apply inv_injective
    rw [← map_inv₀]
    apply hu
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (show v x ≠ ⊤ from
      fun h => hx (h.symm ▸ le_top))
    rw [← ha, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
    rw [v.map_inv, ← ha, ← WithTop.coe_zero]
    change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(-a)
    rw [WithTop.coe_le_coe]
    omega

variable [FiniteDimensional K L]

theorem exists_filtration (hinv : ∀ (s : L ≃ₐ[K] L) x, v (s x) = v x) :
    ∃ F, Realizes K v F := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[K] L)
  have hs : ∀ s : L ≃ₐ[K] L, ∃ i, LowerAt v s i → s = 1 := by
    intro s
    by_contra! h
    exact (h 0).2 (fixed_of_all s fun i => (h i).1)
  choose b hb using hs
  have anti : Antitone (ramificationGroup hinv) := by
    intro i j hij s hj x hx
    exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (hj x hx)
  refine ⟨⟨ramificationGroup hinv, anti, Finset.univ.sup b, ?_⟩, fun _ _ => Iff.rfl⟩
  apply le_bot_iff.mp
  intro s h
  exact Subgroup.mem_bot.mpr (hb s (anti (Finset.le_sup (Finset.mem_univ s)) h))

variable {k : Type*} [Field k] {p n e : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra k⟦ℤ⟧ L] [FiniteDimensional k⟦ℤ⟧ L] [IsGalois k⟦ℤ⟧ L]

theorem kummer_all {f : k⟦ℤ⟧} {y : L} (hv : ExtendsOrder k v e)
    (hinv : ∀ (s : L ≃ₐ[k⟦ℤ⟧] L) x, v (s x) = v x)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    (hn : 0 < n) (hc : n.Coprime p) (hf : f ≠ 0) (hy : y ^ n = algebraMap k⟦ℤ⟧ L f) :
    ∃ F, Realizes k⟦ℤ⟧ v F ∧ ∀ r : ℚ, F.Jump r ↔ ¬ (n : ℤ) ∣ f.order ∧ r = 0 := by
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  obtain ⟨F,hF⟩ := exists_filtration hinv
  refine ⟨F,hF,fun r => ?_⟩
  rw [kummer_hasseArf hπ hgen hn hc hy hF]
  have hs := kummer_laurent_support hv hinv he hπ hgen hn hc hf hy 0
  rw [and_iff_right rfl] at hs
  refine and_congr ?_ Iff.rfl
  rw [← hs]
  constructor
  · intro h
    by_contra! hh
    apply h
    exact le_bot_iff.mp fun {s} hs => Subgroup.mem_bot.mpr
      (Classical.byContradiction fun hne => hh s hne ((hF s 0).mp hs))
  · rintro ⟨s, hs, ha⟩ heq
    have := (hF s 0).mpr ha
    rw [heq, Subgroup.mem_bot] at this
    exact hs this

end Valuation
end LanglandsGaloisGeo.HasseArfSatake
