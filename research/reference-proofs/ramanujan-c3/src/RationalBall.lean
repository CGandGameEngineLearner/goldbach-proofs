import TraceExtension
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

open MonoidWithZeroHom.ValueGroup₀

theorem rational_ball (v : Ramanujan.Place F) {s : Set (LocalField v)} (hs : s ∈ 𝓝 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : F, x / a ∈ v.val → embedLocal v x ∈ s := by
  let := v.property
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field v.val)
  have hu := (v.val.valuation_lt_one_iff b).mp hb
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  have ht : embedding γ.val ≠ 0 := (map_ne_zero embedding).mpr γ.ne_zero
  obtain ⟨c,hc⟩ := v.val.valuation_surjective (embedding γ.val)
  have hc0 : c ≠ 0 := by intro e; rw [e,map_zero] at hc; exact ht hc.symm
  have ha : c * b.val ≠ 0 := mul_ne_zero hc0 (fun e => hb0 (Subtype.ext e))
  refine ⟨_,ha,fun x hx => hγ ?_⟩
  rw [Set.mem_ofPred_eq,sub_zero,Valuation.restrict_lt_iff_lt_embedding,localValue,← hc]
  have he := (v.val.valuation_le_one_iff _).mpr hx
  rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le
    (Ne.symm (v.val.valuation.ne_zero_iff.mpr ha)))] at he
  refine he.trans_lt ?_
  rw [map_mul]
  exact mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le (Ne.symm (hc.symm ▸ ht))) hu
