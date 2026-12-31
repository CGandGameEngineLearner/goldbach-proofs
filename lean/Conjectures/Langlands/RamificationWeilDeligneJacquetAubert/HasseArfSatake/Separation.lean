
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Herbrand
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.QuotientGroup.Basic


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

/-- The reduction keeps track of the order of the actual quotient, not just
an ambient group through which the character happens to factor. -/
def Primary {G : Type*} [Group G] (χ : G →* ℂˣ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ Nat.card (G ⧸ χ.ker) = p ^ k

section
variable {G : Type*} [Group G] [Finite G]

theorem cyclic_quotient (χ : G →* ℂˣ) : IsCyclic (G ⧸ χ.ker) := by
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  exact (QuotientGroup.quotientKerEquivRange χ).isCyclic.mpr (isCyclic_subgroup_units _)

omit [Finite G] in
theorem primary_comp {p k : ℕ} (hp : p.Prime)
    (f : G →* Multiplicative (ZMod (p ^ k)))
    (χ : Multiplicative (ZMod (p ^ k)) →* ℂˣ) : Primary (χ.comp f) := by
  have hle : (χ.comp f).range ≤ χ.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have hd := χ.ker.card_quotient_dvd_card
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp ((Subgroup.card_dvd_of_le hle).trans hd)
  exact ⟨p, m, hp, (Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv).trans hm⟩

end

section
variable {G : Type*} [CommGroup G] [Finite G]

/-- A nonidentity element survives projection to a cyclic primary factor. -/
theorem primary_projection {x : G} (hx : x ≠ 1) :
    ∃ (p k : ℕ) (_ : p.Prime) (f : G →* Multiplicative (ZMod (p ^ k))), f x ≠ 1 := by
  classical
  obtain ⟨ι, _, p, hp, k, ⟨d⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let e : G ≃* ((i : ι) → Multiplicative (ZMod (p i ^ k i))) :=
    MulEquiv.toAdditive.symm <| d.trans <|
      (DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight
  obtain ⟨i, hi⟩ : ∃ i : ι, e x i ≠ 1 := by
    contrapose! hx
    exact (MulEquiv.map_eq_one_iff e).mp (funext hx)
  exact ⟨p i, k i, hp i, (Pi.evalMonoidHom _ i).comp e.toMonoidHom, hi⟩

/-- Finite abelian separation with a primary, complex-valued witness. -/
theorem separate {H K : Subgroup G} (h : H < K) :
    ∃ χ : G →* ℂˣ, Primary χ ∧ ¬ K ≤ χ.ker ∧ H ≤ χ.ker := by
  obtain ⟨x, hx, hn⟩ : ∃ x, x ∈ K ∧ x ∉ H := by
    by_contra! he
    exact h.not_ge (fun {g} => he g)
  obtain ⟨p, k, hp, f, hf⟩ :=
    primary_projection (mt (QuotientGroup.eq_one_iff (N := H) x).mp hn)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hζ := Complex.isPrimitiveRoot_exp (p ^ k) (NeZero.ne _)
  have root : ∃ ζ : ℂ, IsPrimitiveRoot ζ (p ^ k) := ⟨_, hζ⟩
  obtain ⟨θ, ht⟩ := ZMod.exists_monoidHom_apply_ne_one root
    (show (f (x : G ⧸ H)).toAdd ≠ 0 from hf)
  refine ⟨_, primary_comp hp (f.comp (QuotientGroup.mk' H)) θ, fun he => ht (he hx), ?_⟩
  intro g hg
  change θ (f (g : G ⧸ H)) = 1
  rw [(QuotientGroup.eq_one_iff g).mpr hg, map_one, map_one]

end
end LanglandsGaloisGeo.HasseArfSatake
