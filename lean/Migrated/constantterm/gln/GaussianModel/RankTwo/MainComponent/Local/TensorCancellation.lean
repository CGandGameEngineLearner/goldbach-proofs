-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.MainComponent.Local.Main
import GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {a b k : ℝ}

theorem Fam.IsSupportedOn.ker {S} (o : N.IsSupportedOn S) (i z) : GaussianFoundations.On (S i) (N.ker i z) := Class.inf _ (o.source i) (o.kernel i z)

theorem Fam.IsSupportedOn.lies_van {S Ω} (o : N.IsSupportedOn S) (i) (C : Grid K P Ω) (ω s t Θ) : Lies (S i ∪ C.sites) (C.van (N.ker i) ω s t Θ) := by
  have := (C.cone ω).on_ker; have := o.ker i; simp only [Grid.van, Cone.van]; sites

variable {S : I → Set Site} {E : I → K.Sub Unit} (p : ∀ i, 0 < rk (E i)) (o : N.IsSupportedOn S) (v : ∀ i, GaussianFoundations.On (S i)ᶜ (E i))
include o v

theorem Grids.van_times {w : Weight P} (G : Grids K w) (i) : ∀ᶠ C in G.filter, ∀ ω s t Θ, Apart (sub (E i)) (C.van (N.ker i) ω s t Θ) ∧
    sub (E i) ⊓ C.van ((N.times E).ker i) ω s t Θ = sub (E i) ⊓ C.van (N.ker i) ω s t Θ := by
  filter_upwards [G.eventually_lies (sub (E i))] with C e ω s t Θ
  have := v i; have := (C.cone ω).on_ker; have := o.ker i; have := o.lies_van i C ω s t Θ; have := lies_sub.1 e
  have q (z) : (N.times E).ker i z = E i ⊓ N.ker i z := by simp only [Fam.ker, Fam.times]; ac_rfl
  refine ⟨by sites, le_antisymm ?_ ?_⟩ <;> refine le_inf inf_le_left (C.le_van_iff.2 fun r m c m' => ?_) <;> grw [C.van_le m m', q]
  · exact inf_le_of_right_le (by gcongr; exact inf_le_right)
  · rw [← lat_mul, Hom.map_sup, mul_sup_eq, mul_sup_eq, Hom.map_sup]; gcongr ?_ ⊔ (?_ ⊔ ?_) <;> simp [twist_lat]

theorem Fam.IsSupportedOn.lat_times (i) : (N.times E).lat i = ValuedField.lat (E i) * N.lat i := by
  have := v i; have := o.source i; rw [Fam.lat, Fam.lat, lat_mul_lat, inf_comm]; rfl

theorem Grids.len_times {w : Weight P} (G : Grids K w) (i) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len ((N.times E).lat i) (C.van ((N.times E).ker i) ω s t Θ) = rk (E i) * len (N.lat i) (C.van (N.ker i) ω s t Θ) := by
  filter_upwards [G.van_times o v i] with C h ω s t Θ
  obtain ⟨a, h⟩ := h ω s t Θ
  have := v i; have := o.lies i
  rw [← len_inf_of_le (Y := (N.times E).lat i) (W := sub (E i)) (lat_le_sub_iff.2 inf_le_right), inf_comm, h, ← lat_mul, o.lat_times v,
    len_mul_right _ (N.lat i) _ (C.within_van (lat_within_ball ..)), fibreRank_lat]

include p

theorem Grids.Degree.times {G : Grids K 𝓢.w} (h : G.Degree 𝒰 N b) : G.Degree 𝒰 (N.times E) b := fun Θ t ε e => (h Θ t ε e).mono fun i h => by
  filter_upwards [h, G.len_times o v i] with C h k r
  have := mul_le_mul_of_nonneg_left (h r) (p i).le
  unfold Grid.rowLen Grid.len at this ⊢; simp only [k, Surface.rank_times p o v, Weight.const_mul] at this ⊢; linarith

theorem Grids.Plain.times {G : Grids K 𝓢.w} (h : G.Plain 𝒰 N a b) : G.Plain 𝒰 (N.times E) a b :=
  ⟨h.fst_nonneg, h.snd_nonneg, fun i => Surface.rank_times (𝓢 := 𝓢) p o v i ▸ mul_pos (p i) (h.rank_pos i), h.rows.times p o v, h.columns.times p o v,
    fun ε e => (h.fills ε e).mono fun i h => by
      filter_upwards [h, G.len_times o v i] with C h k s t m m'
      simp only [k, Surface.rank_times p o v, Weight.const_mul]; linarith [mul_le_mul_of_nonneg_left (h s t m m') (p i).le]⟩

end RankTwoForms.Component
