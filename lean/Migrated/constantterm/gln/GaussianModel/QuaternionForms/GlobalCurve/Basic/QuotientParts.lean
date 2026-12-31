-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank
import GaussianModel.QuaternionForms.GlobalCurve.Basic.Ideals

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
open PowerSeries (C constantCoeff)
variable {L E R : Type} [CField L] [OpField E] [NRing R] [HasConst R] {Z : Flow} {α : Translations L Z} {κ : Measure Z}
  {V W Ω : Set (RankType (Entire L))} {a : Entire L} {J : RIdeal E⟦X⟧} {f p : E⟦X⟧}

theorem SRk_hull_eq_zero {k : Type} [OpField k] (c : k →ₒ E) {J : RIdeal E⟦X⟧} {f} (m : f ∈ J) (h : SRk ⊤ (img f) ≠ ∞) :
    SRk (hull ((Series.constHom Unit E).comp c.toNHom) J) J = 0 := by
  rw [← (hull _ J).span_eq, Gauge.span_eq_zero]
  refine fun b k => le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ p => ?_)
  obtain ⟨ε, o, l⟩ := exists_small h p
  obtain ⟨a, n, q, u, w, s, e⟩ := k ε o
  refine le_trans (Gauge.mono_left _ (X' := img (u * C (c q)) ⊔ J) (img_le.2 (mem_img_sup.2 ⟨w, ?_⟩))) ?_
  · convert n; exact sub_eq_of_eq_add' (eq_add_of_sub_eq e)
  · rw [Gauge.sup_self]; exact (Gauge.anti_right _ (img_le.2 m)).trans (l _ u (by simpa))

theorem isUnit_event {ρ : Act R E} [ρ.Unital] {a : R} {V} (m : MeasurableSet V) (p : a ⫫ ρ) (h : ∀ᵐ x ∂ρ.spectrum, x ∈ V → x.rank a = 1) :
    IsUnit (ρ a * ρ.event V + (1 - ρ.event V)) := by
  obtain ⟨τ, _, d, -, e, s, -, q, -⟩ := ρ.exists_event m p.symm
  rw [← e, d.sub.apply q.symm p (by apart), τ.one_mul_apply]
  exact (Act.isUnit_pad_iff q.symm).2 (by rwa [s, ae_restrict_iff' m])

theorem dvd_of_isUnit (i : p * p = p) (c : Commute p f) (u : IsUnit (constantCoeff f * constantCoeff p + (1 - constantCoeff p))) : f ∣ p := by
  obtain ⟨w, e⟩ := (Series.isUnit_of_constantCoeff (f := f * p + (1 - p)) (by simp only [map_add, map_mul, map_sub, map_one]; exact u)).exists_right_inv
  have := congrArg (p * ·) e
  simp only [← mul_assoc, mul_add, mul_sub, mul_one, i, sub_self, add_zero, c.eq] at this
  exact ⟨p * p * w, by simp only [← mul_assoc, this]⟩

namespace Line.Parts
variable {T : Line L} (e : T.Parts) (c : Const L →ᵣ E)

theorem idem (m : MeasurableSet V) : c.series (e V) * c.series (e V) = c.series (e V) := by rw [← map_mul, e.mul m m, inter_self]

theorem exists_delta (m : f ∈ J) (h : SRk ⊤ (img f) ≠ ∞) {δ : ℝ≥0∞} (o : 0 < δ) :
    ∃ ε > 0, ∀ V, MeasurableSet V → T.fibre.spectrum V ≤ ε → SRk (img (c.series (e V))) J ≤ δ := by
  obtain ⟨ε, p, l⟩ := exists_small h o
  refine ⟨.ofReal ε, by simpa, fun V k s => le_trans (Gauge.mono _ (le_of_eq ?_) (img_le.2 m)) (l (c (T.fibre.event V)) (c.series (e V)) ?_)⟩
  · rw [← img_mul_unit (Series.isUnit_of_constantCoeff (f := C (c (T.fibre.event V)) + (1 - c.series (e V)))
      (by change IsUnit (PowerSeries.constantCoeff _); simp [show PowerSeries.constantCoeff (c.series (e V)) = _ from congrArg c (e.constantCoeff k)])), mul_add, mul_one_sub, e.idem c k, sub_self, add_zero]
  · rw [c.rank_map, Act.rank_event k]; exact ENNReal.toReal_le_of_le_ofReal p.le s

theorem seriesRank_union₂ (s : c.series (e W) ∈ J.stab) (m : MeasurableSet V) (n : MeasurableSet W) (d : Disjoint V W) :
    SRk (img (c.series (e (V ∪ W)))) J = SRk (img (c.series (e V))) J + SRk (img (c.series (e W))) J := by
  have le {U} (k : MeasurableSet U) (l : U ⊆ V ∪ W) : img (c.series (e U)) ≤ img (c.series (e (V ∪ W))) :=
    img_le_img.2 ⟨c.series (e U), by rw [← map_mul, e.mul (m.union n) k, inter_eq_right.2 l]⟩
  rw [(img_le.2 (mem_img_sup_img.2 ⟨1, 1, by simp [← e.add m n d]⟩)).antisymm (sup_le (le m (by simp)) (le n (by simp))),
    Gauge.sup_left, Gauge.img_left _ (c.series (e W)), Gauge.img_left _ (c.series (e W))]
  congr 2; ext x
  refine ⟨fun h => ?_, fun h => Submodule.mem_sup_right (T := J) h⟩
  obtain ⟨y, h⟩ := mem_img_sup.1 (RIdeal.mem_colon.1 h)
  have z : e ∅ = 0 := by simpa using e.add .empty .empty (by simp)
  simpa [mul_sub, ← mul_assoc, ← map_mul, e.mul n m, e.mul n n, d.symm.inter_eq, z] using s _ h

theorem order_eq_zero (p : a ⫫ T.act) (m : MeasurableSet V) (h : ∀ z ∈ V, z.rank a = 1) : e.order a V = 0 :=
  mul_eq_zero_of_right _ <| Gauge.eq_zero _ <| img_le_img.2 <| dvd_of_isUnit (by simp [e.mul m m]) (e.commute V p) <| by
    rw [e.constantCoeff m]; exact isUnit_event (ρ := T.fibre) m (p.symm.of (by simp +contextual [fibre])).symm (.of_forall h)

end Line.Parts
end QuaternionForms.Global
