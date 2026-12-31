-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Lines.Space.Extensions
import GaussianModel.Foundations.Statement.LinesOfPrimes

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub Filter Topology ENNReal
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E : Space Ω} {X Y : E.Sub} {A : Flags Ω} {r s t : ℝ}

theorem rank_sup (d : Disjoint X Y) : (X ⊔ Y).rank = X.rank + Y.rank := by
  simp only [rank_eq]; rw [isExcess.sup_eq, sup_bot_eq, ← isExcess.inf_right, d.eq_bot]

theorem eq_of_rank (l : X ≤ Y) (x : X.rank = .ofReal r) (y : Y.rank = .ofReal r) : X = Y :=
  isExcess.eq_of_rank_le l (y.trans x.symm).le (x.trans_ne ofReal_ne_top)

theorem sup_eq_of_rank {Z : E.Sub} (d : Disjoint X Y) (l : X ⊔ Y ≤ Z) (x : X.rank = .ofReal r) (y : Y.rank = .ofReal s)
    (z : Z.rank = .ofReal t) (e : t = r + s) : X ⊔ Y = Z :=
  eq_of_rank l ((z ▸ rank_mono l).antisymm (by rw [rank_sup d, x, y, e]; exact ofReal_add_le)) z

abbrev piece (A : Flags Ω) (s t : ℝ) : A.space.Sub := A.deg t ⊓ A.x s

abbrev flip (A : Flags Ω) : Flags Ω := A.about A.m A.x

section
variable (h : A.IsTripod)
include h

theorem isTripod_flip : (flip A).IsTripod :=
  ⟨h.mono, h.union, h.isSpace, h.flag_m, h.flag_x, h.unit_pos, fun t _ _ a c => by rw [inf_right_comm, sub_right_comm]; exact h.rank t c a⟩

theorem rank_piece (p : 0 ≤ s) (t) : (piece A s t).rank = .ofReal (A.unit * (t - s)) := by simpa [h.flag_m.top] using h.rank t p le_rfl
theorem rank_deg (t) : (A.deg t).rank = .ofReal (A.unit * t) := by simpa [piece, h.flag_x.top] using rank_piece h le_rfl t
theorem x_max (s) : A.x (max s 0) = A.x s := by obtain l | l := le_total s 0 <;> simp [l, h.flag_x.top]

theorem piece_mono {s' t'} (l : s' ≤ s) (l' : t ≤ t') : piece A s t ≤ piece A s' t' := inf_le_inf (h.mono l') (h.flag_x.anti l)

theorem disjoint_deg (p : 0 ≤ s) : Disjoint (A.deg s) (A.x s) := disjoint_iff.2 (by simpa using rank_piece h p s)

theorem piece_sup (p : 0 ≤ r) (l : r ≤ s) (l' : s ≤ t) : piece A r s ⊔ piece A s t = piece A r t :=
  sup_eq_of_rank ((disjoint_deg h (p.trans l)).mono inf_le_left inf_le_right) (sup_le (piece_mono h le_rfl l') (piece_mono h l le_rfl))
    (rank_piece h p s) (rank_piece h (p.trans l) t) (rank_piece h p t) (by ring)

theorem deg_sup (p : 0 ≤ s) (l : s ≤ t) : A.deg s ⊔ piece A s t = A.deg t := by simpa [piece, h.flag_x.top] using piece_sup h le_rfl p l

theorem iSup_deg_inf (X : A.space.Sub) : ⨆ t, A.deg t ⊓ X = X := by
  simpa [h.union, inf_comm] using (inf_iSup h.mono.directed_le X).symm

theorem isCompl_piece (p : 0 ≤ s) (l : s ≤ t) : IsCompl (piece A s t) (A.m (t - s)) := by
  have q := sub_nonneg.2 l
  have d : Disjoint (piece A s t) (A.m (t - s)) := disjoint_iff.2 (by simpa using h.rank t p q)
  refine ⟨d, codisjoint_iff_le_sup.2 (h.union ▸ iSup_le fun w => (h.mono (le_max_left w t)).trans ?_)⟩
  rw [← sup_eq_of_rank (d.mono_right inf_le_right) (sup_le (inf_le_of_left_le (h.mono (le_max_right w t))) inf_le_left)
    (rank_piece h p t) (rank_piece (isTripod_flip h) q _) (rank_deg h _) (show _ = _ + A.unit * _ by ring)]
  exact sup_le_sup_left inf_le_right _

theorem piece_le {Z} (l : ∀ s' > s, ∀ t' < t, piece A s' t' ≤ Z) : piece A s t ≤ Z := by
  have r s t : (piece A s t).rank = .ofReal (A.unit * (t - max s 0)) := by rw [piece, ← x_max h, rank_piece h (le_max_right ..)]
  refine inf_eq_left.1 (eq_of_rank inf_le_left (((rank_mono inf_le_left).trans (r s t).le).antisymm ?_) (r s t))
  have c : Continuous fun e : ℝ => ENNReal.ofReal (A.unit * (t - e - max (s + e) 0)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto (x := 𝓝[>] 0) ((c.tendsto' 0 _ (by simp)).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun e (p : 0 < e) => ?_)
  exact (r ..).ge.trans (rank_mono (le_inf (piece_mono h (by linarith) (by linarith)) (l _ (by linarith) _ (by linarith))))

end

section
variable {P : ℝ → ℝ → E.Sub} {m : ℝ → E.Sub} (h : IsIntervalTripod P m)
include h

end

end GaussianFoundations.Lines.Isom
