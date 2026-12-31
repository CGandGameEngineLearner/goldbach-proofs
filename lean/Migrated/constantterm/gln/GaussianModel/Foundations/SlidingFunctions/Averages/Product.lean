-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Ramps.Main
import GaussianModel.Foundations.Motives.Ramps.Sum

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives RampLaws Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {S : Set Site} {y y' z z' w w' : L.SubspaceFlag} {T : Finset ℝ} {a b N : ℝ} {X X' : L.Sub Unit}
  {V : L.Div} {v : L.Place}

theorem integrates_lenIn (B) (U : (Loc v N).Sub Unit) (z : L.SubspaceFlag) :
    Integrates (fun t => lenIn B U (z t) - if t ≤ 0 then lenIn B U ⊤ else 0) (B * (2 * (hat v N z).meanOn U - z.mean)) :=
  ((((integrates_meanOn (hat v N z) U).mul 2).sub (integrates_mean z)).mul B).congr (fun t => by split_ifs <;> simp [lenIn, inf_comm U]; ring) rfl

omit [Places L] in
theorem mul_inf_sup {F G : L.Sheaf Unit} (f : Lies S F) (g : Lies Sᶜ G) (x : Bdl X) (x' : Bdl X') (i : On S X) (i' : On Sᶜ X') :
    sheaf (X ⊔ X') ⊓ F * G ≤ sheaf X ⊓ F * G ⊔ sheaf X' ⊓ F * G := by
  have e := congrArg (Lin.Sub.reindex (.punitProd Unit)) (product_inf_sheaf_sup ⟨S, f, g⟩ ⟨S, f, lies_sheaf i'⟩ ⟨S, lies_sheaf i, g⟩ ⟨S, i, i'⟩ x x')
  rw [Lin.Sub.reindex_inf, ← sheaf_reindex _ (Bdl.sup (Bdl.left x) (Bdl.right x')), Lin.Sub.reindex_sup, Lin.Sub.reindex_sup, show (X.left Unit).reindex (.punitProd Unit) = X by ext; simp [Unique.forall_iff],
    show (X'.right Unit).reindex (.punitProd Unit) = X' by ext; simp [Unique.forall_iff], inf_comm] at e
  exact e.trans_le (sup_le_sup (le_inf ((mul_le_inf ..).trans (by order)) (le_sup_left.trans (e.ge.trans inf_le_right)))
    (le_inf ((mul_le_inf ..).trans (by order)) (le_sup_right.trans (e.ge.trans inf_le_right))))

theorem midRampPairing_top (v : L.Place) (a) (y y' : L.SubspaceFlag) : midRampPairing v a y y' (ind ⊤) = (y.mean + y'.mean) / 2 := by
  at_order N p; simp [mean_ramp_eq_mean p (unit_pos a)]

section
variable (o : HasOrder v V a) (q : 0 < a) (h : Fits T b y) (h' : Fits T b y') (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·))
  (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
include o q h h' k k' s s' t t'

private theorem modular (x : Bdl X) (x' : Bdl X') (i : On S X) (i' : On Sᶜ X') :
    midRampPairing v a (y + w) (y' + w') (ind (X ⊔ X')) + midRampPairing v a (y + w) (y' + w') (ind (X ⊓ X')) ≤
      midRampPairing v a (y + w) (y' + w') (ind X) + midRampPairing v a (y + w) (y' + w') (ind X') := by
  have p := h.pos
  refine le_of_forall_pos_le_add fun ε e => le_of_mul_le_mul_left ?_ q
  obtain ⟨δ, d, l⟩ := exists_between (lt_min p (show 0 < ε / 4 by positivity))
  rw [lt_min_iff] at l
  obtain ⟨G, g⟩ := exists_grid d l.1.le
  have lies {S} {y y' : L.SubspaceFlag} (s : y.In (On S ·)) (s' : y'.In (On S ·)) : Lies S (midSheaf V T G (3 * b) y y') :=
    (Lies S).finsetSup fun _ _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')
  have deep {y y' : L.SubspaceFlag} (h : Fits T b y) (h' : Fits T b y') : ideal ((6 * b) • V) ≤ midSheaf V T G (3 * b) y y' := by
    obtain ⟨x, m, -⟩ := g.near 0 (by simp [p.le])
    obtain ⟨lo, hi⟩ := g.bound x m
    exact Finset.le_sup_of_le m (le_inf (h.ideal_le o.effective (by linarith)) (h'.ideal_le o.effective (by linarith)))
  have o' := o.smul (c := 6 * b) (by positivity)
  have C {X} (x : Bdl X) := shortfall_mem (N := 12 * b * a) (G := G + G) (F := midSheaf V T G (3 * b) y y' * midSheaf V T G (3 * b) w w') o q (h.add k) (h'.add k')
    (by linarith) (Finset.forall_mem_image₂.2 fun x m y n => by have := g.bound x m; have := g.bound y n; push_cast; grind)
    (by rw [mul_add, add_smul, ideal_add o'.effective o'.effective]
        exact (Apart.mul_le_mul_left ⟨univ, by simp⟩ (deep h h')).trans (Apart.mul_le_mul_right ⟨S, lies s s', lies t t'⟩ (deep k k')))
    (sup_mul_sup_le (fun _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')) (fun _ => (Lies _).inf (lies_rampSheaf t) (lies_rampSheaf t'))
      fun x m z n => Finset.le_sup_of_le (Finset.add_mem_add m n) <| by
        obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (g.bound x m) (g.bound z n)
        refine (inf_mul_inf_le (lies_rampSheaf s) (lies_rampSheaf s') (lies_rampSheaf t) (lies_rampSheaf t')).trans ((inf_le_inf
          (rampSheaf_mul_le o.effective h k s t (by linarith) (by linarith)) (rampSheaf_mul_le o.effective h' k' s' t' (by linarith) (by linarith))).trans_eq ?_)
        push_cast; congr 2 <;> ring) x
  have A := add_le_add (shortfall_le o q h h' g ⟨d, l.1.le⟩) (shortfall_le o q k k' g ⟨d, l.1.le⟩)
  have B := add_le_add (add_le_add (C x).1 (C x').1) (add_le_add (C (Bdl.sup x x')).2 (C (Bdl.inf x x')).2)
  have M := (add_le_add (lenTo_mono (mul_inf_sup (lies s s') (lies t t') x x' i i') v le_rfl) le_rfl).trans (lenTo_sup_add_inf _ _ v (12 * b * a))
  rw [← inf_inf_distrib_right, ← sheaf_inf x x'] at M
  simp only [shortfall, lenTo_mul (N := 12 * b * a) o' (deep h h') (deep k k') Bdl.top (On S).top (lies s s') (lies t t') (by linarith)] at A B
  simp only [midRampPairing_top, mean_add, sheaf_top, top_inf_eq, show rk (⊤ : L.Sub Unit) = 1 by simp, eq_sub_of_add_eq (rk_sup_add_inf X X')] at A B
  linarith [mul_le_mul_of_nonneg_left l.2.le q.le]

private theorem add_fits (x : ∀ τ, Bdl (z τ)) (x' : ∀ τ, Bdl (z' τ)) (i : z.In (On S ·)) (i' : z'.In (On Sᶜ ·)) :
    midRampPairing v a (y + w) (y' + w') (z + z') = midRampPairing v a (y + w) (y' + w') z + midRampPairing v a (y + w) (y' + w') z' := by
  have p := (h.add k).pos
  have f := midRampPairing_ind_eq v q p le_rfl (h.add k).bounded (h'.add k').bounded
  generalize mid (rampFlag v _ a (y + w)) _ 0 = U at f
  have e (z) := (integrates_midRampPairing v a (y + w) (y' + w') z).unique (integrates_lenIn (3 * (b + b)) U z) fun _ => by simp only [← f, midRampPairing_top]
  have : (hat v _ z + hat v _ z').meanOn U ≤ (hat v _ z).meanOn U + (hat v _ z').meanOn U := by
    simpa [mean_induce] using mean_mono (map_add_le (y := hat v _ z) (z := hat v _ z') (f := induce ⊥ U) fun σ τ => Between.ext <| by
      have m := modular o q h h' k k' s s' t t' (x σ) (x' τ) (i σ) (i' τ)
      simp only [f, lenIn, ← mul_add, redAt_sup_indep ⟨S, i σ, i' τ⟩, redAt_inf_indep ⟨S, i σ, i' τ⟩, inf_comm U] at m
      have r := rk_sup_add_inf (redAt v _ (z σ) ⊓ U) (redAt v _ (z' τ) ⊓ U)
      rw [← inf_inf_distrib_right] at r
      simpa using (eq_of_le_of_rk_le (sup_le (inf_le_inf_right U (le_sup_left (a := redAt v _ (z σ)) (b := redAt v _ (z' τ)))) (inf_le_inf_right U le_sup_right))
        (by linarith [le_of_mul_le_mul_left m (by positivity), rk_sup_add_inf (z σ) (z' τ)])).symm)
  rw [e, e, e, hat, (isSpec_redMap v _).scales.map_add fun σ τ => redAt_inf_indep ⟨S, i σ, i' τ⟩, this.antisymm (le_meanOn_add ..), mean_add]; ring

end

variable (r : RegularPlace v) (a) (s : y.In (On S ·)) (s' : y'.In (On S ·)) (i : z.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·)) (i' : z'.In (On Sᶜ ·))
include r s s' i t t' i'

theorem _root_.GaussianFoundations.Motives.RegularPlace.midRampPairing_add_add : midRampPairing v a (y + w) (y' + w') (z + z') =
    midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean + (midRampPairing v a w w' z' + (y.mean + y'.mean) / 2 * z'.mean) := by
  rw [← r.midRampPairing_add a s s' i t t', ← r.midRampPairing_add a t t' i' (by simpa using s) (by simpa using s'), add_comm w, add_comm w']
  obtain ⟨V, o⟩ := r.exists_order (unit_pos a).le
  obtain ⟨S, f, g, F, G⟩ := exists_simple_apart (S := S) (A := {y, y', z}) (B := {w, w', z'}) (by simp) (by simp) (by simp [*]) (by simp [*])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at F G
  obtain ⟨⟨s, c⟩, ⟨s', c'⟩, i, e⟩ := F
  obtain ⟨⟨t, d⟩, ⟨t', d'⟩, i', e'⟩ := G
  have lim {f f' g : ℕ → L.SubspaceFlag} {y y' z} (c : Converges f atTop y) (c' : Converges f' atTop y') (e : Converges g atTop z) :
      Tendsto (fun n => midRampPairing v a (f n) (f' n) (g n)) atTop (𝓝 (midRampPairing v a y y' z)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (abs_sub_le ..).trans (add_le_add
      (show |_ - midRampPairing v a y y' (g n)| ≤ (d2 (f n) y + d2 (f' n) y') / 2 * ‖g n‖ by
        grw [abs_midRampPairing_sub_left, rampDist_le_l2Dist, rampDist_le_l2Dist] <;> simp) (abs_midRampPairing_sub_right ..)))
      (by simpa using (((Tendsto.add c c').div_const 2).mul e.norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) e)))
  refine tendsto_nhds_unique (lim (c.add d) (c'.add d') (e.add e')) (((lim (c.add d) (c'.add d') e).add (lim (c.add d) (c'.add d') e')).congr fun n => ?_)
  obtain ⟨T, b, k⟩ := exists_fits (A := {f y n, f y' n, g w n, g w' n}) (by simp) (by simp [s n, s' n, t n, t' n])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at k
  rw [show midRampPairing v a = midRampPairing v (unit a) by unfold midRampPairing; rw [unit_eq (unit_pos a)],
    add_fits o (unit_pos a) k.1 k.2.1 k.2.2.1 k.2.2.2 (s n).2 (s' n).2 (t n).2 (t' n).2 (i n).1.bdl (i' n).1.bdl (i n).2 (i' n).2]

end GaussianFoundations.SlidingFunctions.Averages
