import Mathlib
noncomputable section
namespace Polygon
variable {k : ℕ} [NeZero k]
def avg (z : Fin k → ℝ) : ℝ := (∑ i, z i) / (k : ℝ)
lemma knz : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
lemma sum_shift (z : Fin k → ℝ) : (∑ i, z (i + 1)) = ∑ i, z i := by
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin k)) (fun i => z (i + 1)) z (fun _ => rfl)
lemma sum_avg (z : Fin k → ℝ) : (∑ i, z i) = (k : ℝ) * avg z := by
  unfold avg
  field_simp [knz (k := k)]
lemma avg_const (t : ℝ) : avg (fun _ : Fin k => t) = t := by
  simp [avg, knz (k := k)]
lemma constant_of_shift (z : Fin k → ℝ) (h : ∀ i, z (i + 1) = z i) :
    ∀ i, z i = z 0 := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    intro i
    refine Fin.induction rfl ?_ i
    intro j hj
    have he : (j.castSucc : Fin (n + 1)) + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (show j.castSucc < Fin.last n from j.isLt)]
      rfl
    simpa only [he] using (h j.castSucc).trans hj

def L (c : ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun z i := c * (z (i + 1) - z i) + avg z
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, avg, Finset.sum_add_distrib, add_div]
    ring
  map_smul' t z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, avg, ← Finset.mul_sum]
    ring
lemma avg_L (c : ℝ) (z : Fin k → ℝ) : avg (L c z) = avg z := by
  change ((∑ i, (c * (z (i + 1) - z i) + avg z)) / (k : ℝ)) = avg z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_shift]
  simp [knz (k := k)]
lemma L_bijective (c : ℝ) (hc : c ≠ 0) : Function.Bijective (L (k := k) c) := by
  have hinj : Function.Injective (L (k := k) c) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have ha : avg z = 0 := by
      have hh := congrArg avg hz
      rw [avg_L] at hh
      simpa [avg] using hh
    have hd (i) : z (i + 1) = z i := by
      have hh := congrFun hz i
      change c * (z (i + 1) - z i) + avg z = 0 at hh
      rw [ha, add_zero] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
    have hconst : z = fun _ => z 0 := funext (constant_of_shift z hd)
    have he : avg z = z 0 := (congrArg avg hconst).trans (avg_const _)
    have hz0 : z 0 = 0 := by linarith
    ext i
    simpa only [Pi.zero_apply, hz0] using constant_of_shift z hd i
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

omit [NeZero k] in
lemma square_shift (z : Fin k → ℝ) (t : ℝ) :
    (∑ i, (z i - t) ^ 2) = (∑ i, z i ^ 2) - 2 * t * (∑ i, z i) + (k : ℝ) * t ^ 2 := by
  calc
    _ = ∑ i, (z i ^ 2 - 2 * t * z i + t ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
lemma square_center (z : Fin k → ℝ) :
    (∑ i, (z i - avg z) ^ 2) = (∑ i, z i ^ 2) - (k : ℝ) * (avg z) ^ 2 := by
  rw [square_shift, sum_avg z]
  ring


end Polygon


namespace Polygon
variable {k : ℕ} [NeZero k]
def edge (b c : ℝ) (u w : Fin k → ℝ) (i : Fin k) :=
  b / 2 * (u (i + 1) + u i) + c * (w (i + 1) - w i)
def T (b c : ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) :=
  (z.1, fun i => edge b c z.1 z.2 i - b * avg z.1 + avg z.2)
lemma sum_edge (b c : ℝ) (u w : Fin k → ℝ) :
    (∑ i, edge b c u w i) = b * ∑ i, u i := by
  simp only [edge, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_shift, sum_shift]
  ring
lemma avg_T (b c : ℝ) (u w : Fin k → ℝ) : avg ((T b c (u,w)).2) = avg w := by
  change (∑ i, (edge b c u w i - b * avg u + avg w)) / (k : ℝ) = avg w
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_edge, sum_avg u]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [knz (k := k)]
  ring
lemma T_bijective (b c : ℝ) (hc : c ≠ 0) : Function.Bijective (T (k := k) b c) := by
  constructor
  · rintro ⟨u,w⟩ ⟨u',w'⟩ h
    have hu : u = u' := congrArg Prod.fst h
    subst u'
    have hl : L c w = L c w' := by
      ext i
      have hh := congrFun (congrArg Prod.snd h) i
      change edge b c u w i - b * avg u + avg w =
        edge b c u w' i - b * avg u + avg w' at hh
      change c * (w (i + 1) - w i) + avg w = c * (w' (i + 1) - w' i) + avg w'
      dsimp [edge] at hh
      linarith
    exact Prod.ext rfl ((L_bijective c hc).1 hl)
  · rintro ⟨u,y⟩
    obtain ⟨w, hw⟩ := (L_bijective (k := k) c hc).2
      (fun i => y i - b / 2 * (u (i + 1) + u i) + b * avg u)
    refine ⟨(u,w), Prod.ext rfl ?_⟩
    ext i
    have hh := congrFun hw i
    change c * (w (i + 1) - w i) + avg w =
      y i - b / 2 * (u (i + 1) + u i) + b * avg u at hh
    change edge b c u w i - b * avg u + avg w = y i
    dsimp [edge]
    linarith
lemma identity (b c : ℝ) (hb : b ≠ 0) (u w : Fin k → ℝ) :
    (∑ i, edge b c u w i ^ 2) / b - (∑ i, u i ^ 2) =
      (∑ i, ((T b c (u,w)).2 i - avg ((T b c (u,w)).2)) ^ 2) / b -
      (∑ i, (u i - avg u) ^ 2) - (1-b) * (k : ℝ) * avg u ^ 2 := by
  have hy (i) : (T b c (u,w)).2 i - avg ((T b c (u,w)).2) =
      edge b c u w i - b * avg u := by
    rw [avg_T]
    change edge b c u w i - b * avg u + avg w - avg w = _
    ring
  simp_rw [hy]
  rw [square_shift, square_center, sum_edge, sum_avg u]
  field_simp [hb]
  ring
end Polygon


theorem Conjectures.EdgePublic.TypeiiPolygonHessianForm : (by
  classical
  exact (∀ (k : ℕ) [NeZero k], 7 ≤ k → ∀ b c : ℝ, 0 < b → b < 1 → 0 < c →
  let avg := fun u : Fin k → ℝ => (∑ i, u i) / (k : ℝ)
  let edge := fun (u w : Fin k → ℝ) (i : Fin k) =>
    b / 2 * (u (i + 1) + u i) + c * (w (i + 1) - w i)
  let T := fun z : (Fin k → ℝ) × (Fin k → ℝ) =>
    (z.1, fun i => edge z.1 z.2 i - b * avg z.1 + avg z.2)
  Function.Bijective T ∧ ∀ (u w : Fin k → ℝ),
    let y := (T (u, w)).2
    (∑ i, (edge u w i) ^ 2) / b - (∑ i, (u i) ^ 2) =
      (∑ i, (y i - avg y) ^ 2) / b - (∑ i, (u i - avg u) ^ 2) -
        (1 - b) * (k : ℝ) * (avg u) ^ 2)) := by
  intro k hk hseven b c hb hb1 hc
  change Function.Bijective (Polygon.T b c) ∧ _
  refine ⟨Polygon.T_bijective b c (ne_of_gt hc), ?_⟩
  intro u w
  exact Polygon.identity b c (ne_of_gt hb) u w

end
