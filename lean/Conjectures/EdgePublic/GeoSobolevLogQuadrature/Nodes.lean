import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartEnergy
import Conjectures.EdgePublic.GeoLogNodeProducts

noncomputable section
namespace GSQ
open GeoLogCrit Metric Set

variable {n : ℕ}

def raw (x : S 2) : Edge.X := fun i => x.val i

lemma raw_sphere (x : S 2) : Edge.sphere (raw x) := by
  have hx : ‖toE (d := 2) (raw x)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simpa only [sq, Edge.sphere] using (norm_toE_eq_one_iff _).mp hx

lemma raw_inj : Function.Injective raw := by
  intro x y h
  exact Subtype.ext (PiLp.ext (congrFun h))

lemma raw_dist (x y : S 2) : Edge.chord (raw x) (raw y) = dist x y :=
  (dist_toE_eq_chord (d := 2) (raw x) (raw y)).symm

lemma raw_energy (x : Fin n → S 2) :
    Edge.score (raw ∘ x) = CapScale.energy 0 x := by
  unfold Edge.score CapScale.energy
  simp only [Function.comp_apply, raw_dist, CapScale.pair, CapScale.K,
    lt_irrefl, ite_false, ite_true]

lemma raw_opt {x : Fin n → S 2} (h : CapScale.Opt 0 x) (y : Fin n → Edge.X)
    (hy : (∀ i, Edge.sphere (y i)) ∧ Function.Injective y) :
    Edge.score (raw ∘ x) ≤ Edge.score y := by
  let z (i : Fin n) : S 2 := ⟨toE (d := 2) (y i), mem_sphere_zero_iff_norm.mpr
    ((norm_toE_eq_one_iff _).mpr (by simpa only [sq, Edge.sphere] using hy.1 i))⟩
  have hz : Function.Injective z := fun _ _ e => hy.2 (congrArg raw e)
  rw [raw_energy]
  exact (h.2 z (fun _ => hz)).trans_eq (raw_energy z).symm

def centred (x : Fin n → S 2) (a : S 2) : ℝ :=
  (∑ i, Real.log (dist a (x i))) + (n:ℝ) * (1/2 - Real.log 2)

theorem product_log_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → S 2,
      CapScale.Opt 0 x → ∀ a : S 2, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ i, r ≤ dist a (x i) * Real.sqrt n) → |centred x a| ≤ B - Real.log r := by
  obtain ⟨c,C,hc,hC,h⟩ := Conjectures.EdgePublic.GeoLogNodeProducts
  refine ⟨|Real.log c| + |Real.log C| + 1, by positivity, ?_⟩
  intro n hn x ho a r hr hr1 hnear
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx := h n hn (raw ∘ x)
    ⟨⟨fun i => raw_sphere (x i), raw_inj.comp (ho.1 le_rfl)⟩, ?_⟩
  case refine_1 =>
    intro y hy
    simpa only [Edge.score, Edge.chord, lt_irrefl, ite_false, ite_true] using raw_opt ho y hy
  have hz := hx.2 (raw a) (raw_sphere a)
  change
    let q := ∏ j, Edge.chord (raw a) (raw (x j))
    let m := min 1 (Real.sqrt n * sInf (range (fun j => Edge.chord (raw a) (raw (x j)))))
    c * Real.exp (-(n:ℝ)*(1/2-Real.log 2)) * m ≤ q ∧
    q ≤ C * Real.exp (-(n:ℝ)*(1/2-Real.log 2)) * m at hz
  simp only [raw_dist] at hz
  have hR : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hpos (i : Fin n) : 0 < dist a (x i) :=
    pos_of_mul_pos_left (hr.trans_le (hnear i)) hR.le
  have hmin : r ≤ min 1 (Real.sqrt n * sInf (range (fun j => dist a (x j)))) := by
    refine le_min hr1 ?_
    rw [mul_comm, ← div_le_iff₀ hR]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨i,rfl⟩
    exact (div_le_iff₀ hR).mpr (hnear i)
  have qpos : 0 < ∏ j, dist a (x j) := Finset.prod_pos fun i _ => hpos i
  have lo := Real.log_le_log (mul_pos (mul_pos hc (Real.exp_pos _)) hr)
    ((mul_le_mul_of_nonneg_left hmin (mul_pos hc (Real.exp_pos _)).le).trans hz.1)
  have hi := Real.log_le_log qpos (hz.2.trans
    (mul_le_of_le_one_right (mul_pos hC (Real.exp_pos _)).le (min_le_left _ _)))
  rw [Real.log_mul (by positivity) hr.ne', Real.log_mul hc.ne' (by positivity),
    Real.log_exp, Real.log_prod (fun i _ => (hpos i).ne')] at lo
  rw [Real.log_mul hC.ne' (by positivity), Real.log_exp,
    Real.log_prod (fun i _ => (hpos i).ne')] at hi
  unfold centred
  have hr' := Real.log_nonpos hr.le hr1
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

end GSQ
