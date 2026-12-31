import Conjectures.Bsd.ClosureHwCelllongZero.Proof.TileLift33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window FlipHarm
open DirectBank Cumulative MeasureTheory Finset Filter Topology

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ)

abbrev Slot (P : Palette) := Slice P × ℕ × Bool
def slots : Finset (Slot P) := univ ×ˢ (range M ×ˢ univ)

def node (i : ι) (p : Slot P) : Vertex P ι :=
  (i,p.1,if p.2.2 then p.2.1+1 else p.2.1)

def basis (i : ι) (p : Slot P) (y : ℝ) :=
  let k := p.1
  let j := p.2.1
  (Set.Ioc (start33 P (a i) k M j) (tileHi P (a i) k)).indicator
    (fun x => Real.exp (tileBase P (a i) k - x)/P.norm * (if p.2.2 then 1 else -1)) y

lemma profile_sum (i : ι) (f : Vertex P ι → ℝ) (y : ℝ) :
    profile P a M i f y =
      ∑ p ∈ slots P M, basis P a M i p y * f (node P i p) := by
  unfold profile part stair slots
  rw [sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_product,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : y ∈ Set.Ioc (start33 P (a i) k M j) (tileHi P (a i) k)
  · simp only [basis,node,Set.indicator_of_mem h,Bool.false_eq_true,↓reduceIte]
    ring
  · simp [basis,h]

lemma basis_meas (i : ι) (p : Slot P) : Measurable (basis P a M i p) := by
  exact Measurable.indicator (by fun_prop) measurableSet_Ioc

lemma basis_le (i : ι) (p : Slot P) (y : ℝ) : |basis P a M i p y| ≤ 2 := by
  by_cases h : y ∈ Set.Ioc (start33 P (a i) p.1 M p.2.1) (tileHi P (a i) p.1)
  · have h₀ := start33_mono P (a i) p.1 M (Nat.zero_le p.2.1)
    rw [start33_zero] at h₀
    have ht : y ∈ Set.Ioc (tileLo P (a i) p.1) (tileHi P (a i) p.1) :=
      ⟨h₀.trans_lt h.1,h.2⟩
    simp only [basis,Set.indicator_of_mem h,← tile33_f P (a i) p.1 ht,
      abs_mul,abs_of_pos (P.f_pos _)]
    split <;> simpa using P.f_le (P.wrap (y+(a i).1))
  · simp [basis,h]

variable (x : ι → ℝ) (t : ℝ) (i j : ι) (q : PPIdx)

def crossBasis (p : Slot P × Slot P) (z : ℝ) :=
  basis P a M i p.1 (z-(t+x i)) * basis P a M j p.2 (z+shift q-(t+x j))

def crossMass (p : Slot P × Slot P) :=
  ∫ z in stripe (x i) (x j) q t, crossBasis P a M x t i j q p z

lemma cross_int (p : Slot P × Slot P) :
    Integrable (crossBasis P a M x t i j q p)
      (volume.restrict (stripe (x i) (x j) q t)) := by
  letI : IsFiniteMeasure (volume.restrict (stripe (x i) (x j) q t)) := by
    unfold stripe; infer_instance
  refine intable_c ?_ (2*2) ?_
  · exact ((Measurable.comp (basis_meas P a M i p.1) (by fun_prop)).mul
      (Measurable.comp (basis_meas P a M j p.2) (by fun_prop))).aestronglyMeasurable
  intro y
  rw [crossBasis,abs_mul]
  exact mul_le_mul (basis_le ..) (basis_le ..) (abs_nonneg _) (by norm_num)

def crossProfile (f : Vertex P ι → ℝ) :=
  ∫ z in stripe (x i) (x j) q t,
    profile P a M i f (z-(t+x i)) * profile P a M j f (z+shift q-(t+x j))

lemma cross_profile_sum (f : Vertex P ι → ℝ) :
    crossProfile P a M x t i j q f =
      ∑ p ∈ slots P M ×ˢ slots P M,
        crossMass P a M x t i j q p * (f (node P i p.1)*f (node P j p.2)) := by
  have h (z : ℝ) :
      profile P a M i f (z-(t+x i)) * profile P a M j f (z+shift q-(t+x j)) =
        ∑ p ∈ slots P M ×ˢ slots P M, crossBasis P a M x t i j q p z *
          (f (node P i p.1)*f (node P j p.2)) := by
    rw [profile_sum,profile_sum,sum_product,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by unfold crossBasis; ring
  unfold crossProfile
  simp_rw [h]
  rw [integral_finsetSum _ (fun p _ => (cross_int P a M x t i j q p).mul_const _)]
  exact sum_congr rfl fun p _ => integral_mul_const _ _

def pair (φ : ℝ) :=
  ∫ z : RailPoint,
    profile P a M i (fun p => clip (radius P a M p) z.2.1) (z.1-(t+x i)) *
    profile P a M j (fun p => clip (radius P a M p) (rot φ z.2).1) (z.1+shift q-(t+x j))
    ∂(volume.restrict (stripe (x i) (x j) q t)).prod (gauss.prod gauss)

lemma pair_sum (φ : ℝ) :
    pair P a M x t i j q φ =
      ∑ p ∈ slots P M ×ˢ slots P M, crossMass P a M x t i j q p *
        Walsh.kernel (clip (radius P a M (node P i p.1)))
          (clip (radius P a M (node P j p.2))) (Real.cos φ) := by
  let g (p : Slot P × Slot P) (v : ℝ × ℝ) :=
    clip (radius P a M (node P i p.1)) v.1 *
      clip (radius P a M (node P j p.2)) (rot φ v).1
  have ig (p : Slot P × Slot P) : Integrable (g p) (gauss.prod gauss) := by
    refine intable_c (by unfold g clip rot; fun_prop)
      (|radius P a M (node P i p.1)| * |radius P a M (node P j p.2)|) ?_
    exact fun v => clip_prod_le .. 
  have h (z : RailPoint) :
      profile P a M i (fun p => clip (radius P a M p) z.2.1) (z.1-(t+x i)) *
      profile P a M j (fun p => clip (radius P a M p) (rot φ z.2).1) (z.1+shift q-(t+x j)) =
        ∑ p ∈ slots P M ×ˢ slots P M, crossBasis P a M x t i j q p z.1 * g p z.2 := by
    rw [profile_sum,profile_sum,sum_product,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by unfold crossBasis g; ring
  letI : IsFiniteMeasure (volume.restrict (stripe (x i) (x j) q t)) := by
    unfold stripe; infer_instance
  unfold pair
  simp_rw [h]
  rw [integral_finsetSum _ (fun p _ => (cross_int P a M x t i j q p).mul_prod (ig p))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_prod_mul,Walsh.kernel_rotate (Walsh.clip_test _) (Walsh.clip_test _)] <;> rfl
end ShortPhase.TileLift
end
