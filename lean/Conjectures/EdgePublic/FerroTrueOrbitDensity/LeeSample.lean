import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeFlow
import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeAxis
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackMixture

noncomputable section
namespace FTOD.Lee
open Filter Finset Matrix NormedSpace
open scoped Topology

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Both time directions act by stability-preserving left multiplication. -/
structure Heat (U : Mat A) : Prop where
  forward : Acts U
  reverse : Acts U.transpose

lemma heat_one : Heat (1 : Mat A) := ⟨acts_one, by rw [transpose_one]; exact acts_one⟩

namespace Heat
variable {U V : Mat A}

lemma mul (hu : Heat U) (hv : Heat V) : Heat (U * V) :=
  ⟨hu.forward.mul hv.forward, by rw [transpose_mul]; exact hv.reverse.mul hu.reverse⟩

lemma transpose (hu : Heat U) : Heat U.transpose :=
  ⟨hu.reverse, by rw [transpose_transpose]; exact hu.forward⟩

theorem mirror (hu : Heat U) : Good (U.transpose * U) := by
  have h := hu.reverse _ (hu.forward 1 good_one)
  rwa [mul_one] at h

theorem prod {I : Type} (L : List I) (U : I → Mat A) (h : ∀ i ∈ L, Heat (U i)) :
    Heat (L.map U).prod := by
  induction L with
  | nil => exact heat_one
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h j (List.mem_cons_self ..)).mul (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem limit {P : ℕ → Mat A} (h : ∀ n, Heat (P n))
    (hl : Tendsto P atTop (𝓝 U)) : Heat U := by
  refine ⟨Acts.limit (fun n => (h n).forward) hl,
    Acts.limit (fun n => (h n).reverse) ?_⟩
  exact (show Continuous (fun m : Mat A => m.transpose) from
    continuous_id.matrix_transpose).continuousAt.tendsto.comp hl

theorem of_tangent {H : Mat A} (hH : Tangent H) (hs : H.transpose = H) : Heat (exp H) :=
  ⟨hH.acts,by rw [← Matrix.exp_transpose, hs]; exact hH.acts⟩

theorem exp_sum {I : Type} (s : Finset I) (x y : I → A)
    (p : I → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    Heat (exp (∑ i ∈ s, p i • FSM.T (Equiv.swap (x i) (y i)))) := by
  apply of_tangent (Tangent.sum s fun i hi => tangent_swap (x i) (y i) (hp i hi))
  rw [transpose_sum]
  exact sum_congr rfl fun i _ => by
    rw [transpose_smul, FSM.T_transpose (Equiv.swap_mul_self _ _)]

/-- Independent nonnegative rates can change between consecutive steps. -/
theorem exp_word {I J : Type} (steps : List J) (s : Finset I) (x y : I → A)
    (p : J → I → ℝ) (hp : ∀ j ∈ steps, ∀ i ∈ s, 0 ≤ p j i) :
    Heat (steps.map fun j => exp (∑ i ∈ s, p j i • FSM.T (Equiv.swap (x i) (y i)))).prod :=
  Heat.prod steps _ (fun j hj => exp_sum s x y (p j) (hp j hj))

theorem ordinary (l : ℕ) {β : ℝ} (hb : 0 ≤ β) : Heat (exp (spinH l β)) := by
  rw [spinH, Finset.smul_sum]
  exact exp_sum univ (fun i => i.1) FSM.tip (fun _ => β / 2) (fun _ _ => by positivity)

end Heat

def axial (U : Mat A) (h : ℝ) := U * exp ((h/2) • spinM A)

omit [DecidableEq A] in
lemma spinM_symm : (spinM A).transpose = spinM A := by
  ext u v
  simp only [spinM, transpose_apply, diagonal_apply]
  by_cases h : u = v
  · rw [h]
  simp [h,Ne.symm h]

lemma axial_trace (U : Mat A) (h : ℝ) :
    trace ((axial U h).transpose * axial U h) =
      trace (U.transpose * U * exp (h • spinM A)) := by
  let D := exp ((h/2) • spinM A)
  have hd : D.transpose = D := by unfold D; rw [← Matrix.exp_transpose,
    transpose_smul, spinM_symm]
  have he : D * D = exp (h • spinM A) := by
    unfold D
    rw [← sq, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold axial
  rw [transpose_mul, hd, mul_assoc D, trace_mul_comm D, ← mul_assoc U.transpose,
    mul_assoc (U.transpose * U), he]

lemma row_energy (U : Mat A) (t Z₀ x : ℝ) :
    row (U.transpose * U) t Z₀ x =
    trace ((axial U (t*x)).transpose * axial U (t*x)) / Z₀ := by
  rw [axial_trace,row_trace]

lemma row_rescale (U : Mat A) (t Z₀ x : ℝ) (c : ℝ) :
    row ((c • U).transpose * (c • U)) t Z₀ x =
      row (U.transpose * U) t (Z₀ / c^2) x := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  unfold row
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,div_div_eq_mul_div]
  ring

end FTOD.Lee

end

noncomputable section
namespace FTOD.Lee
open Finset Filter Matrix NormedSpace
open scoped Topology

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The physical half evolution may include a positive scalar which depends
on the sample but is common to every applied field. -/
def ScaledHeat (U : Mat A) := ∃ c : ℝ, 0 < c ∧ ∃ H : Mat A, Heat H ∧ U = c • H

lemma Heat.scaled {U : Mat A} (h : Heat U) : ScaledHeat U :=
  ⟨1,one_pos,U,h,(one_smul _ _).symm⟩

namespace ScaledHeat
variable {U W : Mat A}

lemma mul (h : ScaledHeat U) (k : ScaledHeat W) : ScaledHeat (U * W) := by
  obtain ⟨c,hc,X,hX,rfl⟩ := h
  obtain ⟨d,hd,Y,hY,rfl⟩ := k
  exact ⟨c*d,mul_pos hc hd,X*Y,hX.mul hY,by
    rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul]⟩

lemma smul {r : ℝ} (h : ScaledHeat U) (hr : 0 < r) : ScaledHeat (r • U) := by
  obtain ⟨c,hc,X,hX,rfl⟩ := h
  exact ⟨r*c,mul_pos hr hc,X,hX,smul_smul _ _ _⟩

lemma row_laws (h : ScaledHeat U) (t : ℝ) {Z₀ : ℝ} (hZ : 0 < Z₀) :
    (∀ x, 0 < row (U.transpose * U) t Z₀ x) ∧
    ∀ T : ℝ, 0 < T → T = t*(Fintype.card A:ℝ) →
      ConvexOn ℝ Set.univ (fieldRate T (row (U.transpose * U) t Z₀)) ∧
      Nonempty (RootField t T (row (U.transpose * U) t Z₀)) := by
  obtain ⟨c,hc,X,hX,rfl⟩ := h
  rw [show row ((c • X).transpose * (c • X)) t Z₀ =
      row (X.transpose * X) t (Z₀/c^2) from funext fun x => row_rescale X t Z₀ x c]
  have hz : 0 < Z₀/c^2 := by positivity
  exact ⟨hX.mirror.row_pos t hz,fun _ hp he =>
    ⟨hX.mirror.row_convex t hp hz,hX.mirror.factorization hz he⟩⟩

end ScaledHeat

structure Ensemble (A : Type) [Fintype A] [DecidableEq A] where
  Ω : Type
  rows : Finset Ω
  w : Ω → ℝ
  nn : ∀ i ∈ rows, 0 ≤ w i
  mass : ∃ i ∈ rows, 0 < w i
  U : Ω → Mat A
  valid : ∀ i ∈ rows, ScaledHeat (U i)

namespace Ensemble

def ofDraw {Ω : Type} [Fintype Ω] (μ : Pack.Draw Ω) (U : Ω → Mat A)
    (hu : ∀ i, ScaledHeat (U i)) : Ensemble A where
  Ω := Ω
  rows := univ
  w := μ.w
  nn := fun i _ => μ.nn i
  mass := by
    by_contra! h
    have hh := sum_nonpos h
    rw [μ.prob] at hh
    exact one_pos.not_ge hh
  U := U
  valid := fun i _ => hu i

variable (a : Ensemble A)

def table (t : ℝ) {Z₀ : ℝ} (hZ : 0 < Z₀) : FourTable where
  Ω := a.Ω
  rows := a.rows
  w := a.w
  F := fun i => row ((a.U i).transpose * a.U i) t Z₀
  nonneg := a.nn
  mass := a.mass
  pos := fun i hi => ((a.valid i hi).row_laws t hZ).1

def halfField (A : Type) [Fintype A] [DecidableEq A] (t x : ℝ) : Mat A :=
  exp ((t*x/2) • spinM A)

def replicas (t x y : ℝ) :=
  ∑ i ∈ a.rows, a.w i * Pack.pair (a.U i) (halfField A t x) (halfField A t y)

lemma moment_eq (t x y : ℝ) {Z₀ : ℝ} (hZ : 0 < Z₀) :
    (a.table t hZ).moment x y = a.replicas t x y / Z₀^2 := by
  unfold FourTable.moment replicas
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [table, row_energy, Pack.pair, Pack.energy, halfField, axial,
    div_mul_div_comm, sq, mul_div_assoc]

end Ensemble

def Tested (x y : ℝ) : Prop :=
  (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 3)

variable {t T ε Z₀ : ℕ → ℝ} {b : ℕ → ℝ → ℝ} {m : ℝ} {s : Scale}

/-- All field geometry follows from positive swap evolutions. The remaining
input compares four unnormalized common-draw two-copy moments. -/
structure ReplicaInput (s : Scale) (a : ∀ n, Ensemble (X (s.l n))) (t T ε Z₀ : ℕ → ℝ)
    (b : ℕ → ℝ → ℝ) : Prop where
  small : ∀ n, 0 < t n
  rate : ∀ n, T n = t n * (V (s.l n) : ℝ)
  den : ∀ n, 0 < Z₀ n
  vanishes : Tendsto t atTop (𝓝 0)
  diverges : Tendsto T atTop atTop
  error : Tendsto ε atTop (𝓝 0)
  moments : ∀ n x y, Tested x y →
    |Real.log ((a n).replicas (t n) x y / (Z₀ n)^2) / T n - (b n x + b n y)| ≤ ε n

namespace ReplicaInput
variable {a : ∀ n, Ensemble (X (s.l n))}

theorem select (h : ReplicaInput s a t T ε Z₀ b) :
    FourInput (fun n => (a n).table (t n) (h.den n)) t T ε b := by
  have hp (n : ℕ) : 0 < T n := by
    rw [h.rate]
    exact mul_pos (h.small n) (volume_pos _)
  have hN (n : ℕ) : T n = t n * (Fintype.card (X (s.l n)) : ℝ) := by
    rw [volume_card, h.rate]
  refine ⟨h.small,hp,h.vanishes,h.diverges,h.error,?_,?_,?_⟩
  · intro n
    refine FourTable.match_of_abs _ (fun x y hxy => ?_)
    rw [Ensemble.moment_eq]
    exact h.moments n x y hxy
  · intro n i hi
    exact (((a n).valid i hi).row_laws (t n) (h.den n)).2 _ (hp n) (hN n) |>.1
  · intro n i hi
    exact (((a n).valid i hi).row_laws (t n) (h.den n)).2 _ (hp n) (hN n) |>.2

theorem zero_field (h : ReplicaInput s a t T ε Z₀ b) (hb : ThreeFields b m) :
    Tendsto (fun n => b n 0) atTop (𝓝 (-(m^2))) := h.select.zero_field hb

theorem squareFloor (h : ReplicaInput s a t T ε Z₀ b) (hb : ThreeFields b m) (β : ℝ)
    (hj : ∀ᶠ n in atTop,
      -(3 * s.expect β n (fun w => meanSpin (s.block n) w ^ 2)) ≤ b n 0) :
    s.SquareFloor β m := h.select.squareFloor hb s β hj

end ReplicaInput
end FTOD.Lee

end
