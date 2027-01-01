import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecProj

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {X : Type} [MeasurableSpace X]

structure Bd (f : X → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C

variable {f g : X → ℝ}
lemma Bd.it (hf : Bd f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨M,hM⟩ := hf.bdd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hM x)
lemma Bd.mul (hf : Bd f) (hg : Bd g) : Bd (fun x => f x * g x) := by
  obtain ⟨M,hM⟩ := hf.bdd
  obtain ⟨N,hN⟩ := hg.bdd
  exact ⟨hf.meas.mul hg.meas, M*N, fun x => by
    rw [abs_mul]; exact mul_le_mul (hM x) (hN x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))⟩
lemma Bd.square (hf : Bd f) : Bd (fun x => f x ^ 2) := by simpa only [sq] using hf.mul hf
lemma Bd.const (c : ℝ) : Bd (fun _ : X => c) := ⟨measurable_const, |c|,fun _ => le_rfl⟩
lemma Bd.cm (hf : Bd f) (c : ℝ) : Bd (fun x => c*f x) := (Bd.const c).mul hf
lemma Bd.add (hf : Bd f) (hg : Bd g) : Bd (fun x => f x + g x) := by
  obtain ⟨M,hM⟩ := hf.bdd
  obtain ⟨N,hN⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, M+N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩
lemma Bd.sub (hf : Bd f) (hg : Bd g) : Bd (fun x => f x - g x) := by
  obtain ⟨M,hM⟩ := hf.bdd
  obtain ⟨N,hN⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, M+N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩
lemma Bd.ab (hf : Bd f) : Bd (fun x => |f x|) := by
  obtain ⟨M,hM⟩ := hf.bdd
  exact ⟨hf.meas.abs, M, fun x => by simpa using hM x⟩
lemma Bd.sum {ι : Type} [Fintype ι] {F : ι → X → ℝ} (h : ∀ i, Bd (F i)) :
    Bd (fun x => ∑ i, F i x) := by
  choose M hM using fun i => (h i).bdd
  exact ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).meas), ∑ i, M i,
    fun x => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hM i x)⟩
lemma Bd.pull {Z : Type} [MeasurableSpace Z] {u : Z → X} (hf : Bd f) (hu : Measurable u) :
    Bd (fun x => f (u x)) := by
  obtain ⟨M,hM⟩ := hf.bdd
  exact ⟨hf.meas.comp hu,M,fun _ => hM _⟩

variable {A : Type} [MeasurableSpace A] {m : ℕ} (μ : Fin m → Measure A)
  [∀ j, IsProbabilityMeasure (μ j)] {F G : Vec m A → ℝ} {e : A}

def flag (e y : A) : ℝ := if y=e then 0 else 1
def mark (e : A) (j : Fin m) (x : Vec m A) := flag e (x j)
def occ (e : A) (j : Fin m) := ∫ y, flag e y ∂μ j
def up (e : A) (F : Vec m A → ℝ) (j : Fin m) := av μ j (fun x => mark e j x * F x)
def dn (e : A) (F : Vec m A → ℝ) (j : Fin m) (x : Vec m A) := mark e j x * av μ j F x
def W (u : Fin m → ℝ) (D : ℝ) (f : Fin m → Vec m A → ℝ) (x : Vec m A) :=
  ∑ j, (u j / D) * f j x

lemma flag_bd (he : MeasurableSet ({e} : Set A)) : Bd (flag e) := by
  refine ⟨Measurable.ite he measurable_const measurable_const, 1, ?_⟩
  intro x
  unfold flag
  split <;> simp

lemma mark_bd (he : MeasurableSet ({e} : Set A)) (j : Fin m) : Bd (mark e j) :=
  (flag_bd he).pull (measurable_pi_apply j)

lemma av_bd (hf : Bd F) (j : Fin m) : Bd (av μ j F) := by
  obtain ⟨M,hM⟩ := hf.bdd
  rw [Sp.ap μ j hf.meas]
  exact ⟨Sp.mp μ _ hf.meas,M,Sp.bp μ _ hM⟩

lemma up_bd (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (j : Fin m) : Bd (up μ e F j) :=
  av_bd μ ((mark_bd he j).mul hf) j
lemma dn_bd (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (j : Fin m) : Bd (dn μ e F j) :=
  (mark_bd he j).mul (av_bd μ hf j)

lemma W_bd (u : Fin m → ℝ) (D : ℝ) {f : Fin m → Vec m A → ℝ} (hf : ∀ j, Bd (f j)) :
    Bd (W u D f) := Bd.sum (F:=fun j x => u j/D * f j x) (fun j => (hf j).cm _)

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma occ_nn (e : A) (j : Fin m) : 0 ≤ occ μ e j :=
  integral_nonneg fun _ => by unfold flag; split <;> norm_num

lemma up_le (he : MeasurableSet ({e} : Set A)) (hf : ∀ x, |F x| ≤ 1)
    (j : Fin m) (x : Vec m A) : |up μ e F j x| ≤ occ μ e j := by
  unfold up av
  refine (abs_integral_le_integral_abs).trans ?_
  simp only [mark,Function.update_self,abs_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    ((flag_bd he).it _) (ae_of_all _ fun y => ?_)
  unfold flag
  by_cases h : y=e <;> simp [h,hf]

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma W_eq (e : A) (u : Fin m → ℝ) (D : ℝ) (F : Vec m A → ℝ) :
    W u D (up μ e F) = born μ u D e F := by
  funext x
  simp only [W, born, up, mark, flag, ite_mul,zero_mul,one_mul,sum_div,div_mul_eq_mul_div]

lemma dual (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (hg : Bd G) (j : Fin m) :
    (∫ x, dn μ e F j x * G x ∂Measure.pi μ) =
      ∫ x, F x * up μ e G j x ∂Measure.pi μ := by
  have h := (mark_bd he j).mul hg
  obtain ⟨_,hM⟩ := hf.bdd
  obtain ⟨_,hN⟩ := h.bdd
  unfold up dn
  rw [av_dual μ j hf.meas h.meas hM hN]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

lemma commute (he : MeasurableSet ({e} : Set A)) (hf : Bd F) {i j : Fin m} (hi : i ≠ j) :
    up μ e (dn μ e F j) i = dn μ e (up μ e F i) j := by
  have hm : ∀ (g : Vec m A → ℝ) (a b : Fin m), a ≠ b →
      av μ a (fun x => mark e b x * g x) = fun x => mark e b x * av μ a g x := by
    intro g a b hab
    funext x
    simp only [av,mark,Function.update_of_ne hab.symm,integral_const_mul]
  have h := (mark_bd he i).mul hf
  obtain ⟨_,hM⟩ := h.bdd
  unfold up dn
  rw [show (fun x => mark e i x * (mark e j x * av μ j F x)) =
      (fun x => mark e j x * (mark e i x * av μ j F x)) from funext fun _ => mul_left_comm ..,
    hm _ i j hi,← hm _ j i hi.symm, av_comm μ i j h.meas hM]
end HC10.Adj
end
