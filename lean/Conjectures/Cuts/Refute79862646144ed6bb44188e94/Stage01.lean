import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Basic.Real.Sign

section ArchiveObservations
section PartObserve

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
namespace PeresOne.Observation

abbrev Duo (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

variable {n : ℕ} {C : Set ℂ} {r : ℝ}

def closeTo (r : ℝ) (C : Set ℂ) (z : Fin n → ℂ) :=
  ∀ x ∈ C, ∃ i, dist x (z i) < r

def openCover (K : Set (Set ℂ)) (r : ℝ) (n : ℕ) :=
  {z : Duo n | ∃ C ∈ K, closeTo r C z.1 ∧ closeTo r C z.2}

theorem closeTo_open (hC : IsCompact C) (r : ℝ) (n : ℕ) :
    IsOpen {z : Fin n → ℂ | closeTo r C z} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let F := {p : (Fin n → ℂ) × C | ∀ i, r ≤ dist (p.2 : ℂ) (p.1 i)}
  have hF : IsClosed F := by
    unfold F
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have he : {z : Fin n → ℂ | closeTo r C z}ᶜ = Prod.fst '' F := by
    ext z
    constructor
    · intro hz
      change ¬ (∀ x ∈ C, ∃ i, dist x (z i) < r) at hz
      push Not at hz
      obtain ⟨x,hx,h⟩ := hz
      exact ⟨(z,⟨x,hx⟩),h,rfl⟩
    · rintro ⟨⟨z,⟨x,hx⟩⟩,h,rfl⟩ hz
      obtain ⟨i,hi⟩ := hz x hx
      exact (h i).not_gt hi
  rw [←isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace F hF

variable {K : Set (Set ℂ)}

theorem isOpen_openCover (hk : ∀ C ∈ K, IsCompact C) (r : ℝ) (n : ℕ) :
    IsOpen (openCover K r n) := by
  have he : openCover K r n =
      ⋃ C ∈ K, ({z : Fin n → ℂ | closeTo r C z} ×ˢ {z : Fin n → ℂ | closeTo r C z}) := by
    ext z
    simp only [openCover,mem_ofPred_eq,mem_iUnion,mem_prod,exists_prop]
  rw [he]
  exact isOpen_iUnion fun C => isOpen_iUnion fun hC =>
    (closeTo_open (hk C hC) r n).prod (closeTo_open (hk C hC) r n)

variable {T : Type*} [TopologicalSpace T] (d : ℕ → T) (hd : DenseRange d)

def record (f : T → ℂ) (n : ℕ) := fun i : Fin n => f (d i.val)

include hd in
theorem finite_record (hC : IsCompact C) (hr : 0 < r) {f : T → ℂ} (hf : Continuous f)
    (h : C ⊆ range f) :
    ∃ N, ∀ n ≥ N, closeTo r C (record d f n) := by
  have hc : C ⊆ ⋃ i : ℕ, ball (f (d i)) r := by
    intro x hx
    obtain ⟨t,rfl⟩ := h hx
    have ho : IsOpen {u | dist (f t) (f u) < r} :=
      isOpen_lt (continuous_const.dist hf) continuous_const
    obtain ⟨i,hi⟩ := hd.exists_mem_open ho ⟨t,by simpa using hr⟩
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun i => ball (f (d i)) r)
    (fun _ => isOpen_ball) hc
  obtain ⟨N,hN⟩ := s.exists_nat_subset_range
  refine ⟨N,?_⟩
  intro n hn x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,(Finset.mem_range.mp (hN hi)).trans_le hn⟩,hx'⟩

variable {Ω : Type*} (f g : Ω → T → ℂ) (K : Set (Set ℂ))

def both := {ω | ∃ C ∈ K, C ⊆ range (f ω) ∧ C ⊆ range (g ω)}

def recordings (n : ℕ) (ω : Ω) : Duo n :=
  (record d (f ω) n,record d (g ω) n)

def observed (r : ℝ) (n : ℕ) : Set Ω :=
  recordings d f g n ⁻¹' openCover K r n

omit [TopologicalSpace T] in
theorem observed_mono (r : ℝ) : Monotone (observed d f g K r) := by
  intro n m h ω hω
  obtain ⟨C,hC,hf,hg⟩ := hω
  refine ⟨C,hC,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hf x hx
    exact ⟨Fin.castLE h i,hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hg x hx
    exact ⟨Fin.castLE h i,hi⟩

include hd in
theorem covered_by_observations (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω)) :
    both f g K ⊆ ⋃ n, observed d f g K r n := by
  rintro ω ⟨C,hC,h₁,h₂⟩
  obtain ⟨N,hN⟩ := finite_record d hd (hk C hC) hr (hf ω) h₁
  obtain ⟨M,hM⟩ := finite_record d hd (hk C hC) hr (hg ω) h₂
  exact mem_iUnion.mpr ⟨max N M,C,hC,hN _ (le_max_left _ _),hM _ (le_max_right _ _)⟩

end PeresOne.Observation
end
end PartObserve

section PartFiniteObs

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace PeresOne.Observation

variable {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    (d : ℕ → T) (hd : DenseRange d) (f g : Ω → T → ℂ) (K : Set (Set ℂ))
    (P : ProbabilityMeasure Ω) {p r : ℝ}

include hd in
theorem large_record (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hp : p < (P : Measure Ω).real (both f g K)) :
    ∃ n : ℕ, p < (P : Measure Ω).real (observed d f g K r n) := by
  let μ : Measure Ω := P
  have hm := observed_mono d f g K r
  have he := covered_by_observations d hd f g K hk hr hf hg
  have ht : Tendsto (fun n => μ.real (observed d f g K r n)) atTop
      (𝓝 (μ.real (⋃ n, observed d f g K r n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hm)
  exact (ht.eventually_const_lt (hp.trans_le (measureReal_mono he))).exists

variable (Q : (n : ℕ) → ℕ → ProbabilityMeasure (Duo n))

include hd in
theorem finite_dimensional_lower (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hm : ∀ n, Measurable (recordings d f g n))
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hq : ∀ n, Tendsto (Q n) atTop (𝓝 (P.map (recordings d f g n)))) :
    ∃ n : ℕ, ∀ᶠ i in atTop, p < (Q n i : Measure (Duo n)).real (openCover K r n) := by
  obtain ⟨n,hn⟩ := large_record d hd f g K P hk hr hf hg hp
  have ho := isOpen_openCover hk r n
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hq n) ho
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hm n) ho.measurableSet] at hu
  have hb := (ENNReal.ofReal_lt_iff_lt_toReal hp0 (measure_ne_top (P : Measure Ω) _)).mpr hn
  exact ⟨n,(eventually_lt_of_lt_liminf (hb.trans_le hu)).mono fun i hi =>
    (ENNReal.ofReal_lt_iff_lt_toReal hp0 (measure_ne_top _ _)).mp hi⟩

omit [TopologicalSpace T] in
theorem recordings_measurable (hf : ∀ t, Measurable (fun ω => f ω t))
    (hg : ∀ t, Measurable (fun ω => g ω t)) (n : ℕ) :
    Measurable (recordings d f g n) := by
  unfold recordings record
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => hf (d i.val)
  · exact Measurable.of_eval fun i => hg (d i.val)

end PeresOne.Observation
end
end PartFiniteObs
end ArchiveObservations

section ArchiveFinite
section PartContainment

noncomputable section
open Finset
namespace PeresOne
variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev Mass (E : Type*) := Finset E → ℝ

def below (f : Mass E) (A : Finset E) : ℝ := ∑ S ∈ A.powerset, f S

omit [Fintype E] in
theorem below_injective {f g : Mass E} (h : ∀ A, below f A = below g A) : f = g := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl A)
    have hi : ∑ S ∈ A.powerset.erase A, f S = ∑ S ∈ A.powerset.erase A, g S := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hne, hs⟩ := mem_erase.mp hS
      exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)
    have hh := h A
    unfold below at hh
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ g ha, hi] at hh
    exact add_left_cancel hh

theorem below_eq (f : Mass E) (A : Finset E) :
    below f A = ∑ S : Finset E, if S ⊆ A then f S else 0 := by
  rw [← sum_filter]
  have he : univ.filter (fun S : Finset E => S ⊆ A) = A.powerset := by
    ext; simp
  rw [he]; rfl

@[simp] theorem below_univ (f : Mass E) : below f univ = ∑ S, f S := by
  simp [below_eq]

def joined (f g : Mass E) (U : Finset E) :=
  ∑ S : Finset E, ∑ T : Finset E, if S ∪ T = U then f S * g T else 0

theorem joined_test (f g w : Mass E) :
    ∑ U, joined f g U * w U = ∑ S, ∑ T, f S * g T * w (S ∪ T) := by
  simp only [joined, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T _
  simp [ite_mul]

theorem joined_below (f g : Mass E) (A : Finset E) :
    below (joined f g) A = below f A * below g A := by
  have he := joined_test f g (fun S => if S ⊆ A then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [below_eq, he, below_eq, below_eq, sum_mul]
  refine sum_congr rfl ?_
  intro S _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro T _
  by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;>
    simp [union_subset_iff, hs, ht]

def Precedes (f g : Mass E) : Prop :=
  ∀ w : Mass E, Monotone w → ∑ S, f S * w S ≤ ∑ S, g S * w S

omit [DecidableEq E] in
theorem Precedes.trans {f g h : Mass E} (a : Precedes f g) (b : Precedes g h) :
    Precedes f h := fun w hw => (a w hw).trans (b w hw)

theorem precedes_of_factor {f g r : Mass E} (hf : ∀ S, 0 ≤ f S)
    (hr : ∀ S, 0 ≤ r S) (hone : below r univ = 1)
    (hfac : ∀ A, below g A = below f A * below r A) : Precedes f g := by
  have he : g = joined f r := below_injective fun A => by rw [hfac, joined_below]
  rw [below_univ] at hone
  intro w hw
  rw [he, joined_test]
  apply sum_le_sum
  intro S _
  calc
    f S * w S = ∑ T, f S * r T * w S := by rw [← sum_mul, ← mul_sum, hone, mul_one]
    _ ≤ ∑ T, f S * r T * w (S ∪ T) := by
      refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hw ?_) (mul_nonneg (hf S) (hr T))
      exact subset_union_left

omit [DecidableEq E] in
theorem Precedes.pair {f g u v : Mass E} (a : Precedes f g) (b : Precedes u v)
    (hf : ∀ S, 0 ≤ f S) (hv : ∀ S, 0 ≤ v S)
    (w : Finset E → Finset E → ℝ)
    (h₁ : ∀ T, Monotone fun S => w S T) (h₂ : ∀ S, Monotone (w S)) :
    ∑ S, f S * (∑ T, u T * w S T) ≤ ∑ S, g S * (∑ T, v T * w S T) := by
  refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (b (w S) (h₂ S)) (hf S)) (a _ ?_)
  intro S S' hSS
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h₁ T hSS) (hv T)

omit [DecidableEq E] in
theorem Precedes.indicator {f g : Mass E} (a : Precedes f g)
    (event : Finset E → Prop) [DecidablePred event]
    (h : ∀ S T, S ⊆ T → event S → event T) :
    (∑ S, if event S then f S else 0) ≤ ∑ S, if event S then g S else 0 := by
  have hm : Monotone (fun S => if event S then (1 : ℝ) else 0) := by
    intro S T hst
    by_cases hs : event S
    · simp [hs, h S T hst hs]
    · simp [hs]; split <;> norm_num
  simpa [mul_ite] using a _ hm

end PeresOne
end
end PartContainment

section PartSpins

noncomputable section
open Finset
namespace PeresOne
variable {E V : Type*} [Fintype E] [DecidableEq E]

def chooseMass (a b : E → ℝ) (S : Finset E) : ℝ :=
  (∏ i ∈ S, a i) * ∏ i ∈ univ \ S, b i

theorem choose_below (a b : E → ℝ) (A : Finset E) :
    below (chooseMass a b) A =
    (∏ i ∈ A, (a i + b i)) * ∏ i ∈ univ \ A, b i := by
  rw [prod_add, sum_mul]
  refine sum_congr rfl ?_
  intro S hS
  have hs : S ⊆ A := mem_powerset.mp hS
  have he : (A \ S) ∪ (univ \ A) = univ \ S := by
    ext i
    by_cases h : i ∈ S
    · simp [h, hs h]
    · by_cases h' : i ∈ A <;> simp [h,h']
  have hd : Disjoint (A \ S) (univ \ A) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
  unfold chooseMass
  rw [mul_assoc, ← prod_union hd, he]

structure Edges (E V : Type*) where
  left : E → Option V
  right : E → Option V

abbrev Signs (V : Type*) := V → Bool

def spin (σ : Signs V) : Option V → ℝ
  | none => 1
  | some i => if σ i then -1 else 1

def character (G : Edges E V) (i : E) (σ : Signs V) :=
  spin σ (G.left i) * spin σ (G.right i)

theorem spin_pm (σ : Signs V) (i : Option V) : spin σ i = 1 ∨ spin σ i = -1 := by
  cases i with
  | none => exact Or.inl rfl
  | some i => cases h : σ i <;> simp [spin,h]

omit [Fintype E] [DecidableEq E] in
theorem character_pm (G : Edges E V) (i : E) (σ : Signs V) :
    character G i σ = 1 ∨ character G i σ = -1 := by
  unfold character
  rcases spin_pm σ (G.left i) with h|h <;>
    rcases spin_pm σ (G.right i) with g|g <;> simp [h,g]

def flipBy (σ : Signs V) : Equiv (Signs V) (Signs V) where
  toFun τ i := Bool.xor (σ i) (τ i)
  invFun τ i := Bool.xor (σ i) (τ i)
  left_inv τ := by funext i; change Bool.xor (σ i) (Bool.xor (σ i) (τ i)) = τ i
                   cases σ i <;> cases τ i <;> rfl
  right_inv τ := by funext i; change Bool.xor (σ i) (Bool.xor (σ i) (τ i)) = τ i
                    cases σ i <;> cases τ i <;> rfl

theorem spin_flip (σ τ : Signs V) (i : Option V) :
    spin (flipBy σ τ) i = spin σ i * spin τ i := by
  cases i with
  | none => simp [spin]
  | some i =>
    change (if Bool.xor (σ i) (τ i) then (-1:ℝ) else 1) = _
    simp only [spin]
    cases σ i <;> cases τ i <;> norm_num

omit [Fintype E] [DecidableEq E] in
theorem char_flip (G : Edges E V) (σ τ : Signs V) (i : E) :
    character G i (flipBy σ τ) = character G i σ * character G i τ := by
  simp only [character,spin_flip]
  ring

variable [Fintype V] [DecidableEq V]

omit [Fintype E] [DecidableEq E] in
theorem sign_sum_nonneg (G : Edges E V) (S : Finset E) :
    0 ≤ ∑ σ : Signs V, ∏ i ∈ S, character G i σ := by
  let w := fun σ : Signs V => ∏ i ∈ S, character G i σ
  change 0 ≤ ∑ σ, w σ
  by_cases h : ∀ σ, w σ = 1
  · exact sum_nonneg fun σ _ => by rw [h]; exact zero_le_one
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  have hfix : w σ * (∑ τ, w τ) = ∑ τ, w τ := by
    rw [mul_sum]
    apply Fintype.sum_equiv (flipBy σ)
    intro τ
    simp only [w,char_flip,prod_mul_distrib]
  have hz := sub_eq_zero.mpr hfix
  rw [← sub_one_mul] at hz
  exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hσ)).symm

def hi (x : ℝ) := (Real.exp x - Real.exp (-x)) / 2
def lo (x : ℝ) := (Real.exp x + Real.exp (-x)) / 2 - 1

theorem hi_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ hi x := by
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

theorem lo_nonneg (x : ℝ) : 0 ≤ lo x := by
  have h := Real.add_one_le_exp x
  have g := Real.add_one_le_exp (-x)
  unfold lo
  linarith

def boltz (G : Edges E V) (t : E → ℝ) (σ : Signs V) (i : E) :=
  Real.exp (t i * character G i σ)

omit [Fintype V] [DecidableEq V] in
omit [Fintype E] [DecidableEq E] in
theorem boltz_eq (G : Edges E V) (t : E → ℝ) (σ : Signs V) (i : E) :
    boltz G t σ i - 1 = hi (t i) * character G i σ + lo (t i) := by
  unfold boltz hi lo
  rcases character_pm G i σ with h|h <;> rw [h] <;> simp only [mul_one,mul_neg_one] <;> ring

def current (G : Edges E V) (t : E → ℝ) (S : Finset E) :=
  ∑ σ : Signs V, ∏ i ∈ S, (boltz G t σ i - 1)

omit [Fintype E] in
theorem current_nonneg (G : Edges E V) {t : E → ℝ} (ht : ∀ i, 0 ≤ t i) (S : Finset E) :
    0 ≤ current G t S := by
  simp only [current, boltz_eq, prod_add, prod_mul_distrib]
  rw [sum_comm]
  refine sum_nonneg ?_
  intro A _
  rw [← sum_mul, ← mul_sum]
  exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hi_nonneg (ht i))
    (sign_sum_nonneg G A)) (prod_nonneg fun i _ => lo_nonneg _)

def part (G : Edges E V) (t : E → ℝ) (A : Finset E) :=
  ∑ σ : Signs V, ∏ i ∈ A, boltz G t σ i

omit [Fintype E] [DecidableEq E] in
theorem below_current (G : Edges E V) (t : E → ℝ) (A : Finset E) :
    below (current G t) A = part G t A := by
  unfold below current part
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => by rw [← prod_add_one]; simp

def noEdge (t : E → ℝ) (i : E) := Real.exp (-(t i))
def dust (t : E → ℝ) : Mass E := chooseMass (fun i => 1 - noEdge t i) (noEdge t)

theorem below_dust (t : E → ℝ) (A : Finset E) :
    below (dust t) A = ∏ i ∈ univ \ A, noEdge t i := by
  simp [dust,choose_below]

theorem dust_nonneg {t : E → ℝ} (ht : ∀ i, 0 ≤ t i) (A : Finset E) :
    0 ≤ dust t A := by
  refine mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr ?_)
    (prod_nonneg fun i _ => (Real.exp_pos _).le)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht i))

def openWeight (G : Edges E V) (t : E → ℝ) (σ : Signs V) :=
  chooseMass (fun i => boltz G t σ i - noEdge t i) (noEdge t)

def opened (G : Edges E V) (t : E → ℝ) (S : Finset E) :=
  ∑ σ : Signs V, openWeight G t σ S

theorem below_opened (G : Edges E V) (t : E → ℝ) (A : Finset E) :
    below (opened G t) A = part G t A * ∏ i ∈ univ \ A, noEdge t i := by
  unfold below opened
  rw [sum_comm]
  unfold part
  rw [sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  change below (openWeight G t σ) A = _
  simp [openWeight, choose_below]

theorem current_precedes_opened (G : Edges E V) {t : E → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Precedes (current G t) (opened G t) := by
  exact precedes_of_factor (current_nonneg G ht) (dust_nonneg ht)
    (by rw [below_dust]; simp) fun A => by rw [below_current, below_opened, below_dust]

omit [Fintype V] [DecidableEq V] in
theorem openWeight_nonneg (G : Edges E V) {t : E → ℝ} (ht : ∀ i, 0 ≤ t i)
    (σ : Signs V) (A : Finset E) : 0 ≤ openWeight G t σ A := by
  refine mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr ?_)
    (prod_nonneg fun i _ => (Real.exp_pos _).le)
  apply Real.exp_le_exp.mpr
  rcases character_pm G i σ with h|h <;> rw [h] <;> linarith [ht i]

theorem opened_nonneg (G : Edges E V) {t : E → ℝ} (ht : ∀ i, 0 ≤ t i) (A : Finset E) :
    0 ≤ opened G t A := sum_nonneg (fun σ _ => openWeight_nonneg G ht σ A)

omit [Fintype V] [DecidableEq V] in
theorem agrees_of_open (G : Edges E V) (t : E → ℝ) (σ : Signs V) (A : Finset E)
    (h : openWeight G t σ A ≠ 0) (i : E) (hi : i ∈ A) :
    spin σ (G.left i) = spin σ (G.right i) := by
  by_contra hn
  have he : character G i σ = -1 := by
    unfold character
    rcases spin_pm σ (G.left i) with h|h <;>
      rcases spin_pm σ (G.right i) with g|g <;> simp_all
  have hz : boltz G t σ i - noEdge t i = 0 := by simp [boltz, noEdge, he]
  apply h
  unfold openWeight chooseMass
  rw [prod_eq_zero hi hz, zero_mul]

end PeresOne
end
end PartSpins

section PartCloud

noncomputable section
open Finset
namespace PeresOne
variable {E : Type*} [Fintype E] [DecidableEq E]

def combineSupports (C : Finset (Finset E)) : Finset E := C.biUnion id

omit [Fintype E] in
theorem combine_le_iff (C : Finset (Finset E)) (A : Finset E) :
    combineSupports C ⊆ A ↔ C ⊆ A.powerset := by
  constructor
  · intro h S hs
    apply mem_powerset.mpr
    exact fun i hi => h (mem_biUnion.mpr ⟨S, hs, hi⟩)
  · intro h i hi
    obtain ⟨S,hS,hi⟩ := mem_biUnion.mp hi
    exact mem_powerset.mp (h hS) hi

def cloud (r : Mass E) (S : Finset E) : ℝ :=
  ∑ C : Finset (Finset E), if combineSupports C = S then dust r C else 0

theorem cloud_nonneg {r : Mass E} (hr : ∀ S, 0 ≤ r S) (S : Finset E) :
    0 ≤ cloud r S := by
  exact sum_nonneg fun C _ => ite_nonneg (dust_nonneg hr C) le_rfl

theorem below_cloud (r : Mass E) (A : Finset E) :
    below (cloud r) A = Real.exp (below r A - below r univ) := by
  have he : below (cloud r) A = below (dust r) A.powerset := by
    rw [below_eq (dust r)]
    unfold below cloud
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    simp [combine_le_iff]
  rw [he, below_dust]
  simp only [noEdge, ← Real.exp_sum, sum_neg_distrib]
  congr 1
  rw [below_univ]
  unfold below
  linarith [Finset.sum_sdiff (f := r) (subset_univ A.powerset)]

@[simp] theorem cloud_total (r : Mass E) : below (cloud r) univ = 1 := by
  rw [below_cloud,sub_self,Real.exp_zero]

theorem cloud_add (r s : Mass E) : cloud (r+s) = joined (cloud r) (cloud s) := by
  apply below_injective
  intro A
  rw [joined_below, below_cloud, below_cloud, below_cloud, ← Real.exp_add]
  simp only [below, Pi.add_apply, sum_add_distrib]
  congr 1
  ring

theorem cloud_mono {r s : Mass E} (hr : ∀ S, 0 ≤ r S) (hrs : ∀ S, r S ≤ s S) :
    Precedes (cloud r) (cloud s) := by
  have ht : ∀ S, 0 ≤ (s-r) S := fun S => sub_nonneg.mpr (hrs S)
  refine precedes_of_factor (cloud_nonneg hr) (cloud_nonneg ht) (cloud_total _) ?_
  intro A
  have hh : s = r + (s - r) := by rw [add_comm, sub_add_cancel]
  exact (congrArg (fun f => below f A) (show cloud s = joined (cloud r) (cloud (s-r))
    from by rw [← cloud_add, ← hh])).trans (joined_below _ _ _)

def normalized (p : Mass E) : Mass E := fun S => p S / below p univ

omit [DecidableEq E] in
theorem below_normalized (p : Mass E) (A : Finset E) :
    below (normalized p) A = below p A / below p univ := by
  simp only [normalized, below, sum_div]

omit [DecidableEq E] in
theorem normalized_nonneg {p : Mass E} (hp : ∀ S, 0 ≤ p S) (S : Finset E) :
    0 ≤ normalized p S := div_nonneg (hp S) (sum_nonneg fun T _ => hp T)

theorem walk_precedes_current {r p q : Mass E} (hr : ∀ S, 0 ≤ r S)
    (hp : ∀ S, 0 ≤ p S) (hp' : 0 < below p univ)
    (h : ∀ A, below q A = Real.exp (below r A) * below p A) :
    Precedes (cloud r) (normalized q) := by
  refine precedes_of_factor (cloud_nonneg hr) (normalized_nonneg hp) ?_ ?_
  · rw [below_normalized,div_self hp'.ne']
  · intro A
    rw [below_normalized, below_normalized, below_cloud, h, h, Real.exp_sub, div_mul_div_comm]

omit [DecidableEq E] in
theorem Precedes.normalize {p q : Mass E} (h : Precedes p q)
    (hp : 0 < below p univ) (he : below q univ = below p univ) :
    Precedes (normalized p) (normalized q) := by
  intro w hw
  simp only [normalized, he, div_mul_eq_mul_div, ← sum_div]
  exact div_le_div_of_nonneg_right (h w hw) hp.le

end PeresOne
end
end PartCloud

section PartMixed

noncomputable section
open MeasureTheory Finset
namespace PeresOne
variable {E V X : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [MeasurableSpace X] {μ : Measure X}

def mix (μ : Measure X) (w : X → ℝ) (p : X → Mass E) (S : Finset E) :=
  ∫ x, w x * p x S ∂μ

omit [Fintype E] [DecidableEq E] in
theorem mix_nonneg {w : X → ℝ} {p : X → Mass E}
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x S, 0 ≤ p x S) (S : Finset E) :
    0 ≤ mix μ w p S := integral_nonneg fun x => mul_nonneg (hw x) (hp x S)

def Admissible (μ : Measure X) (w : X → ℝ) (p : X → Mass E) : Prop :=
  ∀ S, Integrable (fun x => w x * p x S) μ

variable {w : X → ℝ} {p q : X → Mass E}

omit [Fintype E] [DecidableEq E] in
theorem mix_below (hp : Admissible μ w p) (A : Finset E) :
    below (mix μ w p) A = ∫ x, w x * below (p x) A ∂μ := by
  simp only [mix,below,mul_sum]
  exact (integral_finsetSum _ fun i _ => hp i).symm

omit [DecidableEq E] in
theorem mix_test (hp : Admissible μ w p) (f : Mass E) :
    ∑ S, mix μ w p S * f S = ∫ x, ∑ S, w x * p x S * f S ∂μ := by
  rw [integral_finsetSum _ (fun S _ => (hp S).mul_const (f S))]
  simp only [integral_mul_const, mix]

omit [DecidableEq E] in
theorem mix_precedes (hw : ∀ x, 0 ≤ w x) (hp : Admissible μ w p)
    (hq : Admissible μ w q) (h : ∀ x, Precedes (p x) (q x)) :
    Precedes (mix μ w p) (mix μ w q) := by
  intro f hf
  rw [mix_test hp, mix_test hq]
  refine integral_mono (integrable_finsetSum _ (fun S _ => (hp S).mul_const (f S)))
    (integrable_finsetSum _ (fun S _ => (hq S).mul_const (f S))) ?_
  intro x
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h x f hf) (hw x)

theorem admissible_of_total [TopologicalSpace X] [OpensMeasurableSpace X]
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x S, 0 ≤ p x S)
    (hc : ∀ S, Continuous fun x => w x * p x S)
    (hi : Integrable (fun x => w x * below (p x) univ) μ) : Admissible μ w p := by
  intro S
  refine hi.mono' (hc S).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw x) (hp x S)), below_univ]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun T _ => hp x T) (mem_univ S)) (hw x)

def partition (μ : Measure X) (w : X → ℝ) (G : Edges E V) (t : X → E → ℝ)
    (A : Finset E) := ∫ x, w x * part G (t x) A ∂μ

variable {G : Edges E V} {t : X → E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem current_total (h : Admissible μ w (fun x => current G (t x))) (A : Finset E) :
    below (mix μ w fun x => current G (t x)) A = partition μ w G t A := by
  rw [mix_below h]
  simp only [below_current, partition]

theorem opened_total (h : Admissible μ w (fun x => opened G (t x))) :
    below (mix μ w fun x => opened G (t x)) univ = partition μ w G t univ := by
  rw [mix_below h]
  simp_rw [below_opened]
  simp [partition]

section
variable [TopologicalSpace X] [OpensMeasurableSpace X]

theorem current_ok (hw : ∀ x, 0 ≤ w x) (ht : ∀ x i, 0 ≤ t x i)
    (cw : Continuous w) (ct : ∀ i, Continuous fun x => t x i)
    (hint : Integrable (fun x => w x * part G (t x) univ) μ) :
    Admissible μ w (fun x => current G (t x)) := by
  apply admissible_of_total hw (fun x => current_nonneg G (ht x))
  · intro S
    unfold current boltz
    fun_prop
  · simpa only [below_current] using hint

theorem opened_ok (hw : ∀ x, 0 ≤ w x) (ht : ∀ x i, 0 ≤ t x i)
    (cw : Continuous w) (ct : ∀ i, Continuous fun x => t x i)
    (hint : Integrable (fun x => w x * part G (t x) univ) μ) :
    Admissible μ w (fun x => opened G (t x)) := by
  apply admissible_of_total hw (fun x => opened_nonneg G (ht x))
  · intro S
    unfold opened openWeight chooseMass boltz noEdge
    fun_prop
  · simp_rw [below_opened]
    simpa using hint
end

theorem integrated_comparison {t₀ : X → E → ℝ} {r : Mass E}
    (hw : ∀ x, 0 ≤ w x) (ht₀ : ∀ x i, 0 ≤ t₀ x i) (ht : ∀ x i, 0 ≤ t x i)
    (h₀ : Admissible μ w (fun x => current G (t₀ x)))
    (h₁ : Admissible μ w (fun x => current G (t x)))
    (h₂ : Admissible μ w (fun x => opened G (t x)))
    (hp : 0 < partition μ w G t₀ univ)
    (hr : ∀ S, 0 ≤ r S)
    (hshift : ∀ A, partition μ w G t A = Real.exp (below r A) * partition μ w G t₀ A) :
    Precedes (cloud r) (normalized (mix μ w fun x => opened G (t x))) := by
  have hraw := mix_precedes hw h₁ h₂ (fun x => current_precedes_opened G (ht x))
  refine Precedes.trans ?_ (hraw.normalize ?_ ?_)
  · refine walk_precedes_current hr (mix_nonneg hw (fun x => current_nonneg G (ht₀ x)))
      ((current_total h₀ univ).symm ▸ hp) ?_
    intro A
    rw [current_total h₁, current_total h₀, hshift]
  · rw [current_total h₁, hshift]
    exact mul_pos (Real.exp_pos _) hp
  · rw [opened_total h₂, current_total h₁]

end PeresOne
end
end PartMixed

section PartNetwork

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne
structure Network (I V : Type*) where
  u : I → V
  v : I → V
  c : I → ℝ
  nonneg : ∀ i, 0 ≤ c i

namespace Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (G : Network I V)

abbrev Masks (I V : Type*) := Finset (Sum I V)

def graph : Edges (Sum I V) V where
  left := Sum.elim (some ∘ G.u) some
  right := Sum.elim (some ∘ G.v) (fun _ => none)

def link (A : Masks I V) (i : I) := if Sum.inl i ∈ A then G.c i else 0

def src (b : V → ℝ) (A : Masks I V) (x : V) := if Sum.inr x ∈ A then b x else 0

def step (A : Masks I V) (m : V → ℝ) (x : V) : ℝ :=
  ∑ i, G.link A i * ((if G.u i = x then m (G.v i) else 0) +
    (if G.v i = x then m (G.u i) else 0))

def Safe (θ : ℝ) : Prop :=
  θ < 1 ∧ ∀ x, G.step univ (fun _ => 1) x ≤ θ

def pair (x y : V → ℝ) := ∑ j, x j * y j

def energy (A : Masks I V) (x : V → ℝ) :=
  -(pair x x) / 2 + ∑ i, G.link A i * (x (G.u i) * x (G.v i))

def Solves (b : V → ℝ) (A : Masks I V) (m : V → ℝ) :=
  ∀ x, m x = src b A x + G.step A m x

theorem link_bounds (A : Masks I V) (i : I) :
    0 ≤ G.link A i ∧ G.link A i ≤ G.link univ i := by
  by_cases h : Sum.inl i ∈ A <;> simp [link,h,G.nonneg]

theorem pair_step (A : Masks I V) (x y : V → ℝ) :
    pair x (G.step A y) =
      ∑ i, G.link A i * (x (G.u i) * y (G.v i) + x (G.v i) * y (G.u i)) := by
  unfold pair step
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  ring

theorem pair_resolvent {b : V → ℝ} {A : Masks I V} {m : V → ℝ} (hm : G.Solves b A m)
    (x : V → ℝ) : pair x m = pair x (src b A) + pair x (G.step A m) := by
  unfold pair
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_add, ← hm j]

theorem energy_sub (A : Masks I V) (x m : V → ℝ) :
    G.energy A (x-m) = G.energy A x + G.energy A m + pair x m - pair x (G.step A m) := by
  have hs : pair (x-m) (x-m) = pair x x + pair m m - 2 * pair x m := by
    unfold pair
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
  have ht :
      (∑ i, G.link A i * ((x-m) (G.u i) * (x-m) (G.v i))) =
      (∑ i, G.link A i * (x (G.u i) * x (G.v i))) +
      (∑ i, G.link A i * (m (G.u i) * m (G.v i))) - pair x (G.step A m) := by
    rw [pair_step,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  unfold energy
  rw [hs,ht]
  ring

theorem shift {b : V → ℝ} {A : Masks I V} {m : V → ℝ} (hm : G.Solves b A m)
    (x : V → ℝ) :
    G.energy A x + pair x (src b A) = pair m (src b A) / 2 + G.energy A (x-m) := by
  have h0 : G.energy A (m-m) = 0 := by simp [energy,pair]
  rw [energy_sub] at h0 ⊢
  linarith only [h0,G.pair_resolvent hm x,G.pair_resolvent hm m]

theorem energy_bound {θ : ℝ} (h : G.Safe θ) (A : Masks I V) (x : V → ℝ) :
    G.energy A x ≤ ∑ j, (-((1-θ)/2)) * (x j)^2 := by
  let y : V → ℝ := fun k => (x k)^2
  have q1 : 2 * (∑ i, G.link A i * (x (G.u i) * x (G.v i))) ≤
      pair y (G.step univ (fun _ => 1)) := by
    rw [pair_step, mul_sum]
    apply sum_le_sum
    intro i _
    simp only [y,mul_one]
    calc
      _ ≤ G.link A i * (x (G.u i) ^ 2 + x (G.v i) ^ 2) := by
        rw [← mul_assoc, mul_comm (2:ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (x (G.u i) - x (G.v i))]) (G.link_bounds A i).1
      _ ≤ _ := mul_le_mul_of_nonneg_right (G.link_bounds A i).2 (by positivity)
  have q2 : pair y (G.step univ (fun _ => 1)) ≤ pair x x * θ := by
    unfold pair
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    simp only [y,sq]
    exact mul_le_mul_of_nonneg_left (h.2 j) (mul_self_nonneg _)
  have q3 : (∑ j, (-((1-θ)/2)) * (x j)^2) = (-((1-θ)/2)) * pair x x := by
    simp only [pair,sq,mul_sum]
  unfold energy
  rw [q3]
  linarith only [q1,q2]

theorem energy_integrable {θ : ℝ} (h : G.Safe θ) (A : Masks I V) :
    Integrable (fun x : V → ℝ => Real.exp (G.energy A x)) volume := by
  have h0 : 0 < (1-θ)/2 := half_pos (sub_pos.mpr h.1)
  have hint := Integrable.fintype_prod (μ := fun _ : V => volume)
    (f := fun _ : V => fun x : ℝ => Real.exp (-((1-θ)/2) * x^2))
    (fun _ => integrable_exp_neg_mul_sq h0)
  refine hint.mono' ?_ (Filter.Eventually.of_forall ?_)
  · apply Continuous.aestronglyMeasurable
    unfold energy pair
    fun_prop
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    exact Real.exp_le_exp.mpr (G.energy_bound h A x)

end Network
end PeresOne
end
end PartNetwork

section PartWalk

noncomputable section
open Finset Filter Topology
namespace PeresOne
section
variable {E : Type*} [Fintype E] [DecidableEq E]
def prefixEdge (e : E) (q : Mass E) : Mass E :=
  fun S => ∑ T, if insert e T = S then q T else 0

theorem prefix_below (e : E) (q : Mass E) (A : Finset E) :
    below (prefixEdge e q) A = if e ∈ A then below q A else 0 := by
  unfold below prefixEdge
  rw [sum_comm]
  by_cases h : e ∈ A
  · rw [ite_eq_left h]
    change _ = below q A
    rw [below_eq]
    refine sum_congr rfl fun T _ => ?_
    simp [insert_subset_iff,h]
  · simp [insert_subset_iff,h]

theorem prefix_mono (e : E) {p q : Mass E} (h : ∀ T, p T ≤ q T) (S : Finset E) :
    prefixEdge e p S ≤ prefixEdge e q S := by
  refine sum_le_sum fun T _ => ?_
  split
  · exact h T
  · exact le_rfl

theorem prefix_nonneg (e : E) {q : Mass E} (h : ∀ T, 0 ≤ q T) (S : Finset E) :
    0 ≤ prefixEdge e q S := sum_nonneg fun T _ => ite_nonneg (h T) le_rfl

theorem prefix_limit (e : E) {p : ℕ → Mass E} {q : Mass E}
    (h : ∀ T, Tendsto (fun n => p n T) atTop (𝓝 (q T))) (S : Finset E) :
    Tendsto (fun n => prefixEdge e (p n) S) atTop (𝓝 (prefixEdge e q S)) := by
  unfold prefixEdge
  refine tendsto_finsetSum _ fun T _ => ?_
  by_cases hT : insert e T = S
  · simp only [hT,ite_true]; exact h T
  · simp only [hT,ite_false]; exact tendsto_const_nhds
end

namespace Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

abbrev Weights (I V : Type*) := V → Mass (Sum I V)

def advance (q : Weights I V) : Weights I V := fun x S =>
  (if {Sum.inr x} = S then b x else 0) +
    ∑ i, G.c i * ((if G.u i = x then prefixEdge (Sum.inl i) (q (G.v i)) S else 0)
      + (if G.v i = x then prefixEdge (Sum.inl i) (q (G.u i)) S else 0))

def paths : ℕ → Weights I V
  | 0 => fun _ _ => 0
  | n+1 => G.advance b (paths n)

theorem advance_below (q : Weights I V) (x : V) (A : Masks I V) :
    below (G.advance b q x) A = src b A x + G.step A (fun y => below (q y) A) x := by
  unfold below advance
  rw [sum_add_distrib, sum_ite_eq, sum_comm]
  apply congrArg₂ (· + ·)
  · simp [src]
  unfold step
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_add_distrib]
  have hx (u v : V) :
      (∑ S ∈ A.powerset, if u = x then prefixEdge (Sum.inl i) (q v) S else 0)
        = if Sum.inl i ∈ A then (if u = x then below (q v) A else 0) else 0 := by
    by_cases h : u = x
    · simp only [h,ite_true]
      exact prefix_below _ _ _
    · simp [h]
  rw [hx, hx]
  by_cases ha : Sum.inl i ∈ A <;> simp [link,ha,below]

theorem advance_mono {p q : Weights I V} (h : p ≤ q) : G.advance b p ≤ G.advance b q := by
  intro x S
  unfold advance
  refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (G.nonneg i))
  apply add_le_add
  · split
    · exact prefix_mono _ (h _) _
    · exact le_rfl
  · split
    · exact prefix_mono _ (h _) _
    · exact le_rfl

theorem paths_mono (hb : ∀ x, 0 ≤ b x) : Monotone (G.paths b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro x S
    simp only [paths, advance, prefixEdge, ite_self, sum_const_zero,add_zero,mul_zero]
    exact ite_nonneg (hb x) le_rfl
  | succ n ih => exact G.advance_mono b ih

theorem paths_nonneg (hb : ∀ x, 0 ≤ b x) (n : ℕ) (x : V) (S : Masks I V) :
    0 ≤ G.paths b n x S := G.paths_mono b hb (Nat.zero_le n) x S

theorem paths_bound {θ : ℝ} (h : G.Safe θ) :
    ∃ M : ℝ, ∀ n x, below (G.paths b n x) univ ≤ M := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  let M := |B| / (1-θ)
  have hd := sub_pos.mpr h.1
  have hM : 0 ≤ M := div_nonneg (abs_nonneg B) hd.le
  have hM' : M * (1-θ) = |B| := div_mul_cancel₀ _ hd.ne'
  refine ⟨M,?_⟩
  intro n
  induction n with
  | zero => intro x; simpa [paths] using hM
  | succ n ih =>
    intro x
    rw [paths, advance_below]
    have hb : src b (univ : Masks I V) x ≤ |B| := by
      simpa [src] using (hB (Set.mem_range_self x)).trans (le_abs_self B)
    have hs : G.step univ (fun y => below (G.paths b n y) univ) x ≤
        G.step univ (fun _ => 1) x * M := by
      unfold step
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc, add_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (G.link_bounds _ _).1
      · by_cases hu : G.u i = x
        · simpa only [hu,ite_true,one_mul] using ih (G.v i)
        · simp [hu]
      · by_cases hv : G.v i = x
        · simpa only [hv,ite_true,one_mul] using ih (G.u i)
        · simp [hv]
    linarith only [hM',hb,hs,mul_le_mul_of_nonneg_right (h.2 x) hM]

def green : Weights I V := fun x S => ⨆ n, G.paths b n x S

theorem paths_tendsto {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (x : V) (S : Masks I V) :
    Tendsto (fun n => G.paths b n x S) atTop (𝓝 (G.green b x S)) := by
  obtain ⟨M,hM⟩ := G.paths_bound b h
  refine tendsto_atTop_ciSup (fun _ _ hi => G.paths_mono b hb hi x S) ⟨M,?_⟩
  rintro _ ⟨n,rfl⟩
  have ht := hM n x
  rw [below_univ] at ht
  exact (single_le_sum (fun T _ => G.paths_nonneg b hb n x T) (mem_univ S)).trans ht

theorem paths_le_green {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x)
    (n : ℕ) (x : V) (S : Masks I V) :
    G.paths b n x S ≤ G.green b x S := by
  apply ge_of_tendsto (G.paths_tendsto b h hb x S)
  exact (eventually_ge_atTop n).mono fun _ hi => G.paths_mono b hb hi x S

theorem green_eq {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) :
    G.green b = G.advance b (G.green b) := by
  funext x S
  have h' : Tendsto (fun n => G.paths b (n+1) x S) atTop (𝓝 (G.green b x S)) :=
    (G.paths_tendsto b h hb x S).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h'
  simp only [paths,advance]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
    tendsto_const_nhds.mul (Tendsto.add ?_ ?_))
  · by_cases hu : G.u i = x
    · simp only [hu,ite_true]; exact prefix_limit _ (G.paths_tendsto b h hb (G.v i)) S
    · simp only [hu,ite_false]; exact tendsto_const_nhds
  · by_cases hv : G.v i = x
    · simp only [hv,ite_true]; exact prefix_limit _ (G.paths_tendsto b h hb (G.u i)) S
    · simp only [hv,ite_false]; exact tendsto_const_nhds

def mean (A : Masks I V) : V → ℝ := fun x => below (G.green b x) A

theorem mean_solves {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (A : Masks I V) :
    G.Solves b A (G.mean b A) := by
  intro x
  change below (G.green b x) A = _
  conv_lhs => rw [G.green_eq b h hb]
  exact G.advance_below b (G.green b) x A

def closePaths (b : V → ℝ) (q : Weights I V) : Mass (Sum I V) :=
  fun S => (∑ x, prefixEdge (Sum.inr x) (q x) S * b x) / 2

def rates : Mass (Sum I V) := closePaths b (G.green b)

theorem rates_nonneg {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (S : Masks I V) :
    0 ≤ G.rates b S :=
  div_nonneg (sum_nonneg fun x _ => mul_nonneg
    (prefix_nonneg _ (fun T => G.paths_le_green b h hb 0 x T) S) (hb x)) (by norm_num)

theorem rates_below (A : Masks I V) :
    below (G.rates b) A = pair (G.mean b A) (src b A) / 2 := by
  unfold below rates closePaths
  rw [← sum_div, sum_comm]
  unfold pair
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  change below (prefixEdge (Sum.inr x) (G.green b x)) A * b x = _
  rw [prefix_below]
  by_cases hx : Sum.inr x ∈ A <;> simp [src,hx,mean]

end Network
end PeresOne
end
end PartWalk

section PartGaussian

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

def signed (σ : Signs V) (x : V → ℝ) (j : V) := spin σ (some j) * x j
def magnitudes (x : V → ℝ) (j : V) := |x j|
def signOf (x : V → ℝ) : Signs V := fun j => decide (x j < 0)
def weight (x : V → ℝ) := Real.exp (-(pair x x)/2)
def activity (x : V → ℝ) : Sum I V → ℝ
  | .inl i => G.c i * (|x (G.u i)| * |x (G.v i)|)
  | .inr j => b j * |x j|

def density (A : Masks I V) (x : V → ℝ) :=
  Real.exp (G.energy A x + pair x (src b A))

omit [Fintype V] [DecidableEq V] in
theorem signed_phase (x : V → ℝ) (σ : Signs V) :
    signed σ (magnitudes x) = signed (flipBy (signOf x) σ) x := by
  funext j
  simp only [signed,magnitudes,spin_flip]
  by_cases h : x j < 0
  · rw [abs_of_neg h]
    have hh : spin (signOf x) (some j) = -1 := by simp [signOf,spin,h]
    rw [hh]; ring1
  · rw [abs_of_nonneg (not_lt.mp h)]
    have hh : spin (signOf x) (some j) = 1 := by simp [signOf,spin,h]
    rw [hh]; ring1

omit [DecidableEq V] in
theorem signed_preserving (σ : Signs V) :
    MeasurePreserving (signed σ) volume volume := by
  apply measurePreserving_pi (fun _ : V => (volume : Measure ℝ)) (fun _ => volume)
    (f := fun j y => spin σ (some j) * y)
  intro j
  rcases spin_pm σ (some j) with h|h
  · simp only [h,one_mul]
    exact MeasurePreserving.id _
  · simp only [h,neg_one_mul]
    exact Measure.measurePreserving_neg _

omit [DecidableEq V] in
theorem signed_embedding (σ : Signs V) : MeasurableEmbedding (signed σ) := by
  have hi : Function.Involutive (signed σ) := by
    intro x
    funext j
    rcases spin_pm σ (some j) with h|h <;> simp [signed,h]
  exact (MeasurableEquiv.ofInvolutive _ hi (signed_preserving σ).measurable).measurableEmbedding

theorem full_spin_integral (f : (V → ℝ) → ℝ) (hf : Integrable f volume) :
    (∫ x, ∑ σ : Signs V, f (signed σ (magnitudes x))) =
      (Fintype.card (Signs V) : ℝ) * ∫ x, f x := by
  have he (x : V → ℝ) :
      (∑ σ : Signs V, f (signed σ (magnitudes x))) = ∑ σ : Signs V, f (signed σ x) :=
    Fintype.sum_equiv (flipBy (signOf x)) _ _ (fun σ => congrArg f (signed_phase x σ))
  have ht (σ : Signs V) : Integrable (fun x => f (signed σ x)) volume :=
    ((signed_preserving σ).integrable_comp hf.aestronglyMeasurable).mpr hf
  simp_rw [he]
  rw [integral_finsetSum _ (fun σ _ => ht σ)]
  simp_rw [fun σ => (signed_preserving σ).integral_comp (signed_embedding σ) f]
  simp

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem activity_nonneg (hb : ∀ x, 0 ≤ b x) (x : V → ℝ) (i : Sum I V) :
    0 ≤ G.activity b x i := by
  cases i with
  | inl i => exact mul_nonneg (G.nonneg i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  | inr j => exact mul_nonneg (hb j) (abs_nonneg _)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem activity_continuous (e : Sum I V) :
    Continuous fun x => G.activity b x e := by
  cases e <;> unfold activity <;> fun_prop

omit [DecidableEq V] in
theorem weight_continuous : Continuous (weight (V := V)) := by
  unfold weight pair
  fun_prop

theorem density_point (A : Masks I V) (x : V → ℝ) (σ : Signs V) :
    weight x * (∏ e ∈ A, boltz G.graph (G.activity b x) σ e) =
      G.density b A (signed σ (magnitudes x)) := by
  let y := signed σ (magnitudes x)
  have hy : pair y y = pair x x := by
    unfold pair
    apply sum_congr rfl
    intro j _
    rcases spin_pm σ (some j) with h|h <;>
      simp [y,signed,h,magnitudes,←sq]
  let F := fun e => G.activity b x e * character G.graph e σ
  have he : ∑ e ∈ A, F e =
      (∑ i, G.link A i * (y (G.u i) * y (G.v i))) + pair y (src b A) := by
    have eq : univ.filter (fun e => e ∈ A) = A := by ext; simp
    rw [← eq, sum_filter, Fintype.sum_sum_type,eq]
    unfold pair
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      by_cases h : Sum.inl i ∈ A <;> simp [h,F,activity,character,graph,link,y,signed,magnitudes]; ring1
    · apply sum_congr rfl
      intro j _
      by_cases h : Sum.inr j ∈ A <;> simp [h,F,activity,character,graph,src,y,signed,magnitudes,spin,mul_comm (b j)]
  change Real.exp (-(pair x x)/2) * (∏ e ∈ A, Real.exp (F e)) =
    Real.exp (G.energy A y + pair y (src b A))
  rw [← Real.exp_sum, ← Real.exp_add, he, energy, hy, add_assoc]

theorem density_sum (A : Masks I V) (x : V → ℝ) :
    weight x * part G.graph (G.activity b x) A =
      ∑ σ : Signs V, G.density b A (signed σ (magnitudes x)) := by
  unfold part
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => G.density_point b A x σ

theorem density_shift {A : Masks I V} {m : V → ℝ} (hm : G.Solves b A m) (x : V → ℝ) :
    G.density b A x = Real.exp (pair m (src b A) / 2) * Real.exp (G.energy A (x-m)) := by
  rw [density, G.shift hm, Real.exp_add]

theorem density_integrable {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (A : Masks I V) :
    Integrable (G.density b A) volume := by
  have H := G.mean_solves b h hb A
  have hz := (G.energy_integrable h A).comp_sub_right (G.mean b A)
  rw [show G.density b A = _ from funext (G.density_shift b H)]
  exact hz.const_mul _

theorem part_integrable {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (A : Masks I V) :
    Integrable (fun x => weight x * part G.graph (G.activity b x) A) volume := by
  have hf := G.density_integrable b h hb A
  have he (x : V → ℝ) :
      weight x * part G.graph (G.activity b x) A =
        ∑ σ : Signs V, G.density b A (signed σ x) := by
    rw [density_sum]
    exact Fintype.sum_equiv (flipBy (signOf x)) _ _
      (fun σ => congrArg _ (signed_phase x σ))
  simp_rw [he]
  exact integrable_finsetSum _ fun σ _ =>
    ((signed_preserving σ).integrable_comp hf.aestronglyMeasurable).mpr hf

theorem partition_density {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (A : Masks I V) :
    partition volume weight G.graph (G.activity b) A =
      (Fintype.card (Signs V) : ℝ) * ∫ x, G.density b A x := by
  unfold partition
  simp_rw [G.density_sum b]
  exact full_spin_integral _ (G.density_integrable b h hb A)

theorem deletion {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) (A : Masks I V) :
    partition volume weight G.graph (G.activity b) A =
    Real.exp (below (G.rates b) A) * partition volume weight G.graph (G.activity 0) A := by
  have h0 (x : V → ℝ) : G.density 0 A x = Real.exp (G.energy A x) := by
    simp [density,src,pair]
  rw [G.partition_density b h hb A, G.partition_density 0 h (fun _ => le_rfl) A, G.rates_below b A]
  simp_rw [G.density_shift b (G.mean_solves b h hb A),h0]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (G.energy A x)) (G.mean b A)]
  ring1

theorem partition_pos {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) :
    0 < partition volume weight G.graph (G.activity b) univ := by
  rw [G.partition_density b h hb]
  apply mul_pos (by positivity)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_
    (G.density_integrable b h hb univ) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  unfold density energy pair
  fun_prop

def bonds := normalized (mix volume weight fun x => opened G.graph (G.activity b x))

theorem finite_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ x, 0 ≤ b x) :
    Precedes (cloud (G.rates b)) (G.bonds b) := by
  have hw : ∀ x : V → ℝ, 0 ≤ weight x := fun _ => (Real.exp_pos _).le
  have ht := G.activity_nonneg b hb
  have hz : ∀ x : V, 0 ≤ (0 : V → ℝ) x := fun _ => le_rfl
  exact integrated_comparison hw (G.activity_nonneg 0 hz) ht
    (current_ok hw (G.activity_nonneg 0 hz) weight_continuous (G.activity_continuous 0)
      (G.part_integrable 0 h hz univ))
    (current_ok hw ht weight_continuous (G.activity_continuous b) (G.part_integrable b h hb univ))
    (opened_ok hw ht weight_continuous (G.activity_continuous b) (G.part_integrable b h hb univ))
    (G.partition_pos 0 h hz) (G.rates_nonneg b h hb) (G.deletion b h hb)

end PeresOne.Network
end
end PartGaussian

section PartVertices

noncomputable section
open Finset MeasureTheory
namespace PeresOne
variable {I V E : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]

def Edges.reaches (G : Edges E V) (S : Finset E) (j : V) : Prop :=
  ∀ R : Option V → Prop, R none →
    (∀ i ∈ S, R (G.left i) ↔ R (G.right i)) → R (some j)

open scoped Classical in
def Edges.root (G : Edges E V) (S : Finset E) : Finset V :=
  univ.filter (G.reaches S)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Edges.mem_root (G : Edges E V) (S : Finset E) (j : V) :
    j ∈ G.root S ↔ G.reaches S j := by simp [root]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Edges.root_mono (G : Edges E V) : Monotone G.root := by
  intro S T h j hj
  rw [G.mem_root] at hj ⊢
  exact fun R r hr => hj R r (fun i hi => hr i (h hi))

def roots (G : Edges E V) (q : Mass E) (A : Finset V) : ℝ :=
  ∑ S, if G.root S = A then q S else 0

omit [DecidableEq E] in
theorem roots_test (G : Edges E V) (q : Mass E) (f : Mass V) :
    ∑ A, roots G q A * f A = ∑ S, q S * f (G.root S) := by
  simp only [roots,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by simp [ite_mul]

def positive (x : V → ℝ) : Finset V := univ.filter (fun j => 0 ≤ x j)

theorem positive_cell (A : Finset V) : MeasurableSet {x : V → ℝ | positive x = A} := by
  simp_rw [Finset.ext_iff,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j ∈ A
  · simpa [positive,hj] using
      (measurableSet_le (measurable_const (a := (0:ℝ))) (measurable_pi_apply j (X := fun _ : V => ℝ)))
  · simpa [positive,hj] using
      (measurableSet_lt (measurable_pi_apply j (X := fun _ : V => ℝ)) (measurable_const (a := (0:ℝ))))

open Network in
omit [DecidableEq V] in
theorem root_positive (G : Edges E V) (t : E → ℝ) (σ : Signs V) (x : V → ℝ)
    (S : Finset E) (hw : openWeight G t σ S ≠ 0) :
    G.root S ⊆ positive (signed σ (magnitudes x)) := by
  intro j hj
  have hs := (G.mem_root S j).mp hj (fun i => spin σ i = 1) rfl
    (fun i hi => by rw [agrees_of_open G t σ S hw i hi])
  apply mem_filter.mpr
  refine ⟨mem_univ j, ?_⟩
  change 0 ≤ spin σ (some j) * |x j|
  change spin σ (some j) = 1 at hs
  rw [hs,one_mul]
  exact abs_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem sum_fixed_sign (G : Edges E V) (t : E → ℝ) (σ : Signs V) :
    ∑ S, openWeight G t σ S = ∏ i, boltz G t σ i := by
  rw [← below_univ]
  rw [openWeight,choose_below]
  simp

namespace Network
variable (G : Network I V) (b : V → ℝ)

def cells (A : Finset V) := ∫ x, if positive x = A then G.density b univ x else 0
def signLaw := normalized (G.cells b)
def visited := roots G.graph (cloud (G.rates b))

theorem cell_integrable {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (A : Finset V) :
    Integrable (fun x => if positive x = A then G.density b univ x else 0) volume := by
  have he := (G.density_integrable b h hb univ).indicator (positive_cell A)
  refine he.congr (Filter.Eventually.of_forall ?_)
  intro x
  by_cases hx : positive x = A <;> simp [hx]

theorem sign_test_integrable {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (f : Mass V) :
    Integrable (fun x => G.density b univ x * f (positive x)) volume := by
  have hh := integrable_finsetSum univ fun A _ => (G.cell_integrable b h hb A).mul_const (f A)
  simpa only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using hh

theorem cells_test {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (f : Mass V) :
    ∑ A, G.cells b A * f A = ∫ x, G.density b univ x * f (positive x) := by
  have hh := integral_finsetSum univ fun A _ => (G.cell_integrable b h hb A).mul_const (f A)
  unfold cells
  simp_rw [← integral_mul_const]
  simpa only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using hh.symm

theorem cells_total {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    below (G.cells b) univ = ∫ x, G.density b univ x := by
  simpa [below_univ] using G.cells_test b h hb (fun _ => 1)

theorem cells_pos {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    0 < below (G.cells b) univ := by
  have hh := G.partition_pos b h hb
  rw [G.partition_density b h hb, ← G.cells_total b h hb] at hh
  exact pos_of_mul_pos_right hh (by positivity)

theorem visited_nonneg {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (A : Finset V) :
    0 ≤ G.visited b A :=
  sum_nonneg fun S _ => ite_nonneg (cloud_nonneg (G.rates_nonneg b h hb) S) le_rfl

theorem signLaw_nonneg (A : Finset V) : 0 ≤ G.signLaw b A := by
  apply normalized_nonneg
  intro S
  apply integral_nonneg
  intro x
  exact ite_nonneg (Real.exp_pos _).le le_rfl

theorem visited_total : below (G.visited b) univ = 1 := by
  have ht := roots_test G.graph (cloud (G.rates b)) (fun _ => 1)
  simp only [mul_one] at ht
  rw [visited, below_univ, ht, ←below_univ, cloud_total]

theorem signLaw_total {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    below (G.signLaw b) univ = 1 := by
  rw [signLaw,below_normalized,div_self (G.cells_pos b h hb).ne']

theorem pointwise_test (hb : ∀ j, 0 ≤ b j) (f : Mass V) (hf : Monotone f) (x : V → ℝ) :
    (∑ S, weight x * opened G.graph (G.activity b x) S * f (G.graph.root S)) ≤
    ∑ σ : Signs V, G.density b univ (signed σ (magnitudes x)) *
       f (positive (signed σ (magnitudes x))) := by
  unfold opened
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  rw [← density_point, ← sum_fixed_sign]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun S _ => ?_
  by_cases hz : openWeight G.graph (G.activity b x) σ S = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hf (root_positive _ _ σ x S hz))
    (mul_nonneg (Real.exp_pos _).le (openWeight_nonneg _ (G.activity_nonneg b hb x) _ _))

theorem bonds_root_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    Precedes (roots G.graph (G.bonds b)) (G.signLaw b) := by
  intro f hf
  have hw : ∀ x : V → ℝ, 0 ≤ weight x := fun _ => (Real.exp_pos _).le
  have hok := opened_ok hw (G.activity_nonneg b hb) weight_continuous (G.activity_continuous b)
    (G.part_integrable b h hb univ)
  let F := fun x => G.density b univ x * f (positive x)
  have hF : Integrable F volume := G.sign_test_integrable b h hb f
  have ht : Integrable (fun x => ∑ σ : Signs V, F (signed σ (magnitudes x))) volume := by
    have he (x : V → ℝ) : (∑ σ : Signs V, F (signed σ (magnitudes x))) =
        ∑ σ : Signs V, F (signed σ x) :=
      Fintype.sum_equiv (flipBy (signOf x)) _ _ (fun σ => congrArg _ (signed_phase x σ))
    simp_rw [he]
    exact integrable_finsetSum _ fun σ _ =>
      ((signed_preserving σ).integrable_comp hF.aestronglyMeasurable).mpr hF
  have hi := integral_mono
    (integrable_finsetSum univ fun S _ => (hok S).mul_const (f (G.graph.root S))) ht
    (G.pointwise_test b hb f hf)
  rw [full_spin_integral F hF] at hi
  have htest := mix_test hok (fun S => f (G.graph.root S))
  have htot := opened_total hok
  rw [G.partition_density b h hb] at htot
  rw [roots_test]
  unfold bonds signLaw normalized
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [htest,htot,G.cells_test b h hb,G.cells_total b h hb]
  have hp := G.cells_pos b h hb
  rw [G.cells_total b h hb] at hp
  have hn : 0 < (Fintype.card (Signs V) : ℝ) := by positivity
  exact (div_le_div_of_nonneg_right hi (mul_pos hn hp).le).trans_eq
    (mul_div_mul_left _ _ hn.ne')

theorem vertices_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    Precedes (G.visited b) (G.signLaw b) := by
  refine Precedes.trans ?_ (G.bonds_root_comparison b h hb)
  intro f hf
  rw [visited, roots_test, roots_test]
  exact G.finite_comparison b h hb _ (hf.comp G.graph.root_mono)

theorem two_color_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (f : Finset V → Finset V → ℝ)
    (h₁ : ∀ T, Monotone fun S => f S T) (h₂ : ∀ S, Monotone (f S)) :
    ∑ S, G.visited b S * (∑ T, G.visited b T * f S T) ≤
    ∑ S, G.signLaw b S * (∑ T, G.signLaw b T * f S T) :=
  (G.vertices_comparison b h hb).pair (G.vertices_comparison b h hb)
    (G.visited_nonneg b h hb) (G.signLaw_nonneg b) f h₁ h₂

end Network
end PeresOne
end
end PartVertices

section PartCommon

noncomputable section
open Finset
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

open scoped Classical in
def witness (D : Set (Finset V)) (S T : Finset V) : ℝ :=
  if ∃ C ∈ D, C ⊆ S ∩ T then 1 else 0

theorem witness_mono (D : Set (Finset V)) {S T S' T' : Finset V}
    (h : S ⊆ S') (g : T ⊆ T') : witness D S T ≤ witness D S' T' := by
  classical
  unfold witness
  split
  · next hw =>
      obtain ⟨C,hC,hsub⟩ := hw
      have H : ∃ C ∈ D, C ⊆ S' ∩ T' := ⟨C,hC,hsub.trans (inter_subset_inter h g)⟩
      rw [ite_eq_left H]
  · split <;> norm_num

def together (D : Set (Finset V)) (p : Mass V) : ℝ :=
  ∑ S, p S * (∑ T, p T * witness D S T)

theorem common_event {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (D : Set (Finset V)) :
    together D (G.visited b) ≤ together D (G.signLaw b) := by
  apply G.two_color_comparison b h hb (witness D)
  · exact fun T _ _ hs => witness_mono D hs (Subset.refl T)
  · exact fun S _ _ ht => witness_mono D (Subset.refl S) ht

end PeresOne.Network
end
end PartCommon
end ArchiveFinite

section ArchivePenaltyTail
section PartPenalty

noncomputable section
open Finset MeasureTheory
namespace PeresOne
variable {I V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem marked_sign_sum (G : Edges E V) (A : Finset E) (j : V) :
    0 ≤ ∑ σ : Signs V, spin σ (some j) * ∏ i ∈ A, character G i σ := by
  let f := fun σ : Signs V => spin σ (some j) * ∏ i ∈ A, character G i σ
  change 0 ≤ ∑ σ, f σ
  by_cases h : ∀ σ, f σ = 1
  · exact sum_nonneg fun σ _ => by rw [h]; exact zero_le_one
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  have he : f σ * (∑ τ, f τ) = ∑ τ, f τ := by
    rw [mul_sum]
    apply Fintype.sum_equiv (flipBy σ)
    intro τ
    simp only [f,spin_flip,char_flip,prod_mul_distrib]
    ring
  have hz := sub_eq_zero.mpr he
  rw [← sub_one_mul] at hz
  exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hσ)).symm

theorem ferromagnetic_sign (G : Edges E V) {t : E → ℝ} (ht : ∀ e, 0 ≤ t e)
    (j : V) :
    0 ≤ ∑ σ : Signs V, spin σ (some j) * ∏ i, boltz G t σ i := by
  let m := fun i => lo (t i) + 1
  have he (σ : Signs V) (i : E) :
      boltz G t σ i = hi (t i) * character G i σ + m i := by
    unfold m
    linarith only [boltz_eq G t σ i]
  simp only [he, Finset.prod_add, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro S _
  have hm (i : E) : 0 ≤ m i := add_nonneg (lo_nonneg _) zero_le_one
  have H := mul_nonneg (mul_nonneg (prod_nonneg (s := S) (fun i _ => hi_nonneg (ht i)))
    (marked_sign_sum G S j)) (prod_nonneg (s := univ \ S) fun i _ => hm i)
  rw [mul_sum, sum_mul] at H
  refine H.trans_eq (sum_congr rfl fun σ _ => ?_)
  ring

namespace Network
variable [Fintype I] [DecidableEq I] (G : Network I V)

def penalty (d x : V → ℝ) := pair d (magnitudes x)
def slope (d v x : V → ℝ) := ∑ j, d j * v j * Real.sign (x j)

omit [Fintype V] [DecidableEq V] in
theorem sgn_fixed (σ : Signs V) (x : V → ℝ) (i : V) :
    Real.sign (signed σ (magnitudes x) i) =
      spin σ (some i) * (if x i = 0 then 0 else 1) := by
  by_cases h : x i = 0
  · simp [h,signed,magnitudes]
  have hp := abs_pos.mpr h
  rcases spin_pm σ (some i) with g|g
  · simpa [signed,magnitudes,g,h] using Real.sign_of_pos hp
  · simpa [signed,magnitudes,g,h] using Real.sign_of_neg (neg_neg_of_pos hp)

theorem abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

omit [DecidableEq V] in
theorem abs_slope {d v : V → ℝ} (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i)
    (x : V → ℝ) : |slope d v x| ≤ pair d v := by
  unfold slope pair
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  have hn := mul_nonneg (hd j) (hv j)
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (abs_sign_le _)

omit [DecidableEq V] in
theorem penalty_support {d : V → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x v : V → ℝ) (u : ℝ) :
    penalty d x + u * slope d v x ≤ penalty d (x+u • v) := by
  unfold penalty slope pair magnitudes
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy (x i) 0 with h|h|h
  · rw [abs_of_neg h,Real.sign_of_neg h]
    nlinarith only [mul_le_mul_of_nonneg_left (neg_le_abs (x i + u*v i)) (hd i)]
  · simp only [h,abs_zero,Real.sign_zero,mul_zero,add_zero]
    exact mul_nonneg (hd i) (abs_nonneg _)
  · rw [abs_of_pos h,Real.sign_of_pos h]
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (x i + u*v i)) (hd i)]

omit [DecidableEq V] in
theorem penalty_signed (d x : V → ℝ) (σ : Signs V) :
    penalty d (signed σ (magnitudes x)) = penalty d x := by
  unfold penalty pair
  refine sum_congr rfl fun j _ => ?_
  rcases spin_pm σ (some j) with h|h <;> simp [magnitudes,signed,h]

theorem signed_slope_nonneg {b d v : V → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i) (x : V → ℝ) :
    0 ≤ ∑ σ : Signs V, G.density b univ (signed σ (magnitudes x)) *
      slope d v (signed σ (magnitudes x)) := by
  simp only [← density_point, slope, mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  simp_rw [sgn_fixed]
  have hc : 0 ≤ weight x * (d i * v i * (if x i = 0 then 0 else 1)) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (hd _) (hv _))
      (ite_nonneg le_rfl zero_le_one))
  have hh := mul_nonneg hc (ferromagnetic_sign G.graph (G.activity_nonneg b hb x) i)
  rw [mul_sum] at hh
  refine hh.trans_eq (sum_congr rfl fun σ _ => ?_)
  ring

end Network
end PeresOne
end
end PartPenalty

section PartOverlap

noncomputable section
open MeasureTheory Filter Topology Finset
namespace PeresOne.Network

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) {b v d : V → ℝ}

def shifted (d v : V → ℝ) (s : ℝ) (x : V → ℝ) :=
  Real.exp (G.energy univ (x-s • v) - penalty d x)

def overlap (d v : V → ℝ) (s : ℝ) :=
  ∫ x, G.shifted d v s x

theorem shifted_ok {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (v : V → ℝ) (s : ℝ) :
    Integrable (G.shifted d v s) volume := by
  have hg := (G.energy_integrable h univ).comp_sub_right (s • v)
  refine hg.mono' ?_ (Filter.Eventually.of_forall ?_)
  · apply Continuous.aestronglyMeasurable
    unfold shifted energy penalty pair magnitudes
    fun_prop
  · intro x
    unfold shifted
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (sum_nonneg fun i _ =>
      mul_nonneg (hd i) (abs_nonneg _)))

theorem scale_solves (hv : G.Solves b univ v) (s : ℝ) :
    G.Solves (s • b) univ (s • v) := by
  intro x
  have hx := congrArg (fun z : ℝ => s*z) (hv x)
  simp only [Pi.smul_apply,smul_eq_mul,src,step,mem_univ,ite_true,mul_add,mul_sum] at hx ⊢
  rw [hx]
  apply congrArg (fun z => s*b x + z)
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem shifted_eq (hv : G.Solves b univ v) (d : V → ℝ) (s : ℝ) (x : V → ℝ) :
    G.shifted d v s x = Real.exp (-(pair (s • v) (src (s • b) (univ : Masks I V)) / 2) -
      penalty d x) * G.density (s • b) univ x := by
  rw [shifted,density,← Real.exp_add, G.shift (G.scale_solves hv s)]
  congr 1
  ring

theorem shifted_sign_mean (hv : G.Solves b univ v) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hv' : ∀ i, 0 ≤ v i) {s : ℝ} (hs : 0 ≤ s) (x : V → ℝ) :
    0 ≤ ∑ σ : Signs V, G.shifted d v s (signed σ (magnitudes x)) *
      slope d v (signed σ (magnitudes x)) := by
  simp only [G.shifted_eq hv,penalty_signed,mul_assoc,←mul_sum]
  exact mul_nonneg (Real.exp_pos _).le
    (G.signed_slope_nonneg (b := s • b) (fun i => mul_nonneg hs (hb i)) hd hv' x)

theorem exp_step_bound {D a u : ℝ} (hu : 0 ≤ u) (ha : |a| ≤ D) (h : u * D ≤ 1) :
    Real.exp (-(u*a)) ≤ Real.exp ((u*D)^2) - u*a := by
  have hx : |-(u*a)| ≤ u * D := by
    rw [abs_neg,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left ha hu
  have hq : (-(u*a))^2 ≤ (u*D)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hb := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hx.trans h))
  linarith only [hb,hq,Real.add_one_le_exp ((u*D)^2)]

theorem one_step_point (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u * pair d v ≤ 1) (s : ℝ) (x : V → ℝ) :
    G.shifted d v (s+u) (x+u • v) ≤
      Real.exp ((u * pair d v)^2) * G.shifted d v s x - u * (G.shifted d v s x * slope d v x) := by
  calc
    _ ≤ G.shifted d v s x * Real.exp (-(u*slope d v x)) := by
      unfold shifted
      rw [← Real.exp_add,add_smul,add_sub_add_right_eq_sub]
      apply Real.exp_le_exp.mpr
      linarith only [penalty_support hd x v u]
    _ ≤ G.shifted d v s x * (Real.exp ((u * pair d v)^2) - u*slope d v x) :=
      mul_le_mul_of_nonneg_left (exp_step_bound hu (abs_slope hd hv x) hu') (Real.exp_pos _).le
    _ = _ := by ring

theorem one_step_signs (hsol : G.Solves b univ v) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i) {u s : ℝ}
    (hu : 0 ≤ u) (hu' : u * pair d v ≤ 1) (hs : 0 ≤ s) (x : V → ℝ) :
    (∑ σ : Signs V, G.shifted d v (s+u) (signed σ (magnitudes x) + u • v)) ≤
      Real.exp ((u * pair d v)^2) * ∑ σ : Signs V, G.shifted d v s (signed σ (magnitudes x)) := by
  refine (sum_le_sum fun σ _ => G.one_step_point hd hv hu hu' s
    (signed σ (magnitudes x))).trans ?_
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  exact sub_le_self _ (mul_nonneg hu (G.shifted_sign_mean hsol hb hd hv hs x))

theorem spin_full_ok {f : (V → ℝ) → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => ∑ σ : Signs V, f (signed σ (magnitudes x))) volume := by
  have he (x : V → ℝ) : (∑ σ : Signs V, f (signed σ (magnitudes x))) =
      ∑ σ : Signs V, f (signed σ x) :=
    Fintype.sum_equiv (flipBy (signOf x)) _ _ (fun σ => congrArg f (signed_phase x σ))
  simp_rw [he]
  exact integrable_finsetSum _ fun σ _ =>
    ((signed_preserving σ).integrable_comp hf.aestronglyMeasurable).mpr hf

theorem one_step {θ : ℝ} (h : G.Safe θ) (hsol : G.Solves b univ v) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i) {u s : ℝ}
    (hu : 0 ≤ u) (hu' : u * pair d v ≤ 1) (hs : 0 ≤ s) :
    G.overlap d v (s+u) ≤ Real.exp ((u * pair d v)^2) * G.overlap d v s := by
  have hf := (G.shifted_ok h hd v (s+u)).comp_add_right (u • v)
  have hg := G.shifted_ok h hd v s
  have hh := integral_mono (spin_full_ok hf) ((spin_full_ok hg).const_mul _)
    (G.one_step_signs hsol hb hd hv hu hu' hs)
  rw [full_spin_integral _ hf,integral_add_right_eq_self (G.shifted d v (s+u)),
    integral_const_mul,full_spin_integral _ hg,mul_left_comm (Real.exp _)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem overlap_bound {θ : ℝ} (h : G.Safe θ) (hsol : G.Solves b univ v) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 ≤ v i) :
    G.overlap d v 1 ≤ G.overlap d v 0 := by
  let D := pair d v
  have ht : Tendsto (fun n : ℕ => Real.exp (D^2 / n) * G.overlap d v 0) atTop
      (𝓝 (G.overlap d v 0)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (D^2)).rexp.mul_const (G.overlap d v 0)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop D)] with n hn hD
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  let u : ℝ := 1 / n
  have hu : 0 ≤ u := (one_div_pos.mpr hnp).le
  have hu' : u * D ≤ 1 := by
    dsimp [u]
    rw [one_div,inv_mul_le_iff₀ hnp,mul_one]
    exact hD
  have hk (k : ℕ) : G.overlap d v (k*u) ≤
      Real.exp (k * ((u*D)^2)) * G.overlap d v 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Real.exp_add]
      refine (G.one_step h hsol hb hd hv hu hu' (mul_nonneg (by positivity) hu)).trans ?_
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by ring)
  have h1 : (n : ℝ) * u = 1 := by unfold u; field_simp
  have h2 : (n : ℝ) * (u*D)^2 = D^2 / n := by unfold u; field_simp
  simpa only [h1,h2] using hk n

end PeresOne.Network
end
end PartOverlap

section PartTails

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) {b v d : V → ℝ}

def damp (d x : V → ℝ) := Real.exp (G.energy univ x - penalty d x)

theorem mean_nonneg {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i) (A : Masks I V) (x : V) :
    0 ≤ G.mean b A x :=
  sum_nonneg fun S _ => G.paths_le_green b h hb 0 x S

theorem damp_neg (d x : V → ℝ) : G.damp d (-x) = G.damp d x := by
  simp [damp,energy,penalty,pair,magnitudes]

theorem overlap_zero (d v : V → ℝ) : G.overlap d v 0 = ∫ x, G.damp d x := by
  simp [overlap,shifted,damp]

theorem damp_integrable {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) :
    Integrable (G.damp d) volume := by
  have he : G.damp d = G.shifted d (0 : V → ℝ) 0 := by
    funext x
    simp only [damp,shifted,zero_smul,sub_zero]
  rw [he]
  exact G.shifted_ok h hd (0 : V → ℝ) 0

theorem tilt_pos (hv : G.Solves b univ v) (d : V → ℝ) (x : V → ℝ) :
    Real.exp (pair x b) * G.damp d x =
    Real.exp (pair v b / 2) * G.shifted d v 1 x := by
  have hs : src b (univ : Masks I V) = b := by funext j; simp [src]
  have he := G.shift hv x
  rw [hs] at he
  rw [damp,shifted,← Real.exp_add,← Real.exp_add,one_smul]
  congr 1
  linarith only [he]

theorem damp_mgf {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i) :
    (∫ x, Real.exp (pair x b) * G.damp d x) ≤
    Real.exp (pair (G.mean b univ) b / 2) * ∫ x, G.damp d x := by
  have hv := G.mean_solves b h hb univ
  simp_rw [G.tilt_pos hv d]
  rw [integral_const_mul, ← G.overlap_zero d (G.mean b univ)]
  exact mul_le_mul_of_nonneg_left
    (G.overlap_bound h hv hb hd (G.mean_nonneg h hb univ)) (Real.exp_pos _).le

theorem damp_mgf_neg {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i) :
    (∫ x, Real.exp (-(pair x b)) * G.damp d x) ≤
    Real.exp (pair (G.mean b univ) b / 2) * ∫ x, G.damp d x := by
  have H := G.damp_mgf h hd hb
  rw [← integral_neg_eq_self (fun x => Real.exp (pair x b) * G.damp d x)] at H
  simpa only [pair,Pi.neg_apply,neg_mul,sum_neg_distrib,G.damp_neg] using H

theorem damp_mgf_neg_ok {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i) :
    Integrable (fun x => Real.exp (-(pair x b)) * G.damp d x) volume := by
  have he (x : V → ℝ) : Real.exp (-(pair x b)) * G.damp d x =
      Real.exp (pair (G.mean b univ) b / 2) * G.shifted d (G.mean b univ) 1 (-x) := by
    rw [← G.tilt_pos (G.mean_solves b h hb univ) d (-x)]
    simp [pair,damp_neg]
  simp_rw [he]
  have hi := (G.shifted_ok h hd (G.mean b univ) 1)
  exact (((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul _

def bad (b : V → ℝ) (a : ℝ) := {x : V → ℝ | pair x b ≤ -a}

theorem damp_tail {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i) (a : ℝ) :
    (∫ x in bad b a, G.damp d x) ≤
      Real.exp (pair (G.mean b univ) b / 2 - a) * ∫ x, G.damp d x := by
  have hm : MeasurableSet (bad b a) := by
    apply (isClosed_le _ continuous_const).measurableSet
    unfold pair
    fun_prop
  have hm' := (G.damp_integrable h hd).indicator hm
  have H : Real.exp a * (∫ x in bad b a, G.damp d x) ≤
      ∫ x, Real.exp (-(pair x b)) * G.damp d x := by
    rw [← integral_indicator hm,← integral_const_mul]
    refine integral_mono (hm'.const_mul _) (G.damp_mgf_neg_ok h hd hb) ?_
    intro x
    change Real.exp a * (bad b a).indicator (G.damp d) x ≤ Real.exp (-(pair x b)) * G.damp d x
    by_cases hx : x ∈ bad b a
    · rw [Set.indicator_of_mem hx]
      have Hx : pair x b ≤ -a := hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hx,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (Real.exp_pos a)
  refine (H.trans (G.damp_mgf_neg h hd hb)).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add,show a + (pair (G.mean b univ) b / 2 - a) = pair (G.mean b univ) b / 2 from by ring]

end PeresOne.Network
end
end PartTails

section PartVariance

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) {b d : V → ℝ}

def TestBound (b : V → ℝ) (r : ℝ) :=
  ∀ x, pair x b ^ 2 ≤ r * (-2 * G.energy univ x)

omit [DecidableEq V] in
theorem scaled_pair (x b : V → ℝ) (s : ℝ) : pair x (s • b) = s * pair x b := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem energy_at_solution {m : V → ℝ} (hm : G.Solves b univ m) :
    -2 * G.energy univ m = pair m b := by
  have hs : src b (univ : Masks I V) = b := by funext j; simp [src]
  have he := G.shift hm m
  rw [hs, sub_self, show G.energy univ 0 = 0 from by simp [energy,pair]] at he
  linarith only [he]

theorem variance_le {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    {r : ℝ} (hr : 0 ≤ r) (ht : G.TestBound b r) :
    pair (G.mean b univ) b ≤ r := by
  have hh := ht (G.mean b univ)
  rw [G.energy_at_solution (G.mean_solves b h hb univ)] at hh
  by_contra! hz
  have hp : 0 < pair (G.mean b univ) b := hr.trans_lt hz
  nlinarith only [hh, mul_pos hp (sub_pos.mpr hz)]

theorem test_scale {r : ℝ} (ht : G.TestBound b r) (s : ℝ) :
    G.TestBound (s • b) (s^2 * r) := by
  intro x
  rw [scaled_pair, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht x) (sq_nonneg _)

omit [DecidableEq V] in
theorem bad_scale (b : V → ℝ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    bad (s • b) (s*a) = bad b a := by
  ext x
  change pair x (s • b) ≤ -(s*a) ↔ pair x b ≤ -a
  rw [scaled_pair,←mul_neg,mul_le_mul_iff_right₀ hs]

theorem gaussian_tail {θ : ℝ} (h : G.Safe θ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ht : G.TestBound b r) :
    (∫ x in bad b a, G.damp d x) ≤
    Real.exp (-(a^2)/(2*r)) * ∫ x, G.damp d x := by
  let s := a/r
  have hs : 0 < s := div_pos ha hr
  have hb' : ∀ i, 0 ≤ (s • b) i := fun i => mul_nonneg hs.le (hb i)
  have H := G.damp_tail h hd hb' (s*a)
  rw [bad_scale b a hs] at H
  refine H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg fun _ => (Real.exp_pos _).le))
  calc
    _ ≤ (s^2 * r)/2 - s*a := by
      have q := G.variance_le h hb' (mul_nonneg (sq_nonneg s) hr.le) (G.test_scale ht s)
      linarith only [q]
    _ = _ := by unfold s; field_simp; ring

end PeresOne.Network
end
end PartVariance
end ArchivePenaltyTail
