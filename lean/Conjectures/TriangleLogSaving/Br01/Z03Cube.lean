import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z02Absorb
import Conjectures.TriangleLogSaving.Am90a

section PartCube
noncomputable section
namespace Osc
open MeasureTheory

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)
instance unitLaw.prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw]

def cube (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => unitLaw
variable {ι : Type} [Fintype ι]

instance cube.prob : IsProbabilityMeasure (cube ι) := by unfold cube; infer_instance
lemma cube_eq : cube ι = volume.restrict (Set.Icc (0:ι → ℝ) 1) := by
  rw [volume_pi,← Set.pi_univ_Icc,Measure.restrict_pi_pi]
  rfl

variable {E : Type} [NormedAddCommGroup E]

lemma cube_int {F : (ι → ℝ) → E} (hf : Continuous F) : Integrable F (cube ι) := by
  rw [cube_eq]
  exact hf.integrableOn_Icc

lemma unit_int {F : ℝ → E} (hf : Continuous F) : Integrable F unitLaw :=
  hf.integrableOn_Icc

variable [DecidableEq ι] [NormedSpace ℝ E] [CompleteSpace E]

def choose (s : Finset ι) (x y : ι → ℝ) (i : ι) : ℝ := if i ∈ s then y i else x i

lemma choose_preserving (s : Finset ι) :
    MeasurePreserving (Function.uncurry (choose s)) ((cube ι).prod (cube ι)) (cube ι) := by
  have hh := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => unitLaw) (fun _ => unitLaw))
  let pick : ι → ℝ × ℝ → ℝ := fun i p => if i ∈ s then p.2 else p.1
  have hp (i : ι) : MeasurePreserving (pick i) (unitLaw.prod unitLaw) unitLaw := by
    by_cases hi : i ∈ s
    · simpa [pick,hi] using (measurePreserving_snd (μ := unitLaw) (ν := unitLaw))
    simpa [pick,hi] using (measurePreserving_fst (μ := unitLaw) (ν := unitLaw))
  exact (measurePreserving_pi _ _ hp).comp hh

lemma choose_int (s : Finset ι) {F : (ι → ℝ) → E} (hi : Integrable F (cube ι)) :
    (∫ x, F x ∂cube ι) = ∫ x, ∫ y, F (choose s x y) ∂cube ι ∂cube ι := by
  have hp := choose_preserving s
  refine Eq.trans ?_ (integral_prod _ (hp.integrable_comp_of_integrable hi))
  conv_lhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)]
  rfl

lemma resample (j : ι) {F : (ι → ℝ) → E} (hf : Continuous F) :
    (∫ x, F x ∂cube ι) = ∫ x, ∫ t, F (Function.update x j t) ∂unitLaw ∂cube ι := by
  rw [choose_int {j} (cube_int hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he (y : ι → ℝ) : choose {j} x y = Function.update x j (y j) := by
    ext i
    by_cases h : i = j
    · subst i; simp [choose]
    simp [choose,h]
  simp only [he]
  apply integral_comp_eval (μ := fun _ => unitLaw) (i := j)
    (f := fun t => F (Function.update x j t))
  exact (hf.comp (by fun_prop)).aestronglyMeasurable
end Osc
end
end PartCube

section PartStats
noncomputable section
namespace Osc
open Complex MeasureTheory Filter

abbrev Draw := ℝ × ℂ × ℂ
abbrev Cov := ℝ × ℂ × ℂ × ℂ

def token (u : Draw) : Jet :=
  ⟨cis u.1,u.2.1*cis u.1,u.2.2*cis u.1,u.2.1*u.2.2*cis u.1⟩

def normal (v : Cov) : Jet :=
  let e : ℂ := Real.exp (-v.1)
  ⟨e,I*v.2.1*e,I*v.2.2.1*e,(v.2.2.2-v.2.1*v.2.2.1)*e⟩

def avgJet {X : Type} [MeasurableSpace X] (μ : Measure X) (j : X → Jet) : Jet :=
  ⟨∫ x,(j x).p ∂μ,∫ x,(j x).l ∂μ,∫ x,(j x).r ∂μ,∫ x,(j x).m ∂μ⟩
def actual {X : Type} [MeasurableSpace X] (μ : Measure X) (u : X → Draw) :=
  avgJet μ (fun x => token (u x))
def stats (u : ℝ → Draw) : Cov :=
  ⟨∫ t,(u t).1^2/2 ∂unitLaw,∫ t, ((u t).1:ℂ) * (u t).2.1 ∂unitLaw,
    ∫ t, ((u t).1:ℂ) * (u t).2.2 ∂unitLaw,∫ t, (u t).2.1*(u t).2.2 ∂unitLaw⟩

lemma normal_zero : normal 0 = Jet.id := by
  apply Jet.ext <;> simp [normal,Jet.id]

lemma token_zero : token 0 = Jet.id := by
  apply Jet.ext <;> simp [token,cis_zero,Jet.id]

lemma token_add (u v : Draw) : token (u+v) = (token u).dot (token v) := by
  apply Jet.ext <;> simp only [token,Prod.fst_add,Prod.snd_add,Jet.dot,cis_add] <;> ring

lemma normal_add (u v : Cov) : normal (u+v) = (normal u).dot (normal v) := by
  apply Jet.ext <;> simp only [normal,Prod.fst_add,Prod.snd_add,Jet.dot,neg_add,Real.exp_add,ofReal_mul]
  · ring
  · ring
  ring_nf
  simp
  ring

lemma normal_bdd {v : Cov} {S : ℝ} (hq : 0 ≤ v.1) (h : ‖v‖ ≤ S) :
    (normal v).Bdd S := by
  have hl : ‖v.2.1‖ ≤ S := (norm_fst_le v.2).trans ((norm_snd_le v).trans h)
  have hr : ‖v.2.2.1‖ ≤ S := (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans h))
  have hm : ‖v.2.2.2‖ ≤ S := (norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans h))
  have he : ‖(Real.exp (-v.1):ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  constructor
  · exact he
  · simpa only [normal,one_mul,mul_one] using Jet.bound_mul (Jet.bound_mul norm_I.le hl) he
  · simpa only [normal,one_mul,mul_one] using Jet.bound_mul (Jet.bound_mul norm_I.le hr) he
  have hi := (norm_sub_le _ _).trans (add_le_add hm (Jet.bound_mul hl hr))
  simpa only [normal,mul_one,pow_two] using Jet.bound_mul hi he

lemma draw_abs {u : Draw} {b : ℝ} (hu : ‖u‖ ≤ b) :
    |u.1| ≤ b ∧ ‖u.2.1‖ ≤ b ∧ ‖u.2.2‖ ≤ b :=
  ⟨(norm_fst_le u).trans hu,(norm_fst_le _).trans ((norm_snd_le _).trans hu),
    (norm_snd_le _).trans ((norm_snd_le _).trans hu)⟩
end Osc
end
end PartStats

section PartShield
noncomputable section
namespace Osc
structure Shield (s : Scale) (q : ℝ) (i : ℤ) : Prop where
  nn : 0 ≤ q
  pos : 0 ≤ i
  square : s.y^2 ≤ s.b.w i * (1+q)
variable {s : Scale} {i j k : ℤ} {V W : ℝ} {v w : Cov}

lemma Shield.weaken (h : Shield s V i) (hv : V ≤ W) (hi : i ≤ j) : Shield s W j :=
  ⟨h.nn.trans hv,h.pos.trans hi,h.square.trans
    (mul_le_mul (s.b.le hi) (by linarith) (by linarith [h.nn]) (s.b.nn _))⟩

lemma Shield.absorb (h : Shield s V i) : Absorb s V i :=
  ⟨h.nn,(show s.y ≤ s.y^2 by nlinarith [s.ge]).trans h.square⟩

lemma Shield.move (h : Shield s V i) (hw : 0 ≤ W) (he : V-W ≤ s.w j 2)
    (hj : i+j ≤ -1) : Shield s W (i+1) := by
  have hh := mul_le_mul_of_nonneg_left he (s.b.nn i)
  rw [s.left,Scale.w] at hh
  have ht : s.b.w (i+j) ≤ 1/2 := by
    apply (s.b.le hj).trans
    rw [← s.b.inv]
    exact (inv_le_inv₀ (s.b.p 1) (by norm_num)).mpr s.b.w2 |>.trans_eq (one_div _).symm
  have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg s.y)
  refine ⟨hw,by linarith [h.pos],?_⟩
  rw [← s.b.prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.b.w2
    (s.b.nn i)) (by linarith : 0 ≤ 1+W))
  linarith only [hh,hu,h.square]

lemma Shield.transfer (h : Shield s v.1 i) (hw : 0 ≤ w.1) (he : ‖w-v‖ ≤ s.w j 2)
    (hj : i+j ≤ -1) : Shield s w.1 (i+1) := by
  refine h.move hw ?_ hj
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  exact (norm_fst_le (w-v)).trans he

lemma Shield.merge {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : Shield ⟨s.b,x,hx⟩ V i) (g : Shield ⟨s.b,y,hy⟩ W i)
    (he : s.y ≤ x+y) : Shield s (V+W) (i+2) := by
  have ha : x^2 ≤ s.b.w i * (1+V) := h.square
  have hb : y^2 ≤ s.b.w i * (1+W) := g.square
  have hd : 4 ≤ s.b.w 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.b.w2 2
    rw [s.b.pow] at hh;exact (by norm_num : (4:ℝ) ≤ 2^2).trans hh
  have hh := add_nonneg h.nn g.nn
  refine ⟨hh,by linarith [h.pos],?_⟩
  rw [← s.b.prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (s.b.nn i)) (by linarith : 0 ≤ 1+(V+W)))
  linarith only [ha,hb,pow_le_pow_left₀ s.y_pos.le he 2,sq_nonneg (x-y),
    mul_nonneg (s.b.nn i) hh]
end Osc
end
end PartShield

section PartOddEnd
noncomputable section
namespace Osc
open Finset PrimeRows
variable {K n : ℕ}

def upperOdd (K : ℕ) := univ.filter fun i : Fin (K+1) => K < 2*i.val ∧ Odd i.val

lemma upperOdd_mem (i : Fin (K+1)) : i ∈ upperOdd K ↔ K < 2*i.val ∧ Odd i.val := by
  simp [upperOdd]

lemma upperOdd_card (hK : 16 ≤ K) : K ≤ 16 * (upperOdd K).card := by
  let j (n : Fin (K/8)) : Fin (K+1) := ⟨2*(K/4+1+n.val)+1,by have := n.isLt; omega⟩
  have hj : Function.Injective j := by
    intro i k h
    have he := congrArg Fin.val h
    simp only [j] at he
    ext; omega
  have hsub : univ.image j ⊆ upperOdd K := by
    intro i hi
    obtain ⟨n,_,rfl⟩ := mem_image.mp hi
    exact (upperOdd_mem _).mpr ⟨by simp only [j]; omega, ⟨_,rfl⟩⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hj,card_univ,Fintype.card_fin] at hc
  omega

lemma upperOdd_large (hK : 16 ≤ K) {i : Fin (K+1)} (hi : i ∈ upperOdd K) :
    2 < i.val ∧ i.val ≤ K := by
  have ha := (upperOdd_mem _).mp hi
  omega

lemma p_two : P 2 = {2} := by
  ext i
  simp only [PrimeRows.mem,mem_singleton]
  exact ⟨fun h => le_antisymm h.2 h.1.two_le, by rintro rfl; exact ⟨Nat.prime_two,le_rfl⟩⟩

lemma fixed_odd (hn : Odd n) : rough 2 n = n := by
  apply r_fixed
  intro p hp h
  have := hp.two_le
  by_contra! ha
  obtain rfl : p = 2 := by omega
  exact hn.not_two_dvd_nat h

lemma rough_upper (hn : n ∈ PrimeRows.I K) {i : Fin (K+1)} (hi : i ∈ upperOdd K)
    (hh : rough 2 n = i.val) : n = i.val := by
  obtain ⟨hp,hk⟩ := memI.mp hn
  have hd := r_dvd 2 hp
  rw [hh] at hd
  obtain ⟨m,rfl⟩ := hd
  rcases m with _|_|m
  · simp at hp
  · simp
  have hw := (upperOdd_mem _).mp hi
  have hge := Nat.mul_le_mul_left i.val (show 2 ≤ m+2 by omega)
  change i.val*(m+2) ≤ K at hk
  rw [mul_comm i.val 2] at hge
  omega

lemma num_eq (hn : n ≤ K) : (Fin.ofNat (K+1) n).val = n := Nat.mod_eq_of_lt (by omega)

lemma lone {i : Fin (K+1)} (hK : 16 ≤ K) (hi : i ∈ upperOdd K)
    (x : X K) (t : ℝ) :
    angle 2 (Function.update x i t) i.val = 2*Real.pi*t := by
  have ho := ((upperOdd_mem _).mp hi).2
  have hf := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  have hh := (upperOdd_large hK hi).1
  simp [angle,p_two,fixed_odd ho,hf,show i.val ≠ 1 by omega,coord]

lemma elsewhere {i : Fin (K+1)} (hK : 16 ≤ K) (hi : i ∈ upperOdd K)
    (hn : n ∈ PrimeRows.I K) (hne : n ≠ i.val) (x : X K) (t : ℝ) :
    angle 2 (Function.update x i t) n = angle 2 x n := by
  have hh := (upperOdd_large hK hi).1
  have h₀ : Fin.ofNat (K+1) 2 ≠ i := by
    intro h
    have he := congrArg Fin.val h
    rw [num_eq (by omega)] at he
    omega
  have hr : Fin.ofNat (K+1) (rough 2 n) ≠ i := by
    intro h
    apply hne
    apply rough_upper hn hi
    rw [← num_eq ((r_le 2 n).trans (memI.mp hn).2)]
    exact congrArg Fin.val h
  simp only [angle,p_two,Finset.sum_singleton,coord,Function.update_of_ne h₀,Function.update_of_ne hr]
end Osc
end
end PartOddEnd
