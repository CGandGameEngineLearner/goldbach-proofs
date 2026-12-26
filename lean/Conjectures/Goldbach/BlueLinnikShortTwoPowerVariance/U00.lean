import Mathlib
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RArcSteps
import Conjectures.Goldbach.R20ZmodUnitPairCountGlobal
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger000 for the common LinnikFiveUnconditional environment.

/- ModelLeast -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G]

def pair (f g : G → ℝ) := 𝔼 x, f x * g x
def size (f : G → ℝ) := 𝔼 x, (f x)^2

def Cube (ι : Type*) (R : ℝ) : Set (ι → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

lemma cube {R : ℝ} {h : ι → ℝ} : h ∈ Cube ι R ↔ ∀ i, |h i| ≤ R := by
  exact ⟨fun a i => abs_le.mpr ⟨a.1 i,a.2 i⟩,
    fun a => ⟨fun i => (abs_le.mp (a i)).1,fun i => (abs_le.mp (a i)).2⟩⟩

lemma cube_zero {R : ℝ} (h : 0 ≤ R) : (0 : ι → ℝ) ∈ Cube ι R :=
  cube.mpr fun i => by simpa using h

lemma size_nn (f : G → ℝ) : 0 ≤ size f := expect_nonneg fun _ _ => sq_nonneg _

lemma size_step (x y : G → ℝ) (t : ℝ) :
    size (x-t • y) = size x - 2*t*pair x y + t^2*size y := by
  unfold size pair
  rw [mul_expect,mul_expect,←expect_sub_distrib,←expect_add_distrib]
  refine expect_congr rfl ?_
  intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma min_step {x y : G → ℝ}
    (p : ∀ t : ℝ, 0 < t → t ≤ 1 → size x ≤ size (x - t • y)) :
    pair x y ≤ 0 := by
  by_contra! b
  have d := size_nn y
  let t := min 1 (pair x y/(size y + 1))
  have ht : 0 < t := by unfold t; positivity
  have hi : t*(size y+1) ≤ pair x y :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h := p t ht (min_le_left _ _)
  rw [size_step] at h
  have j : 0 < 2*pair x y - t*size y := by linarith only [hi,ht,b]
  linarith only [h,mul_pos ht j]

lemma minimize [Fintype ι] (T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)) (f : G → ℝ)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ h ∈ Cube ι R, ∀ b ∈ Cube ι R, pair (f-T h) (T b) ≤ pair (f-T h) (T h) := by
  have c : IsCompact (Cube ι R) := isCompact_Icc
  have hf : Continuous (fun h => size (f-T h)) := by
    have hT := T.continuous_of_finiteDimensional
    simp only [size,expect_eq_sum_div_card,Pi.sub_apply]
    fun_prop
  obtain ⟨h,hh,m⟩ := c.exists_isMinOn ⟨0,cube_zero hr⟩ hf.continuousOn
  refine ⟨h,hh,?_⟩
  intro b hb
  have z : pair (f-T h) (T b - T h) ≤ 0 := by
    apply min_step
    intro t ht ht'
    have j : h + t • (b-h) ∈ Cube ι R := by
      refine cube.mpr ?_
      intro i
      have k := abs_le.mp (cube.mp hh i)
      have l := abs_le.mp (cube.mp hb i)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact abs_le.mpr ⟨by nlinarith [k.1,l.1],by nlinarith [k.2,l.2]⟩
    have q : size (f - T h) ≤ size (f - T (h+t • (b-h))) := m j
    simp only [map_add,map_smul,map_sub,←sub_sub] at q
    exact q
  unfold pair at *
  simp only [Pi.sub_apply,mul_sub,expect_sub_distrib] at z
  exact sub_nonpos.mp z


end
end Linnik2.Model

end

/- ModelShift -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

def shift (a : ι → G) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun f x := 𝔼 i, f (x+a i)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,expect_add_distrib]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_expect]

omit [Fintype G] in
lemma shift_at (a : ι → G) (f : G → ℝ) (x : G) :
    shift a f x = 𝔼 i, f (x+a i) := rfl

lemma mean_shift (t : G) (f : G → ℝ) :
    (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

omit [Fintype G] in
lemma cube_shift [Nonempty ι] (a : ι → G) {R : ℝ} {f : G → ℝ}
    (h : f ∈ Cube G R) : shift a f ∈ Cube G R := by
  refine cube.mpr fun x => (abs_expect_le univ _).trans ?_
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι)) R]
  exact expect_le_expect fun _ _ => cube.mp h _

lemma pair_adj (a : ι → G) (f g : G → ℝ) :
    pair f (shift a g) = pair g (shift (-a) f) := by
  simp only [pair,shift_at,mul_expect]
  rw [expect_comm,expect_comm (f:=fun x i => g x*f (x+(-a) i))]
  refine expect_congr rfl ?_
  intro i _
  exact Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun x => by
    simp [mul_comm]

lemma sq_avg {I : Type*} [Fintype I] (g : I → ℝ) :
    (𝔼 i, g i)^2 ≤ 𝔼 i, (g i)^2 := by
  by_cases h : Nonempty I
  · simpa [expect_const univ_nonempty] using
      expect_mul_sq_le_sq_mul_sq univ g (fun _ => (1:ℝ))
  have : IsEmpty I := not_nonempty_iff.mp h
  simp

omit [AddCommGroup G] in
lemma pair_symm (f g : G → ℝ) : pair f g = pair g f := by simp [pair,mul_comm]


end
end Linnik2.Model

end

/- ModelCS -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def form (K : ι → ι → ℝ) (u v : ι → ℝ) :=
  𝔼 i, u i * 𝔼 j, v j*K i j

def gram (K : ι → ι → ℝ) (j k : ι) :=
  𝔼 i, K i j*K i k

def box (K : ι → ι → ℝ) :=
  𝔼 j, 𝔼 k, (gram K j k)^2

omit [Nonempty ι] in
lemma sq_exp (f : ι → ℝ) : (𝔼 i, f i)^2 = 𝔼 i, 𝔼 j, f i*f j := by
  rw [sq,expect_mul]
  simp_rw [mul_expect]

omit [Nonempty ι] in
lemma form_square (K : ι → ι → ℝ) (v : ι → ℝ) :
    (𝔼 i, (𝔼 j, v j*K i j)^2) = form (gram K) v v := by
  simp_rw [sq_exp]
  rw [expect_comm]
  unfold form gram
  apply expect_congr rfl
  intro j _
  rw [expect_comm, mul_expect]
  refine expect_congr rfl ?_
  intro k _
  rw [mul_expect,mul_expect]
  exact expect_congr rfl fun _ _ => by ring

lemma test_cs (K : ι → ι → ℝ) {u : ι → ℝ} {R : ℝ}
    (hu : u ∈ Cube ι R) (v : ι → ℝ) :
    form K u v ^2 ≤ R^2*(𝔼 i, (𝔼 j, v j*K i j)^2) := by
  apply le_trans (expect_mul_sq_le_sq_mul_sq univ u (fun i => 𝔼 j, v j*K i j))
  apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ => sq_nonneg _)
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι)) (R^2)]
  exact expect_le_expect fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cube.mp hu i) 2

lemma quartic (K : ι → ι → ℝ) {u v : ι → ℝ} {R : ℝ}
    (hu : u ∈ Cube ι R) (hv : v ∈ Cube ι R) :
    form K u v ^4 ≤ R^8*box K := by
  have p := test_cs K hu v
  rw [form_square] at p
  have q : form (gram K) v v ^2 ≤ R^4 * box K := by
    apply le_trans (test_cs _ hv _)
    rw [show R^4 = R^2 * R^2 by ring,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [box,mul_expect]
    apply expect_le_expect
    intro i _
    simpa [form,expect_const univ_nonempty] using
      test_cs (fun j _ => gram K i j) hv (fun _ => 1)
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) p _)
  rw [mul_pow,show R^8 = (R^2)^2 * R^4 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left q (sq_nonneg _)


end
end Linnik2.Model

end

/- ModelDual -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [Fintype G]

lemma pair_sub (f g h : G → ℝ) :
    pair (f-g) h = pair f h - pair g h := by
  simp only [pair,Pi.sub_apply,sub_mul,expect_sub_distrib]

lemma pair_self (f : G → ℝ) : pair f f = size f := by simp [size,pair,sq]

lemma pair_right (f g : G → ℝ) (t : ℝ) : pair f (t • g) = t*pair f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_expect,mul_left_comm]

lemma variational {a q U b : ℝ} (hu : 0 < U) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (le : q ≤ a) (hi : a^2 ≤ U*(q+b)) : q ≤ U+b ∧ a-q ≤ U/4+b := by
  constructor
  · by_contra! p
    have d : 0 < q-U-b := by linarith
    nlinarith only [hi,pow_le_pow_left₀ hq le 2,
      mul_pos (show 0 < q by linarith) d,mul_nonneg (show 0 ≤ q-U by linarith) hb]
  apply le_of_mul_le_mul_left _ hu
  linarith only [hi,sq_nonneg (a-U/2)]

def Tests (T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)) (f : G → ℝ) (R U b : ℝ) : Prop :=
  ∀ h ∈ Cube ι R, (pair f (T h))^2 ≤ U*(size (T h)+b)

theorem clip {T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)} {f : G → ℝ}
    {R U b : ℝ} (hr : 0 ≤ R) (hu : 0 < U) (hb : 0 ≤ b)
    (c : Tests T f R U b) :
    ∃ h ∈ Cube ι R, size (T h) ≤ U+b ∧
      ∀ v ∈ Cube ι R, |pair (f-T h) (T v)| ≤ U/4+b := by
  obtain ⟨h,hh,m⟩ := minimize T f hr
  have e := m 0 (cube_zero hr)
  rw [map_zero,show pair (f-T h) 0 = 0 by simp [pair],pair_sub,pair_self] at e
  obtain ⟨a,j⟩ := variational hu hb (size_nn _) (sub_nonneg.mp e) (c h hh)
  refine ⟨h,hh,a,?_⟩
  intro v hv
  have n := m (-v) (cube.mpr fun i => by simpa using cube.mp hv i)
  have p := m v hv
  rw [pair_sub f (T h) (T h),pair_self] at p n
  have k : pair (f-T h) (T (-v)) = -pair (f-T h) (T v) := by
    simp [pair,map_neg,mul_neg,expect_neg_distrib]
  rw [k] at n
  exact abs_le.mpr ⟨by linarith only [n,j],p.trans j⟩


end
end Linnik2.Model

end

/- ModelSieve -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G]
variable {T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)} {f X : G → ℝ} {M P R b : ℝ}

lemma weighted (f y : G → ℝ) :
    (pair f y)^2 ≤ (𝔼 i, |f i|)*(𝔼 i, |f i| * (y i)^2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt |f i|) (fun i => Real.sqrt |f i| * |y i|)
  simp only [←mul_assoc,Real.mul_self_sqrt (abs_nonneg _),mul_pow,
    Real.sq_sqrt (abs_nonneg _),sq_abs] at h
  have e := abs_expect_le univ (fun i => f i * y i)
  simp only [abs_mul] at e
  unfold pair
  simpa only [sq_abs] using le_trans (pow_le_pow_left₀ (abs_nonneg _) e 2) h

def Transfer (T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)) (X : G → ℝ) (R b : ℝ) : Prop :=
  ∀ h ∈ Cube ι R, (𝔼 i, X i * (T h i)^2) ≤ size (T h) + b

lemma tests_of_majorant (hp : 0 ≤ P) (mass : (𝔼 i, |f i|) ≤ M)
    (dom : ∀ i, |f i| ≤ P*X i) (tr : Transfer T X R b) :
    Tests T f R (M*P) b := by
  intro h hh
  refine (weighted f (T h)).trans ?_
  rw [mul_assoc]
  have hm : 0 ≤ M := le_trans (expect_nonneg fun _ _ => abs_nonneg _) mass
  apply mul_le_mul mass _ (expect_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (tr _ hh) hp)
  rw [mul_expect]
  refine expect_le_expect ?_
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (dom _) (sq_nonneg _)

theorem compressed [Fintype ι] (hm : 0 < M) (hp : 0 < P) (hr : 0 ≤ R) (hb : 0 ≤ b)
    (mass : (𝔼 i, |f i|) ≤ M) (dom : ∀ i, |f i| ≤ P*X i)
    (tr : Transfer T X R b) :
    ∃ h ∈ Cube ι R, size (T h) ≤ M*P+b ∧
      ∀ v ∈ Cube ι R, |pair (f-T h) (T v)| ≤ M*P/4+b :=
  clip hr (mul_pos hm hp) hb (tests_of_majorant hp.le mass dom tr)


end
end Linnik2.Model

end

/- ModelBox -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

def tile (a : ι → G) (Y : G → ℝ) (z : G) (i j : ι) :=
  Y (z-a i-a j)

def face (a : ι → G) (f : G → ℝ) (z : G) (i : ι) := f (z-a i)

def avgBox (a : ι → G) (Y : G → ℝ) := 𝔼 z, box (tile a Y z)

lemma tiles (a : ι → G) (Y f : G → ℝ) :
    (𝔼 x, Y x * (shift a f x)^2) =
      𝔼 z, form (tile a Y z) (face a f z) (face a f z) := by
  simp only [form,face,tile,shift_at,sq_exp,mul_expect]
  rw [expect_comm,expect_comm (f:=fun z i =>
    𝔼 j, f (z-a i)*(f (z-a j)*Y (z-a i-a j)))]
  apply expect_congr rfl
  intro i _
  rw [expect_comm,expect_comm (f:=fun z j =>
    f (z-a i)*(f (z-a j)*Y (z-a i-a j)))]
  apply expect_congr rfl
  intro j _
  apply Fintype.expect_equiv (Equiv.addRight (a i+a j))
  intro z
  simp only [Equiv.coe_addRight]
  have p : z + (a i + a j) - a i = z + a j := by abel
  rw [p,show z + (a i + a j) - a j = z + a i by abel,add_sub_cancel_right]
  ring

lemma fourth [Nonempty ι] (a : ι → G) (Y : G → ℝ) {R : ℝ} {f : G → ℝ}
    (h : f ∈ Cube G R) :
    (𝔼 x, Y x * (shift a f x)^2)^4 ≤ R^8 * avgBox a Y := by
  rw [tiles]
  let w := fun z => form (tile a Y z) (face a f z) (face a f z)
  have j := pow_le_pow_left₀ (sq_nonneg _) (sq_avg w) 2
  rw [←pow_mul] at j
  apply le_trans (j.trans (sq_avg (fun z => w z ^2)))
  rw [avgBox,mul_expect]
  apply expect_le_expect
  intro z _
  have hz : face a f z ∈ Cube ι R := cube.mpr fun _ => cube.mp h _
  rw [←pow_mul]
  exact quartic _ hz hz

lemma from_box [Nonempty ι] {a : ι → G} {X : G → ℝ} {R b : ℝ} (hb : 0 ≤ b)
    (bound : R^8 * avgBox a (X-1) ≤ b^4) :
    Transfer (shift a) X R b := by
  intro f hf
  have h := (fourth a (X-1) hf).trans bound
  have m : (𝔼 x, (X-1) x * (shift a f x)^2) ≤ b :=
    le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hb h
  simp only [Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,expect_sub_distrib] at m
  unfold size
  linarith only [m]


end
end Linnik2.Model

end

/- ModelTail -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

lemma unbounded_cs (K : ι → ι → ℝ) (u v : ι → ℝ) :
    form K u v ^2 ≤ size u * (𝔼 i, (𝔼 j, v j*K i j)^2) :=
  expect_mul_sq_le_sq_mul_sq univ u (fun i => 𝔼 j, v j*K i j)

lemma quartic_norm (K : ι → ι → ℝ) (u : ι → ℝ) :
    form K u u ^4 ≤ (size u)^4 * box K := by
  have p := unbounded_cs K u u
  rw [form_square] at p
  have q : form (gram K) u u ^2 ≤ size u ^2 * box K := by
    apply le_trans (unbounded_cs _ u _)
    rw [sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (size_nn _)
    rw [box,mul_expect]
    exact expect_le_expect fun i _ => expect_mul_sq_le_sq_mul_sq univ u (gram K i)
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) p _)
  rw [mul_pow,pow_mul,sq (size u ^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left q (sq_nonneg _)

lemma box_nn (K : ι → ι → ℝ) : 0 ≤ box K :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

lemma small_form {K : ι → ι → ℝ} (u : ι → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : box K ≤ δ^4) : form K u u ≤ δ*size u := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg hd (size_nn _))
  rw [mul_comm δ,mul_pow]
  exact (quartic_norm _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))

lemma large_form {K : ι → ι → ℝ} (u : ι → ℝ) {δ : ℝ} (hd : 0 < δ) (m : ℕ)
    (h : δ^4 < box K) :
    form K u u ≤ (box K / δ^4)^(m+1) * δ * size u := by
  have hi : 1 < box K / δ^4 := (one_lt_div (by positivity)).mpr h
  have : 0 < box K / δ^4 := by linarith only [hi]
  apply small_form _ (by positivity)
  rw [mul_pow,←div_le_iff₀ (by positivity),←pow_mul]
  exact le_self_pow₀ hi.le (by omega)


end
end Linnik2.Model

end

/- ModelMoment -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
lemma size_cube [Nonempty G] {f : G → ℝ} {R : ℝ} (h : f ∈ Cube G R) :
    size f ≤ R^2 := by
  conv_rhs => rw [←expect_const (univ_nonempty (α:=G)) (R^2)]
  exact expect_le_expect fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cube.mp h i) 2

lemma compensated [Nonempty ι] {K : ι → ι → ℝ} {δ R : ℝ} {u : ι → ℝ} (hd : 0 < δ)
    (hu : u ∈ Cube ι R) (m : ℕ) :
    form K u u ≤ δ*size u + (δ*R^2/(δ^4)^(m+1)) * box K ^(m+1) := by
  have hk := box_nn K
  rcases le_or_gt (box K) (δ^4) with h|h
  · exact (small_form u hd.le h).trans (le_add_of_nonneg_right (by positivity))
  apply (large_form u hd m h).trans
  apply le_add_of_nonneg_of_le (mul_nonneg hd.le (size_nn _))
  calc
    _ ≤ (box K/δ^4)^(m+1) * δ * R^2 :=
      mul_le_mul_of_nonneg_left (size_cube hu) (by positivity)
    _ = _ := by rw [div_pow]; ring

lemma face_size [Nonempty ι] (a : ι → G) (f : G → ℝ) : (𝔼 z, size (face a f z)) = size f := by
  simp only [size,face,sub_eq_add_neg]
  rw [expect_comm]
  have e (i : ι) : (𝔼 z, f (z+ -a i)^2) = 𝔼 x, f x ^2 := mean_shift _ (fun x => f x ^2)
  simp_rw [e]
  exact expect_const univ_nonempty _

def moment (a : ι → G) (Y : G → ℝ) (n : ℕ) := 𝔼 z, box (tile a Y z)^n

theorem higher [Nonempty ι] (a : ι → G) (X : G → ℝ) {δ R : ℝ} {h : G → ℝ}
    (hd : 0 < δ) (hu : h ∈ Cube G R) (m : ℕ) :
    (𝔼 x, X x * (shift a h x)^2) ≤ size (shift a h) + δ*size h +
      (δ*R^2/(δ^4)^(m+1))*moment a (X-1) (m+1) := by
  have u (z : G) : face a h z ∈ Cube ι R := cube.mpr fun _ => cube.mp hu _
  have w := expect_le_expect (s:=univ) fun z _ =>
    compensated (K:=tile a (X-1) z) hd (u z) m
  rw [←tiles,expect_add_distrib,←mul_expect,face_size,←mul_expect] at w
  simp only [Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,expect_sub_distrib] at w
  unfold size moment
  unfold size at w
  linarith only [w]


end
end Linnik2.Model

end

/- MomentCenter -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def rate (Ω : Type*) [Fintype Ω] : ℝ := (Fintype.card Ω : ℝ)⁻¹
def root (Ω : Type*) [Fintype Ω] := Real.sqrt (rate Ω)
def hit (b x : Ω) : ℝ := if x=b then 1 else 0
def avoid (b x : Ω) := 1 - hit b x
def cent (b x : Ω) := rate Ω - hit b x

omit [DecidableEq Ω] in
lemma rate_nn : 0 ≤ rate Ω := by unfold rate; positivity

omit [DecidableEq Ω] in
lemma rate_le : rate Ω ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with w|w
  · simp [rate]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Fintype.card_pos (α:=Ω)

omit [DecidableEq Ω] in
lemma root_sq : root Ω ^ 2 = rate Ω := Real.sq_sqrt rate_nn

omit [DecidableEq Ω] in
lemma root_le : root Ω ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [root_sq,one_pow];exact rate_le

omit [DecidableEq Ω] in
lemma root_nn : 0 ≤ root Ω := Real.sqrt_nonneg _

omit [DecidableEq Ω] in
lemma rate_root : rate Ω ≤ root Ω := by
  rw [←root_sq,sq]
  exact mul_le_of_le_one_right root_nn root_le

lemma hit_mean (b : Ω) : (𝔼 x, hit b x) = rate Ω := by
  simp [expect_eq_sum_div_card,hit,rate]

lemma cent_mean (b : Ω) : (𝔼 x, cent b x) = 0 := by
  have : Nonempty Ω := ⟨b⟩
  simp only [cent,expect_sub_distrib,expect_const univ_nonempty,hit_mean,sub_self]

lemma cent_le (b x : Ω) : |cent b x| ≤ 1 := by
  have hi := rate_le (Ω:=Ω)
  have hn := rate_nn (Ω:=Ω)
  unfold cent hit
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma cent_off {b x : Ω} (p : x ≠ b) : |cent b x| = rate Ω := by
  simp [cent,hit,p,abs_of_nonneg rate_nn]

omit [Fintype Ω] in
lemma hits_nn (s : I → Ω) (t : Finset I) (x : Ω) :
    0 ≤ ∑ i ∈ t, hit (s i) x := by
  apply sum_nonneg
  intro i _
  unfold hit;split <;> norm_num

lemma hits_mean (s : I → Ω) (t : Finset I) :
    (𝔼 x, ∑ i ∈ t, hit (s i) x) = t.card * rate Ω := by
  simp only [expect_eq_sum_div_card]
  rw [sum_comm]
  simp [hit,rate,div_eq_mul_inv]

omit [Fintype Ω] in
lemma hits_one {s : I → Ω} {t : Finset I} {x : Ω}
    (p : ∃ i ∈ t, x = s i) : 1 ≤ ∑ i ∈ t, hit (s i) x := by
  obtain ⟨i,hi,e⟩ := p
  rw [show (1:ℝ) = hit (s i) x by simp [hit,e] ]
  exact single_le_sum (f:=fun j => hit (s j) x) (fun _ _ => by unfold hit;split <;> simp) hi

omit [Fintype Ω] in
lemma avoid_abs (s : I → Ω) (t : Finset I) (x : Ω) :
    |∏ i ∈ t, avoid (s i) x| ≤ 1 := by
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  unfold avoid hit
  split <;> norm_num


end
end Linnik2.Sieve

end

/- MomentPi -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {Ω : P → Type*} [∀ p, Fintype (Ω p)]

lemma independent (f : (p : P) → Ω p → ℝ) :
    (𝔼 z : ∀ p, Ω p, ∏ p, f p (z p)) = ∏ p, 𝔼 u, f p u := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

lemma joint_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (𝔼 a, ∑ b, f a b) = ∑ b, 𝔼 a, f a b := by
  simp only [expect_eq_sum_div_card,←sum_div]
  rw [sum_comm]

lemma independent_sub {β : Type*} [Fintype β] [Nonempty β] (U : Finset P)
    (f : P → β → ℝ) : (𝔼 y : P → β, ∏ i ∈ U, f i (y i)) = ∏ i ∈ U, 𝔼 x, f i x := by
  have a := independent (Ω:=fun _ : P => β) (fun i x => if i ∈ U then f i x else 1)
  have e (i : P) : (𝔼 x, if i ∈ U then f i x else 1) =
      if i ∈ U then 𝔼 x, f i x else 1 := by
    by_cases h : i ∈ U <;> simp [h]
  simp_rw [e,←prod_filter] at a
  simpa using a


end
end Linnik2.Sieve

end

/- MomentTaylor -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

def tail (x : ℝ) (n : ℕ) := x^n / (n.factorial : ℝ)

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + y*(n+1 : ℝ)*x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (x^(k+1) + y*(k+1 : ℝ)*x^k) * (x+y) := by
        push_cast
        have w : 0 ≤ y*(k+1 : ℝ)*x^k*y := by positivity
        rw [pow_succ x (k+1),pow_succ x k]
        linarith only [w]
      _ ≤ _ := by
        rw [pow_succ (x+y) (k+1)]
        exact mul_le_mul_of_nonneg_right ih (by positivity)

lemma tail_rec {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    tail x (n+1) + y*tail x n ≤ tail (y+x) (n+1) := by
  rw [add_comm y x]
  simp only [tail,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (0:ℝ) < n.factorial := by positivity
  field_simp
  linarith only [tangent hx hy n]

lemma num_rec (m n : ℕ) : ((m:ℝ)+1)^(n+1) + ((m:ℝ)+1)^n ≤ ((m:ℝ)+1+1)^(n+1) := by
  have r : (0:ℝ) ≤ (m:ℝ)+1 := by positivity
  have a := tangent r zero_le_one n
  apply le_trans _ a
  exact add_le_add_right (le_mul_of_one_le_left (by positivity) (by simp)) _


end
end Linnik2.Sieve

end

/- MomentBudget -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [DecidableEq P] {d : P → ℝ} {ε : ℝ}
def budget (d : P → ℝ) (ε : ℝ) (S T : Finset P) (n : ℕ) :=
  ε * (T.card+1 : ℝ)^n + (∏ p ∈ S, d p) * tail (∑ p ∈ T, d p) n

lemma renew_budget (hd : ∀ p, 0 ≤ d p) (hε : 0 ≤ ε) {S T : Finset P} {p : P}
    (a : p ∉ S) (b : p ∉ T) (n : ℕ) :
    budget d ε S T (n+1) + budget d ε (insert p S) T n ≤ budget d ε S (insert p T) (n+1) := by
  unfold budget
  rw [card_insert_of_notMem b,prod_insert a,sum_insert b,Nat.cast_add,Nat.cast_one]
  have hp := mul_le_mul_of_nonneg_left (num_rec T.card n) hε
  have hq := mul_le_mul_of_nonneg_left (tail_rec (sum_nonneg (s:=T) fun i _ => hd i)
    (hd p) n) (prod_nonneg (s:=S) fun i _ => hd i)
  linarith only [hp,hq]


end
end Linnik2.Sieve

end

/- MomentTrial -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {P α β : Type*} [Fintype α] [Fintype β]

structure Trial (P α : Type*) where
  mass : α → ℝ
  block : P → α → ℝ
  nonneg : ∀ z, 0 ≤ mass z
  limit : ∀ p z, 0 ≤ block p z ∧ block p z ≤ 1

namespace Trial
def event (u : Trial P α) (S T : Finset P) :=
  𝔼 z, u.mass z*(∏ p ∈ S, u.block p z)*(∏ p ∈ T, (1-u.block p z))

lemma event_nn (u : Trial P α) (S T : Finset P) : 0 ≤ u.event S T :=
  expect_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (u.nonneg _) (prod_nonneg fun _ _ => (u.limit _ _).1))
    (prod_nonneg fun _ _ => sub_nonneg.mpr (u.limit _ _).2)

lemma event_le (u : Trial P α) (S T : Finset P) : u.event S T ≤ u.event S ∅ := by
  apply expect_le_expect
  intro z _
  rw [prod_empty,mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (u.nonneg _) (prod_nonneg fun _ _ => (u.limit _ _).1))
    (prod_le_one₀ (fun _ _ => sub_nonneg.mpr (u.limit _ _).2)
      (fun _ _ => sub_le_self _ (u.limit _ _).1))

lemma event_rec [DecidableEq P] (u : Trial P α) {S T : Finset P} {p : P}
    (a : p ∉ S) (b : p ∉ T) :
    u.event S (insert p T) = u.event S T - u.event (insert p S) T := by
  unfold event
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun z _ => ?_
  rw [prod_insert a,prod_insert b]
  ring

lemma bridge {u : Trial P α} {v : Trial P β} {S : Finset P} {ε d : ℝ}
    (a : |u.event S ∅ - v.event S ∅| ≤ ε) (b : v.event S ∅ ≤ d) (T : Finset P) :
    |u.event S T - v.event S T| ≤ ε + d := by
  have e := (abs_nonneg _).trans a
  exact abs_le.mpr ⟨by linarith [u.event_nn S T,v.event_le S T],
    by linarith [(abs_le.mp a).2,u.event_le S T,v.event_nn S T]⟩

end Trial


end
end Linnik2.Sieve

end

/- MomentTruncate -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {P α β : Type*} [Fintype α] [Fintype β]
variable {u : Trial P α} {v : Trial P β} {d : P → ℝ} {ε : ℝ} {r : ℕ}

def Compare (u : Trial P α) (v : Trial P β) (d : P → ℝ) (ε : ℝ) (r : ℕ) :=
  ∀ S : Finset P, S.card ≤ r →
    |u.event S ∅ - v.event S ∅| ≤ ε ∧ v.event S ∅ ≤ ∏ p ∈ S, d p

lemma Compare.sieve [DecidableEq P] (h : Compare u v d ε r)
    (hd : ∀ p, 0 ≤ d p) (he : 0 ≤ ε) {S T : Finset P} {n : ℕ} (a : S.card+n ≤ r)
    (b : Disjoint S T) : |u.event S T - v.event S T| ≤ budget d ε S T n := by
  induction T using Finset.induction_on generalizing S n with
  | empty =>
    refine (h S (by omega)).1.trans ?_
    have hw : 0 ≤ ∏ p ∈ S, d p := prod_nonneg fun i _ => hd i
    simp only [budget,card_empty,sum_empty,Nat.cast_zero,zero_add,one_pow,mul_one,tail]
    exact le_add_of_nonneg_right (by positivity)
  | @insert p T hp ih =>
    cases n with
    | zero =>
      obtain ⟨x,y⟩ := h S (by omega)
      simpa [budget,tail] using Trial.bridge x y (insert p T)
    | succ n =>
      obtain ⟨hs,st⟩ := disjoint_insert_right.mp b
      have j := ih a st
      have w := ih (S:=insert p S) (n:=n) (by rw [card_insert_of_notMem hs];omega)
        (disjoint_insert_left.mpr ⟨hp,st⟩)
      rw [Trial.event_rec _ hs hp,Trial.event_rec _ hs hp,sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add j w).trans (renew_budget hd he hs hp n))

theorem Compare.conclusion [Fintype P] (h : Compare u v d ε r)
    (hd : ∀ p, 0 ≤ d p) (he : 0 ≤ ε) :
    |u.event ∅ univ - v.event ∅ univ| ≤
      ε*(Fintype.card P+1 : ℝ)^r + tail (∑ p, d p) r := by
  classical
  simpa [budget] using h.sieve (S:=∅) (T:=univ) (n:=r) hd he (by simp) (by simp)


end
end Linnik2.Sieve

end

/- MomentSign -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I α β : Type*} [Fintype α] [Fintype β]

lemma partial_sum (s : Finset I) (g : α → I → ℝ) :
    (𝔼 x, ∑ t ∈ s, g x t) = ∑ t ∈ s, 𝔼 x, g x t := by
  simp only [expect_eq_sum_div_card,←sum_div]
  rw [sum_comm]

def fragment (m : α → ℝ) (u : α → I → ℝ) (s : Finset I) :=
  𝔼 x, m x * ∏ i ∈ s, u x i

def full [Fintype I] (m : α → ℝ) (u : α → I → ℝ) :=
  𝔼 x, m x * ∏ i, (u x i-1)

variable [Fintype I] [DecidableEq I]

lemma sign (m : α → ℝ) (u : α → I → ℝ) :
    full m u = ∑ t ∈ (univ : Finset I).powerset, (-1 : ℝ)^t.card * fragment m u (univ \ t) := by
  unfold full fragment
  simp_rw [prod_sub _ (fun _ => (1:ℝ)),prod_const_one,mul_one,mul_sum]
  rw [partial_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun _ _ => mul_left_comm _ _ _

lemma whole_error {m : α → ℝ} {u : α → I → ℝ} {l : β → ℝ} {v : β → I → ℝ}
    {ε : ℝ} (h : ∀ s, |fragment m u s - fragment l v s| ≤ ε) :
    |full m u - full l v| ≤ (2:ℝ)^Fintype.card I * ε := by
  rw [sign,sign,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have q : ∑ _ ∈ (univ : Finset I).powerset, ε = (2:ℝ)^Fintype.card I * ε := by
    simp
  rw [←q]
  apply sum_le_sum
  intro t _
  rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h _


end
end Linnik2.Sieve

end

/- MomentThin -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J : Type*} [DecidableEq J] {U : Finset J}

lemma little (f : J → J) (hu : U.Nonempty) :
    ∃ x ∈ U, (U.filter fun j => f j=x).card ≤ 1 := by
  by_contra! h
  have q := sum_lt_sum_of_nonempty hu h
  have eq := sum_fiberwise_eq_sum_filter U U f (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at eq q
  exact q.not_ge (eq.le.trans (card_filter_le _ _))

def Free (f : J → J) (S : Finset J) := ∀ i ∈ S, f i ∈ S → f i=i

lemma thin (f : J → J) (U : Finset J) :
    ∃ S ⊆ U, U.card ≤ 3*S.card ∧ Free f S := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl|hu
    · exact ⟨∅,subset_rfl,by simp,fun _ e => by simp at e⟩
    obtain ⟨x,hx,hc⟩ := little f hu
    let B := insert x (insert (f x) (U.filter fun j => f j=x))
    have c : B.card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ hc)))
    have hxB : x ∈ B := mem_insert_self _ _
    have hV : U \ B ⊂ U := ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub hx)).2 hxB⟩
    obtain ⟨S,hS,a,b⟩ := ih _ hV
    have out (i) (hi : i ∈ S) := (mem_sdiff.mp (hS hi)).2
    have sub := hS.trans hV.1
    refine ⟨insert x S, insert_subset hx sub,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => out _ h hxB)]
      have b' := card_le_card (show U ⊆ U \ B ∪ B from by
        intro i hi
        by_cases p : i ∈ B <;> simp [hi,p])
      have e := card_union_le (U \ B) B
      omega
    intro i hi hfi
    rcases mem_insert.mp hi with rfl|g
    · exact (mem_insert.mp hfi).resolve_right (fun h => out _ h (by simp [B]))
    apply b i g
    exact (mem_insert.mp hfi).resolve_left fun e => out _ g (by simp [B,sub g,e])


end
end Linnik2.Sieve

end

/- MomentRefresh -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [DecidableEq J]

def renew (S : Finset J) (x y : J → β) (i : J) := if i ∈ S then y i else x i

def swapper (S : Finset J) (p : (J → β) × (J → β)) := (renew S p.1 p.2,renew S p.2 p.1)

lemma swapper_inv (S : Finset J) : Function.Involutive (swapper (β:=β) S) := by
  intro p
  ext i <;> by_cases h : i ∈ S <;> simp [swapper,renew,h]

lemma paired {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 x, g x) = 𝔼 a, 𝔼 b, g (a,b) := by
  rw [←univ_product_univ,expect_product]

variable [Fintype J] [Fintype β] [Nonempty β]

lemma refresh (S : Finset J) (g : (J → β) → ℝ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 y, g (renew S x y) := by
  have h : (𝔼 p : (J → β) × (J → β), g (renew S p.1 p.2)) =
        𝔼 p : (J → β) × (J → β), g p.1 :=
    Fintype.expect_equiv (swapper_inv S).toPerm _ _ (fun _ => rfl)
  rw [paired,paired] at h
  simpa only [expect_const univ_nonempty] using h.symm


end
end Linnik2.Sieve

end

/- MomentGraph -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β]
variable {f : J → J} {g : J → β → β → ℝ} {ρ : ℝ}

def Score (f : J → J) (g : J → β → β → ℝ) (ρ : ℝ) :=
  (∀ i u v, 0 ≤ g i u v ∧ g i u v ≤ 1) ∧
  ∀ i v, (𝔼 u, g i u (if f i = i then u else v)) ≤ ρ

lemma Score.free (h : Score f g ρ) {S : Finset J} (a : Free f S) :
    (𝔼 x : J → β, ∏ i ∈ S, g i (x i) (x (f i))) ≤ ρ ^ S.card := by
  rw [refresh S]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=J → β)) (ρ^S.card)]
  refine expect_le_expect fun x _ => ?_
  let w (i : J) (u : β) := g i u (if f i=i then u else x (f i))
  have e (y : J → β) : (∏ i ∈ S, g i (renew S x y i) (renew S x y (f i))) =
      ∏ i ∈ S, w i (y i) := by
    apply prod_congr rfl
    intro i hi
    by_cases d : f i=i
    · simp [renew,w,d,hi]
    simp [renew,w,d,hi,mt (a i hi) d]
  simp_rw [e]
  rw [independent_sub S w,←prod_const]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (h.1 _ _ _).1)
    fun _ _ => h.2 _ _

lemma score_graph {η : ℝ} (h : Score f g (η^3)) (hn : 0 ≤ η) (hb : η ≤ 1) :
    (𝔼 x : J → β, ∏ i, g i (x i) (x (f i))) ≤ η^Fintype.card J := by
  obtain ⟨S,hS,a,b⟩ := thin f univ
  rw [card_univ] at a
  calc
    _ ≤ 𝔼 x : J → β, ∏ i ∈ S, g i (x i) (x (f i)) := by
      refine expect_le_expect fun x _ => ?_
      rw [←prod_sdiff hS]
      exact mul_le_of_le_one_left (prod_nonneg fun _ _ => (h.1 _ _ _).1)
        (prod_le_one₀ (fun _ _ => (h.1 _ _ _).1) (fun _ _ => (h.1 _ _ _).2))
    _ ≤ _ := (h.free b).trans (by rw [←pow_mul]; exact pow_le_pow_of_le_one hn hb a)


end
end Linnik2.Sieve

end

/- MomentWeights -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β]

lemma choices {K : Type*} [Fintype K] (d : J → K → J) (a : J → K → β → β → ℝ)
    {η : ℝ} (hn : 0 ≤ η) (hb : η ≤ 1)
    (ha : ∀ i k x y, 0 ≤ a i k x y ∧ a i k x y ≤ 1)
    (he : ∀ i k y, (𝔼 x, a i k x (if d i k=i then x else y)) ≤ η^3) :
    (𝔼 x : J → β, ∏ i, ∑ k, a i k (x i) (x (d i k))) ≤ (Fintype.card K*η)^Fintype.card J := by
  simp_rw [Fintype.prod_sum]
  rw [joint_sum]
  calc
    _ ≤ ∑ _ : J → K, η^Fintype.card J := by
      refine sum_le_sum fun f _ => ?_
      exact score_graph (f:=fun i => d i (f i)) (g:=fun i => a i (f i))
        ⟨fun _ _ _ => ha _ _ _ _,fun _ _ => he _ _ _⟩ hn hb
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Nat.cast_pow,mul_pow]

lemma scale_average {A : Type*} [Fintype A] (F : A → ℝ) {B : ℝ} (h : ∀ a, |F a| ≤ B)
    [Nonempty A] : |𝔼 a, F a| ≤ B := by
  apply (abs_expect_le _ _).trans
  conv_rhs => rw [←expect_const (univ_nonempty (α:=A)) B]
  exact expect_le_expect fun _ _ => h _


end
end Linnik2.Sieve

end

/- MomentTelescope -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P : Type*} [LinearOrder P]

def leg (y : P → ℝ) (p q : P) := if p=q then y q - 1 else if q<p then y q else 1

lemma telescope (y : P → ℝ) (S : Finset P) :
    (∏ q ∈ S, y q) - 1 = ∑ p ∈ S, ∏ q ∈ S, leg y p q := by
  induction S using induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have d : a ∉ S := fun e => (h a e).false
    rw [prod_insert d,sum_insert d,prod_insert d]
    have wa : ∏ q ∈ S, leg y a q = ∏ q ∈ S, y q :=
      prod_congr rfl fun q hq => by simp [leg,(h q hq).ne.symm,h q hq]
    have wp : (∑ p ∈ S, ∏ q ∈ insert a S, leg y p q) = ∑ p ∈ S, ∏ q ∈ S, leg y p q := by
      refine sum_congr rfl fun p hp => ?_
      rw [prod_insert d]
      simp [leg,(h p hp).ne,(h p hp).not_gt]
    have e : leg y a a = y a - 1 := by simp [leg]
    rw [wa,wp,←ih,e]
    ring

lemma assign [Fintype P] [Fintype I] [DecidableEq I] (y : I → P → ℝ) :
    (∏ i, ((∏ p, y i p)-1)) = ∑ f : I → P, ∏ p, ∏ i, leg (y i) (f i) p := by
  simp_rw [telescope]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_comm


end
end Linnik2.Sieve

end

/- MomentPair -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def Price (s : I → Ω) (w : I → ℝ) : Prop :=
  (∀ i, root Ω ≤ w i) ∧ ∀ i j, j ≠ i → s i = s j → 1 ≤ w i

namespace Price
variable {s : I → Ω} {w : I → ℝ}
omit [DecidableEq Ω] in
lemma nn (h : Price s w) (i : I) : 0 ≤ w i := root_nn.trans (h.1 i)

lemma off (h : Price s w) (i : I) {x : Ω} (a : x ≠ s i) :
    |cent (s i) x| ≤ root Ω * w i := by
  rw [cent_off a,← root_sq,sq]
  exact mul_le_mul_of_nonneg_left (h.1 i) root_nn

lemma basic (h : Price s w) (i : I) {x : Ω} (a : x ≠ s i) :
    |cent (s i) x| ≤ w i := by
  rw [cent_off a]
  exact rate_root.trans (h.1 i)

lemma partner (h : Price s w) (i j : I) (e : j ≠ i) (x : Ω) :
    |cent (s i) x| * |cent (s j) x| ≤ w i*w j := by
  by_cases p : x = s i
  · by_cases q : x = s j
    · have b := h.2 i j e (p.symm.trans q)
      have c := h.2 j i e.symm (q.symm.trans p)
      exact mul_le_mul ((cent_le _ _).trans b) ((cent_le _ _).trans c) (abs_nonneg _) (h.nn _)
    calc
      _ ≤ 1*(root Ω*w j) := mul_le_mul (cent_le _ _) (h.off _ q) (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (h.1 _) (h.nn _)
  by_cases q : x = s j
  · calc
      _ ≤ root Ω*w i*1 := mul_le_mul (h.off _ p) (cent_le _ _) (abs_nonneg _)
        (mul_nonneg root_nn (h.nn _))
      _ ≤ _ := by
        rw [mul_one,mul_comm]
        exact mul_le_mul_of_nonneg_left (h.1 _) (h.nn _)
  exact mul_le_mul (h.basic _ p) (h.basic _ q) (abs_nonneg _) (h.nn _)

lemma single_bound (h : Price s w) (i : I) (B : Finset I) (ex : i ∉ B) (x : Ω) :
    |cent (s i) x * (∏ j ∈ B, avoid (s j) x) - cent (s i) x| ≤
      (∑ j ∈ B, hit (s j) x)*w i := by
  by_cases a : ∃ j ∈ B, x=s j
  · have j := hits_one a
    obtain ⟨b,hb,eq⟩ := a
    have f : ∏ k ∈ B, avoid (s k) x = 0 :=
      prod_eq_zero hb (by simp [avoid,hit,eq])
    rw [f,mul_zero,zero_sub,abs_neg]
    apply le_trans _ (le_mul_of_one_le_left (h.nn _) j)
    by_cases p : x=s i
    · exact (cent_le _ _).trans (h.2 i b (by rintro rfl; contradiction) (p.symm.trans eq))
    exact h.basic _ p
  push Not at a
  have e : ∏ k ∈ B, avoid (s k) x = 1 := prod_eq_one fun k hk => by
    simp [avoid,hit,a k hk]
  rw [e,mul_one,sub_self,abs_zero]
  exact mul_nonneg (hits_nn _ _ _) (h.nn _)
end Price


end
end Linnik2.Sieve

end

/- MomentMany -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

namespace Price
variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {s : I → Ω} {w : I → ℝ} {B C : Finset I}

lemma many (h : Price s w) (hc : 2 ≤ B.card) (x : Ω) :
    (∏ i ∈ B, |cent (s i) x|) ≤ ∏ i ∈ B, w i := by
  classical
  by_cases g : ∀ i ∈ B, |cent (s i) x| ≤ w i
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) g
  push Not at g
  obtain ⟨i,hi,ei⟩ := g
  have p : x = s i := by_contra fun neg => ei.not_ge (h.basic i neg)
  have no (j) (d : j ≠ i) : x ≠ s j := fun e =>
    ei.not_ge ((cent_le _ _).trans (h.2 _ _ d (p.symm.trans e)))
  have hp : 0 < (B.erase i).card := by rw [card_erase_of_mem hi];omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  have d := (mem_erase.mp hj).1
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hi,
    ←mul_prod_erase _ _ hj,←mul_prod_erase _ _ hj,←mul_assoc,←mul_assoc]
  apply mul_le_mul (h.partner _ _ d x) _ (prod_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (h.nn _) (h.nn _))
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha =>
    h.basic _ (no a (mem_erase.mp (mem_erase.mp ha).2).1)

lemma money (h : Price s w) (hc : 2 ≤ B.card) (x : Ω) :
    |∏ i ∈ B, cent (s i) x| ≤ (rate Ω+∑ i ∈ B, hit (s i) x)*(∏ i ∈ B, w i) := by
  rw [abs_prod]
  have hnn : 0 ≤ ∏ i ∈ B, w i := prod_nonneg fun i _ => h.nn i
  by_cases a : ∃ i ∈ B, x = s i
  · exact (h.many hc _).trans (le_mul_of_one_le_left hnn
      (le_add_of_nonneg_of_le rate_nn (hits_one a)))
  push Not at a
  calc
    _ ≤ ∏ i ∈ B, root Ω*w i :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => h.off _ (a i hi)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      apply mul_le_mul_of_nonneg_right _ hnn
      exact (pow_le_pow_of_le_one root_nn root_le hc).trans (by
        rw [root_sq]
        exact le_add_of_nonneg_right (hits_nn _ _ _))

end Price

end
end Linnik2.Sieve

end

/- MomentLocal -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

namespace Price
variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {s : I → Ω} {w : I → ℝ} {B C : Finset I}

lemma one (h : Price s w) (i : I) (ex : i ∉ C) :
    |𝔼 x, cent (s i) x * ∏ j ∈ C, avoid (s j) x| ≤ C.card*rate Ω*w i := by
  have q := expect_le_expect (s:=univ) fun x _ => h.single_bound i C ex x
  rw [←expect_mul,hits_mean] at q
  have r := (abs_expect_le _ _).trans q
  rwa [expect_sub_distrib,cent_mean,sub_zero] at r

lemma several [Nonempty Ω] (h : Price s w) (hc : 2 ≤ B.card) :
    |𝔼 x, (∏ i ∈ B, cent (s i) x) * ∏ j ∈ C, avoid (s j) x| ≤
      (1+B.card : ℝ)*rate Ω*(∏ i ∈ B, w i) := by
  rw [add_mul,one_mul,← hits_mean s,← expect_const (univ_nonempty (α:=Ω)) (rate Ω),
    ←expect_add_distrib,expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (avoid_abs _ _ _)).trans (h.money hc x)

lemma joint [Fintype I] (h : Price s w) (hb : B.Nonempty) (hc : Disjoint B C) :
    |𝔼 x, (∏ i ∈ B, cent (s i) x) * ∏ j ∈ C, avoid (s j) x| ≤
      (1+Fintype.card I : ℝ)*rate Ω*(∏ i ∈ B, w i) := by
  have hp : 1 ≤ B.card := card_pos.mpr hb
  have : Nonempty Ω := ⟨s (Classical.choose hb)⟩
  rcases eq_or_lt_of_le hp with e|e
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e.symm
    simp only [prod_singleton]
    apply (h.one i (disjoint_singleton_left.mp hc)).trans
    gcongr
    · exact h.nn i
    · exact rate_nn
    · exact le_add_of_nonneg_of_le zero_le_one (by exact_mod_cast C.card_le_univ)
  apply (h.several (B:=B) (C:=C) (by omega)).trans
  gcongr
  · exact prod_nonneg fun _ _ => h.nn _
  · exact rate_nn
  · exact B.card_le_univ

end Price


end
end Linnik2.Sieve

end

/- MomentFactor -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {P : Type*} [LinearOrder P] [Fintype I]

def peel (a p : P) (x : ℝ) := if a=p then x - 1 else if p<a then x else 1

lemma peel_eq (a p : P) {c : ℝ} (h : c*(1-rate Ω)=1) (b x : Ω) :
    peel a p (c * avoid b x) =
      (if p ≤ a then c else 1) * (if a=p then cent b x else 1) *
      (if p < a then avoid b x else 1) := by
  rcases lt_trichotomy p a with g|rfl|g
  · simp [peel,g.ne.symm,g,g.le]
  · simp only [peel,ite_true,le_refl,lt_self_iff_false,ite_false,mul_one,cent,avoid]
    linarith
  simp [peel,g.ne,g.not_ge,g.not_gt]

def peelFee (f : I → P) (p : P) (c : ℝ) := ∏ i, if p ≤ f i then c else 1

lemma peelFee_good (f : I → P) (p : P) {c : ℝ} (h : 1 ≤ c) :
    0 ≤ peelFee f p c ∧ peelFee f p c ≤ c^Fintype.card I := by
  have hp (i : I) (_ : i ∈ (univ : Finset I)) : (0:ℝ) ≤ if p ≤ f i then c else 1 := by
    split <;> linarith
  refine ⟨prod_nonneg hp,?_⟩
  simpa only [peelFee,prod_const,card_univ] using
    prod_le_prod₀ hp (g:=fun _ => c) (fun _ _ => by split; exact le_rfl; exact h)

lemma factor (s : I → Ω) (f : I → P) (p : P) {c : ℝ} (h : c*(1-rate Ω)=1) (x : Ω) :
    (∏ i, peel (f i) p (c*avoid (s i) x)) = peelFee f p c *
       ((∏ i ∈ univ.filter (fun i => f i=p), cent (s i) x) *
        ∏ i ∈ univ.filter (fun i => p < f i), avoid (s i) x) := by
  simp_rw [peel_eq _ _ h,prod_mul_distrib,prod_filter,peelFee,mul_assoc]


end
end Linnik2.Sieve

end

/- MomentFee -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {P : Type*} [LinearOrder P] [Fintype I]
variable [Nonempty Ω] {s : I → Ω} {w : I → ℝ}

lemma fee_cond [DecidableEq I] (h : Price s w) (f : I → P) (p : P) :
    |𝔼 x, (∏ i ∈ univ.filter (fun i => f i=p), cent (s i) x) *
       ∏ i ∈ univ.filter (fun i => p < f i), avoid (s i) x| ≤
    (if p ∈ univ.image f then (1+ Fintype.card I : ℝ)*rate Ω else 1) *
      ∏ i ∈ univ.filter (fun i => f i=p), w i := by
  split
  next hp =>
    obtain ⟨i,hi,ei⟩ := mem_image.mp hp
    refine h.joint ⟨i,mem_filter.mpr ⟨hi,ei⟩⟩ ?_
    exact disjoint_left.mpr fun a ha hb =>
      (mem_filter.mp hb).2.ne (mem_filter.mp ha).2.symm
  next hp =>
    have e : univ.filter (fun i => f i=p) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i hi => hp (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)
    simp only [e,prod_empty,one_mul]
    refine (abs_expect_le _ _).trans ?_
    conv_rhs => rw [←expect_const (univ_nonempty (α:=Ω)) (1:ℝ)]
    exact expect_le_expect fun _ _ => avoid_abs _ _ _

lemma fee [DecidableEq I] (h : Price s w) (f : I → P) (p : P)
    {c : ℝ} (hc : 1 ≤ c) (he : c*(1-rate Ω)=1) :
    |𝔼 x, ∏ i, peel (f i) p (c * avoid (s i) x)| ≤
      c^Fintype.card I *
      ((if p ∈ univ.image f then (1+ Fintype.card I : ℝ)*rate Ω else 1) *
        ∏ i ∈ univ.filter (fun i => f i=p), w i) := by
  simp_rw [factor s f p he,←mul_expect]
  obtain ⟨hn,hb⟩ := peelFee_good f p hc
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul hb (fee_cond h f p) (abs_nonneg _) (hn.trans hb)


end
end Linnik2.Sieve

end

/- MomentCharge -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)]

def tax (I : Type*) [Fintype I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] (p : P) :=
  (1+ Fintype.card I : ℝ)*rate (Ω p)

def charge (t : P → ℝ) (f : I → P) := ∏ p ∈ univ.image f, t p

omit [DecidableEq I] in
lemma charge_eq (f : I → P) (w : P → I → ℝ) (t c : P → ℝ) :
    (∏ p, c p ^ Fintype.card I * ((if p ∈ univ.image f then t p else 1) *
          ∏ i ∈ univ.filter (fun i => f i=p), w p i)) =
    (∏ p, c p)^Fintype.card I * (charge t f * ∏ i, w (f i) i) := by
  rw [prod_mul_distrib,prod_mul_distrib,←prod_pow,←prod_filter,filter_mem_eq_inter,
    univ_inter]
  congr 2
  rw [← univ.prod_fiberwise f (fun i => w (f i) i)]
  refine prod_congr rfl fun p _ => prod_congr rfl fun i hi => ?_
  simp only [(mem_filter.mp hi).2]

def lane (s : (p : P) → I → Ω p) (c : P → ℝ) (f : I → P) (p : P) (x : Ω p) :=
  ∏ i, peel (f i) p (c p * avoid (s p i) x)

lemma lane_bound {s : (p : P) → I → Ω p} {c : P → ℝ} {w : P → I → ℝ}
    (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (Ω p))=1)
    (hw : ∀ p, Price (s p) (w p)) (f : I → P) :
    |𝔼 z : ∀ p, Ω p, ∏ p, lane s c f p (z p)| ≤
      (∏ p, c p)^Fintype.card I * (charge (tax I Ω) f * ∏ i, w (f i) i) := by
  rw [independent (lane s c f),abs_prod,←charge_eq]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => fee (hw p) f p (hc p) (he p)


end
end Linnik2.Sieve

end

/- MomentInsert -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P : Type*} [Fintype I] [LinearOrder P] [Fintype P] {t : P → ℝ}

omit [Fintype P] in
lemma charge_nn (ht : ∀ p, 0 ≤ t p) (f : I → P) : 0 ≤ charge t f :=
  prod_nonneg fun i _ => ht i

lemma charge_append (ht : ∀ p, 0 ≤ t p) (f : I → P) :
    (∑ p : P, ∏ q ∈ insert p (univ.image f), t q) ≤
    (Fintype.card I + ∑ p, t p) * charge t f := by
  let S := univ.image f
  calc
    _ ≤ ∑ p, ((if p ∈ S then (1:ℝ) else 0)+t p)*charge t f := by
      apply sum_le_sum
      intro p _
      by_cases hp : p ∈ S
      · rw [insert_eq_of_mem hp,ite_eq_left hp]
        exact le_mul_of_one_le_left (charge_nn ht f) (le_add_of_nonneg_right (ht _))
      rw [prod_insert hp,ite_eq_right hp,zero_add]
      exact le_rfl
    _ ≤ _ := by
      rw [←sum_mul,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (by
        exact_mod_cast (card_image_le.trans (card_univ (α:=I)).le : S.card ≤ Fintype.card I)
        ) _) (charge_nn ht f)

lemma charge_plus [DecidableEq I] (ht : ∀ p, 0 ≤ t p) :
    (∑ f : Option I → P, charge t f) ≤
       (Fintype.card I + ∑ p, t p) * ∑ f : I → P, charge t f := by
  let e : (Option I → P) ≃ P × (I → P) := Equiv.piOptionEquivProd
  rw [←Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm, mul_sum]
  refine sum_le_sum fun f _ => le_trans ?_ (charge_append ht f)
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  unfold charge
  congr 1
  ext q
  simp only [mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨(_|i),eq⟩
    · exact Or.inl eq.symm
    exact Or.inr ⟨i,eq⟩
  rintro (rfl|⟨i,eq⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some i,eq⟩


end
end Linnik2.Sieve

end

/- MomentSum -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

universe u
variable {I : Type u} {P : Type*} [Fintype I] [LinearOrder P] [Fintype P] {t : P → ℝ}

lemma charge_congr {J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    (∑ f : I → P, charge t f) = ∑ g : J → P, charge t g := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl P)) _ _ fun f => ?_
  unfold charge
  congr 1
  ext q
  simp only [mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,by simpa using hi⟩,fun ⟨j,hj⟩ => ⟨e.symm j,hj⟩⟩

lemma charge_fin (ht : ∀ p, 0 ≤ t p) (n : ℕ) :
    (∑ f : Fin n → P, charge t f) ≤ (n + ∑ p, t p)^n := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [charge_congr (finSuccEquiv' 0)]
    apply (charge_plus ht).trans
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,pow_succ']
    have z : 0 ≤ ∑ p, t p := sum_nonneg fun p _ => ht p
    have q : (n : ℝ) + ∑ p, t p ≤ n + 1 + ∑ p, t p := by linarith
    exact mul_le_mul q (le_trans ih (pow_le_pow_left₀ (by positivity) q _))
      (sum_nonneg fun _ _ => charge_nn ht _) (by positivity)

lemma charges [DecidableEq I] (ht : ∀ p, 0 ≤ t p) :
    (∑ f : I → P, charge t f) ≤ (Fintype.card I + ∑ p, t p)^Fintype.card I := by
  rw [charge_congr (Fintype.equivFin I)]
  exact charge_fin ht _


end
end Linnik2.Sieve

end

/- MomentProduct -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)]

def mixed (s : (p : P) → I → Ω p) (c : P → ℝ) (z : (p : P) → Ω p) :=
  ∏ i, ((∏ p, c p * avoid (s p i) (z p))-1)

omit [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] in
lemma mixed_eq (s : (p : P) → I → Ω p) (c : P → ℝ) (z : (p : P) → Ω p) :
    mixed s c z = ∑ f : I → P, ∏ p, lane s c f p (z p) :=
  assign fun i p => c p * avoid (s p i) (z p)

def invoice (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ) (f : I → P) :=
  (∏ p, c p)^Fintype.card I * charge (tax I Ω) f

def cost (I : Type*) [Fintype I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ) :=
  ((∏ p, c p) * (Fintype.card I + ∑ p, tax I Ω p))^Fintype.card I

omit [DecidableEq I] [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)] [LinearOrder P] [Fintype P] in
lemma tax_nn (p : P) : 0 ≤ tax I Ω p := by
  exact mul_nonneg (by positivity) rate_nn

omit [DecidableEq I] [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)] in
lemma invoice_nn {c : P → ℝ} (hc : ∀ p, 1 ≤ c p) (f : I → P) :
    0 ≤ invoice Ω c f := by
  apply mul_nonneg _ (charge_nn (fun _ => tax_nn _) _)
  exact pow_nonneg (prod_nonneg fun _ _ => zero_le_one.trans (hc _)) _

omit [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)] in
lemma total {c : P → ℝ} (hc : ∀ p, 1 ≤ c p) :
    (∑ f : I → P, invoice Ω c f) ≤ cost I Ω c := by
  unfold invoice cost
  rw [←mul_sum,mul_pow]
  exact mul_le_mul_of_nonneg_left (charges tax_nn)
    (pow_nonneg (prod_nonneg fun _ _ => zero_le_one.trans (hc _)) _)

lemma assigned {s : (p : P) → I → Ω p} {c : P → ℝ} {w : P → I → ℝ}
    (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (Ω p))=1)
    (hw : ∀ p, Price (s p) (w p)) :
    |𝔼 z, mixed s c z| ≤ ∑ f : I → P, invoice Ω c f * ∏ i, w (f i) i := by
  simp_rw [mixed_eq]
  rw [joint_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun f _ => ?_
  rw [invoice,mul_assoc]
  exact lane_bound hc he hw f


end
end Linnik2.Sieve

end

/- MomentChoice -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β]
variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]

def target (i : J) : Option (J × E) → J
  | none => i
  | some r => r.1

def ticket (e : E) (s : J × E → β → Ω) (i : J) :
    Option (J × E) → β → β → ℝ
  | none, _, _ => root Ω
  | some r, x, y => if r=(i,e) then 0 else hit (s r y) (s (i,e) x)

def Small (e : E) (s : J × E → β → Ω) (ρ : ℝ) : Prop :=
  root Ω ≤ ρ ∧
  (∀ i b, (𝔼 x, hit b (s (i,e) x)) ≤ ρ) ∧
  ∀ i d, d ≠ e → (𝔼 x, hit (s (i,d) x) (s (i,e) x)) ≤ ρ

omit [Fintype J] [Fintype E] [Fintype β] [Nonempty β] in
lemma ticket_unit (e : E) (s : J × E → β → Ω) (i : J) (k : Option (J × E)) (x y : β) :
    0 ≤ ticket e s i k x y ∧ ticket e s i k x y ≤ 1 := by
  cases k with
  | none => exact ⟨root_nn,root_le⟩
  | some r =>
    rw [ticket]
    split
    · norm_num
    unfold hit
    split <;> norm_num

omit [Fintype J] [Fintype E] in
lemma ticket_mean {e : E} {s : J × E → β → Ω} {ρ : ℝ} (h : Small e s ρ)
    (i : J) (k : Option (J × E)) (y : β) :
    (𝔼 x, ticket e s i k x (if target i k=i then x else y)) ≤ ρ := by
  cases k with
  | none =>
    simp only [ticket,expect_const univ_nonempty]
    exact h.1
  | some r =>
    obtain ⟨j,d⟩ := r
    by_cases g : j=i
    · subst j
      by_cases de : d=e
      · subst d
        simp only [ticket,↓reduceIte,expect_const univ_nonempty]
        exact root_nn.trans h.1
      simpa [ticket,target,de] using h.2.2 i d de
    simpa [ticket,target,g] using h.2.1 i (s (j,d) y)


end
end Linnik2.Sieve

end

/- MomentPay -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β]
variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]

def pay (e : E) (s : J × E → β → Ω) (x : J → β) (r : J × E) :=
  if r.2=e then ∑ k, ticket e s r.1 k (x r.1) (x (target r.1 k)) else 1

omit [Fintype β] [Nonempty β] in
lemma pay_price (e : E) (s : J × E → β → Ω) (x : J → β) :
    Price (fun r => s r (x r.1)) (pay e s x) := by
  have pos (i : J) (k : Option (J × E)) (_ : k ∈ (univ : Finset (Option (J × E)))) :=
    (ticket_unit e s i k (x i) (x (target i k))).1
  constructor
  · rintro ⟨i,d⟩
    by_cases h : d=e
    · subst d
      simp only [pay,↓reduceIte]
      exact single_le_sum (pos i) (mem_univ none)
    simpa only [pay,h,↓reduceIte] using (root_le (Ω:=Ω))
  rintro ⟨i,d⟩ j neq eq
  by_cases h : d=e
  · subst d
    simp only [pay,↓reduceIte]
    have a := single_le_sum (pos i) (mem_univ (some j))
    have u : ticket e s i (some j) (x i) (x (target i (some j))) = 1 := by
      simp only [ticket,target,neq,↓reduceIte,hit,eq]
    exact u.ge.trans a
  simp [pay,h]

variable {P : Type*} {A : P → Type*} [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]

omit [Fintype β] [Nonempty β] in
lemma pay_eq (e : E) (s : (p : P) → J × E → β → A p) (x : J → β) (f : J × E → P) :
    (∏ r, pay e (s (f r)) x r) =
       ∏ i, ∑ k, ticket e (s (f (i,e))) i k (x i) (x (target i k)) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single e]
  · simp [pay]
  · intro d _ h
    simp [pay,h]
  · simp


end
end Linnik2.Sieve

end

/- MomentBound -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β]
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {P : Type*} {A : P → Type*} [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]
variable {e : E} {s : (p : P) → J × E → β → A p} {η : ℝ}

def overhead (J E : Type*) [Fintype J] [Fintype E] (η : ℝ) :=
  (Fintype.card (Option (J × E))*η)^Fintype.card J

lemma pay_mean (hn : 0 ≤ η) (hb : η ≤ 1) (h : ∀ p, Small e (s p) (η^3)) (f : J × E → P) :
    (𝔼 x : J → β, ∏ r, pay e (s (f r)) x r) ≤ overhead J E η := by
  simp_rw [pay_eq]
  exact choices target (fun i => ticket e (s (f (i,e))) i) hn hb
    (fun _ _ _ _ => ticket_unit _ _ _ _ _ _) (fun _ _ _ => ticket_mean (h _) _ _ _)

variable [LinearOrder P] [Fintype P] [∀ p, Nonempty (A p)]

def volume (J E : Type*) [Fintype J] [Fintype E] (A : P → Type*) [∀ p, Fintype (A p)]
    (c : P → ℝ) (η : ℝ) := cost (J × E) A c * overhead J E η

theorem residue_model (hn : 0 ≤ η) (hb : η ≤ 1) (h : ∀ p, Small e (s p) (η^3))
    {c : P → ℝ} (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (A p))=1) :
    (𝔼 x : J → β, |𝔼 z, mixed (fun p r => s p r (x r.1)) c z|) ≤ volume J E A c η := by
  apply (expect_le_expect (s:=univ) fun x _ =>
    assigned hc he (fun p => pay_price e (s p) x)).trans
  rw [joint_sum]
  unfold volume
  have o : 0 ≤ overhead J E η := by unfold overhead;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (total (I:=J × E) hc) o)
  rw [sum_mul]
  apply sum_le_sum
  intro f _
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left (pay_mean hn hb h f) (invoice_nn hc _)


end
end Linnik2.Sieve

end

/- MomentQuad -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup G] [DecidableEq G]
variable {a : ι → G} {ρ : ℝ}

abbrev Quad (ι : Type*) := ι × ι × ι × ι

def edge (d : Fin 4) (x : Quad ι) : ι × ι :=
  ![(x.2.2.1,x.1),(x.2.2.1,x.2.1),(x.2.2.2,x.1),(x.2.2.2,x.2.1)] d

def loc (a : ι → G) (o : Fin 4 → G) (d : Fin 4) (x : Quad ι) :=
  o d + (a (edge d x).1 + a (edge d x).2)

def Diffuse (a : ι → G) (ρ : ℝ) := ∀ b, (𝔼 i, hit b (a i)) ≤ ρ

omit [Nonempty ι] in
lemma Diffuse.affine (h : Diffuse a ρ) (b c d : G) :
    (𝔼 i, hit b (c + (d + a i))) ≤ ρ := by
  simp only [hit,←add_assoc,add_comm (c+d),←eq_sub_iff_add_eq]
  exact h _

lemma Diffuse.pos (h : Diffuse a ρ) (o : Fin 4 → G) (b : G) :
    (𝔼 x, hit b (loc a o 0 x)) ≤ ρ := by
  rw [paired,expect_comm]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι × ι × ι)) ρ]
  exact expect_le_expect fun x _ => h.affine b (o 0) (a x.2.1)

lemma Diffuse.outer (h : Diffuse a ρ) (o : Fin 4 → G) (d : Fin 4)
    (b : ι × ι × ι → G) (e : ∀ x : Quad ι, loc a o d x = b x.2) :
    (𝔼 x, hit (loc a o d x) (loc a o 0 x)) ≤ ρ := by
  simp_rw [e]
  rw [paired,expect_comm]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι × ι × ι)) ρ]
  exact expect_le_expect fun x _ => h.affine (b x) (o 0) (a x.2.1)

lemma Diffuse.inner (h : Diffuse a ρ) (o : Fin 4 → G) :
    (𝔼 x, hit (loc a o 2 x) (loc a o 0 x)) ≤ ρ := by
  rw [paired]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι)) ρ]
  apply expect_le_expect
  intro j _
  rw [paired]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι)) ρ]
  apply expect_le_expect
  intro k _
  rw [paired,expect_comm]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=ι)) ρ]
  apply expect_le_expect
  intro l _
  change (𝔼 i, hit (o 2+(a l+a j)) (o 0+(a i+a j))) ≤ ρ
  simp_rw [add_comm _ (a j)]
  apply Diffuse.affine h


end
end Linnik2.Sieve

end

/- MomentOrbit -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup G] [DecidableEq G]
variable {a : ι → G} {ρ : ℝ}

def track {J : Type*} (a : ι → G) (o : J × Fin 4 → G) (r : J × Fin 4) (x : Quad ι) :=
  loc a (fun d => o (r.1,d)) r.2 x

lemma Diffuse.pin (h : Diffuse a ρ) (o : Fin 4 → G) (d : Fin 4) (e : d ≠ 0) :
    (𝔼 x, hit (loc a o d x) (loc a o 0 x)) ≤ ρ := by
  fin_cases d
  · contradiction
  · exact h.outer o 1 (fun y => o 1+(a y.2.1+a y.1)) (fun _ => rfl)
  · exact h.inner o
  · exact h.outer o 3 (fun y => o 3+(a y.2.2+a y.1)) (fun _ => rfl)

lemma Diffuse.track_small [Fintype G] {J : Type*} (h : Diffuse a ρ) (hr : root G ≤ ρ)
    (o : J × Fin 4 → G) : Small 0 (track a o) ρ :=
  ⟨hr,fun _ _ => h.pos _ _,fun _ _ e => h.pin _ _ e⟩

variable {P J : Type*} [LinearOrder P] [Fintype P] [Fintype J] [DecidableEq J]
variable {A : P → Type*} [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] [∀ p, AddCommGroup (A p)]
variable {b : (p : P) → ι → A p} {η : ℝ} {c : P → ℝ}

def orbit (b : (p : P) → ι → A p) (o : (p : P) → J × Fin 4 → A p)
    (x : J → Quad ι) (p : P) (r : J × Fin 4) :=
  track (b p) (o p) r (x r.1)

lemma orbit_bound (hn : 0 ≤ η) (hb : η ≤ 1)
    (hr : ∀ p, root (A p) ≤ η^3) (ha : ∀ p, Diffuse (b p) (η^3))
    (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (A p))=1)
    (o : (p : P) → J × Fin 4 → A p) :
    (𝔼 x, |𝔼 z, mixed (orbit b o x) c z|) ≤ volume J (Fin 4) A c η :=
  residue_model hn hb (fun p => (ha p).track_small (hr p) (o p)) hc he


end
end Linnik2.Sieve

end

/- MomentCube -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Model
variable {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G]

def onsite (a : ι → G) (x : Quad ι) (d : Fin 4) := a (edge d x).1 + a (edge d x).2

omit [Fintype G] in
lemma expand4 (a : ι → G) (Y : G → ℝ) (z : G) :
    Model.box (tile a Y z) = 𝔼 x, ∏ d, Y (z-onsite a x d) := by
  simp only [Model.box,gram,tile,sq_exp]
  rw [paired]
  refine expect_congr rfl fun j _ => ?_
  rw [paired]
  refine expect_congr rfl fun k _ => ?_
  rw [paired]
  refine expect_congr rfl fun i _ => expect_congr rfl fun l _ => ?_
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,onsite,edge,Matrix.cons_val_zero,
    Matrix.cons_val_succ,mul_one,sub_add_eq_sub_sub]
  ring

abbrev Chart (m : ℕ) := Fin m × Fin 4

def table {m : ℕ} (a : ι → G) (x : Fin m → Quad ι) (r : Chart m) :=
  onsite a (x r.1) r.2

def centered {I : Type*} [Fintype I] (u : I → G) (Y : G → ℝ) :=
  𝔼 z, ∏ i, (Y (z-u i)-1)

lemma expansion (a : ι → G) (Y : G → ℝ) (m : ℕ) :
    moment a (Y-1) m = 𝔼 x : Fin m → Quad ι, centered (table a x) Y := by
  have e : Fintype.piFinset (fun _ : Fin m => (univ : Finset (Quad ι))) = univ := by
    ext; simp
  unfold moment centered
  simp_rw [expand4,expect_pow,e,Pi.sub_apply,Pi.one_apply,Fintype.prod_prod_type]
  rw [expect_comm]
  rfl


end
end Linnik2.Sieve

end

/- MomentBan -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [DecidableEq Ω]

def ban (S : Finset I) (s : I → Ω) (x : Ω) := 1 - ∏ i ∈ S, avoid (s i) x

lemma safe (S : Finset I) (s : I → Ω) (x : Ω) :
    (∏ i ∈ S, avoid (s i) x) = 0 ∨ (∏ i ∈ S, avoid (s i) x) = 1 := by
  by_cases h : ∃ i ∈ S, x=s i
  · obtain ⟨i,hi,eq⟩ := h
    exact Or.inl (prod_eq_zero hi (by simp [avoid,hit,eq]))
  push Not at h
  exact Or.inr (prod_eq_one fun i hi => by simp [avoid,hit,h i hi])

lemma ban_unit (S : Finset I) (s : I → Ω) (x : Ω) :
    0 ≤ ban S s x ∧ ban S s x ≤ 1 := by
  unfold ban
  rcases safe S s x with a|a <;> norm_num [a]

lemma ban_le (S : Finset I) (s : I → Ω) (x : Ω) :
    ban S s x ≤ ∑ i ∈ S, hit (s i) x := by
  by_cases h : ∃ i ∈ S, x=s i
  · exact (ban_unit _ _ _).2.trans (hits_one h)
  push Not at h
  have w : ∏ i ∈ S, avoid (s i) x = 1 :=
    prod_eq_one fun i hi => by simp [avoid,hit,h i hi]
  rw [ban,w,sub_self]
  exact hits_nn _ _ _

lemma ban_avg [Fintype I] [Fintype Ω] (S : Finset I) (s : I → Ω) :
    (𝔼 x, ban S s x) ≤ Fintype.card I * rate Ω := by
  apply (expect_le_expect (s:=univ) fun x _ => ban_le S s x).trans
  rw [hits_mean]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) rate_nn


end
end Linnik2.Sieve

end

/- MomentMesh -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]

abbrev Space (Ω : P → Type*) := (p : P) → Ω p
abbrev Sites (I : Type*) (Ω : P → Type*) := (p : P) → I → Ω p

def test (s : Sites I Ω) (m : α → ℝ) (hm : ∀ x, 0 ≤ m x)
    (a : α → Space Ω) (S : Finset I) : Trial P α :=
  ⟨m, fun p x => ban S (s p) (a x p),hm,fun _ _ => ban_unit _ _ _⟩

def screen [Fintype P] (s : Sites I Ω) (c : P → ℝ) (a : α → Space Ω) (x : α) (i : I) :=
  ∏ p, c p * avoid (s p i) (a x p)

lemma at_zero [Fintype α] (s : Sites I Ω) (m : α → ℝ) (hm : ∀ x, 0 ≤ m x)
    (a : α → Space Ω) (S : Finset I) (T : Finset P) :
    (test s m hm a S).event T ∅ = 𝔼 x, m x*∏ p ∈ T, ban S (s p) (a x p) := by
  simp [Trial.event,test]

lemma screen_fragment [Fintype P] [Fintype α] (s : Sites I Ω) (c : P → ℝ)
    (m : α → ℝ) (hm : ∀ x, 0 ≤ m x) (a : α → Space Ω) (S : Finset I) :
    fragment m (screen s c a) S = (∏ p, c p)^S.card * (test s m hm a S).event ∅ univ := by
  simp only [fragment,screen,Trial.event,test,prod_empty,mul_one,ban,sub_sub_cancel,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [prod_mul_distrib,prod_const]
  rw [prod_comm]
  ring


end
end Linnik2.Sieve

end

/- MomentReference -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]
variable [Fintype P] [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)]

omit [∀ p, DecidableEq (Ω p)] in
lemma subind (T : Finset P) (f : (p : P) → Ω p → ℝ) :
    (𝔼 z : Space Ω, ∏ p ∈ T, f p (z p)) = ∏ p ∈ T, 𝔼 x, f p x := by
  have a := independent (Ω:=Ω) (fun i x => if i ∈ T then f i x else 1)
  have e (i : P) : (𝔼 x, if i ∈ T then f i x else 1) =
      if i ∈ T then 𝔼 x, f i x else 1 := by
    by_cases h : i ∈ T <;> simp [h]
  simp_rw [e,←prod_filter] at a
  simpa using a

lemma reference (s : Sites I Ω) (w : ℝ) (hw : 0 ≤ w) (S : Finset I) (T : Finset P) :
    (test s (fun _ : Space Ω => w) (fun _ => hw) id S).event T ∅ =
    w * ∏ p ∈ T, 𝔼 x, ban S (s p) x := by
  rw [at_zero,←mul_expect]
  exact congrArg (w * ·) (subind T (fun p => ban S (s p)))

lemma ref_small [Fintype I] (s : Sites I Ω) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (S : Finset I) (T : Finset P) :
    (test s (fun _ : Space Ω => w) (fun _ => hw) id S).event T ∅ ≤
    ∏ p ∈ T, (Fintype.card I : ℝ) * rate (Ω p) := by
  rw [reference]
  have a (p : P) (_ : p ∈ T) : 0 ≤ 𝔼 x, ban S (s p) x :=
    expect_nonneg fun _ _ => (ban_unit _ _ _).1
  exact (mul_le_of_le_one_left (prod_nonneg a) hw').trans
    (prod_le_prod₀ a fun _ _ => ban_avg _ _)


end
end Linnik2.Sieve

end

/- MomentCompare -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]
variable [Fintype P] [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [Fintype α] [Fintype I]
variable {m : α → ℝ} {w ε : ℝ} {r : ℕ} {a : α → Space Ω} {c : P → ℝ}

def Tests (a : α → Space Ω) (m : α → ℝ) (w ε : ℝ) (r : ℕ) :=
  ∀ T : Finset P, T.card ≤ r → ∀ f : (p : P) → Ω p → ℝ,
  (∀ p z, 0 ≤ f p z ∧ f p z ≤ 1) →
  |(𝔼 x, m x*∏ p ∈ T, f p (a x p))-w*∏ p ∈ T, 𝔼 z, f p z| ≤ ε

def cut (I : Type*) [Fintype I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] (ε : ℝ) (r : ℕ) :=
  ε*(Fintype.card P+1 : ℝ)^r + tail (∑ p, (Fintype.card I : ℝ)*rate (Ω p)) r

lemma Tests.cut_bound (h : Tests a m w ε r) (hm : ∀ x, 0 ≤ m x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (he : 0 ≤ ε) (s : Sites I Ω) (S : Finset I) :
    |(test s m hm a S).event ∅ univ -
      (test s (fun _ : Space Ω => w) (fun _ => hw) id S).event ∅ univ| ≤ cut I Ω ε r := by
  refine Compare.conclusion (d:=fun p => (Fintype.card I : ℝ)*rate (Ω p)) ?_
    (fun _ => mul_nonneg (by positivity) rate_nn) he
  intro T hT
  refine ⟨?_,ref_small _ _ _ hw' _ _⟩
  rw [at_zero,reference]
  exact h T hT (fun p => ban S (s p)) fun _ _ => ban_unit _ _ _

omit [LinearOrder P] [∀ p, DecidableEq (Ω p)] [∀ p, Nonempty (Ω p)] in
lemma cut_nn (he : 0 ≤ ε) : 0 ≤ cut I Ω ε r := by
  have v : 0 ≤ ∑ p, (Fintype.card I : ℝ)*rate (Ω p) :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) rate_nn
  unfold cut tail
  positivity

lemma Tests.part (h : Tests a m w ε r) (hm : ∀ x, 0 ≤ m x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (he : 0 ≤ ε) (s : Sites I Ω) (S : Finset I) (hc : ∀ p, 1 ≤ c p) :
    |fragment m (screen s c a) S - fragment (fun _ => w) (screen s c id) S| ≤
    (∏ p, c p)^Fintype.card I * cut I Ω ε r := by
  have g : 1 ≤ ∏ p, c p := one_le_prod₀ fun i _ => hc i
  rw [screen_fragment _ _ _ hm, screen_fragment _ _ _ (fun _ => hw), ←mul_sub,abs_mul,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans g) _)]
  exact mul_le_mul (pow_le_pow_right₀ g S.card_le_univ) (h.cut_bound hm hw hw' he _ _)
    (abs_nonneg _) (pow_nonneg (zero_le_one.trans g) _)


end
end Linnik2.Sieve

end

/- MomentWindow -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]
variable [Fintype P] [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [Fintype α] [Fintype I]
variable {m : α → ℝ} {w ε : ℝ} {r : ℕ} {a : α → Space Ω} {c : P → ℝ}

def errorTerm (I : Type*) [Fintype I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ)
    (ε : ℝ) (r : ℕ) := (2:ℝ)^Fintype.card I * ((∏ p, c p)^Fintype.card I * cut I Ω ε r)

lemma Tests.through [DecidableEq I] (h : Tests a m w ε r)
    (hm : ∀ x, 0 ≤ m x) (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 ≤ ε) (s : Sites I Ω)
    (hc : ∀ p, 1 ≤ c p) :
    |full m (screen s c a)| ≤ |𝔼 z, mixed s c z| + errorTerm I Ω c ε r := by
  have b := whole_error (fun S => h.part hm hw hw' he s S hc)
  have j : full (fun _ => w) (screen s c id) = w * 𝔼 z, mixed s c z := by
    rw [mul_expect]; rfl
  rw [j] at b
  have q := abs_add_le (full m (screen s c a)-w*(𝔼 z, mixed s c z)) (w*𝔼 z, mixed s c z)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hw] at q
  rw [add_comm]
  exact q.trans (add_le_add b (mul_le_of_le_one_left (abs_nonneg _) hw'))

omit [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] in
lemma on_window {u : α → I → ℝ} {s : Sites I Ω}
    (h : ∀ x, m x ≠ 0 → ∀ i, u x i = screen s c a x i) :
    full m u = full m (screen s c a) := by
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : m x=0
  · simp [hx]
  exact congrArg (m x * ·) (prod_congr rfl fun i _ => by rw [h x hx i])


end
end Linnik2.Sieve

end

/- MomentSplit -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]
variable [Fintype P] [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [Fintype α] [Fintype I]
variable {m : α → ℝ} {w ε : ℝ} {r : ℕ} {a : α → Space Ω} {c : P → ℝ}
variable {K : Type*} [Fintype K]

def Splice (s : K → Sites I Ω) (c : P → ℝ) (a : α → Space Ω)
    (u : α → I → ℝ) (ε : ℝ) (r : ℕ) : Prop :=
  ∃ m : K → α → ℝ, (∀ x, ∑ k, m k x = 1) ∧ ∀ k, (∀ x, 0 ≤ m k x) ∧
    (∃ w, 0 ≤ w ∧ w ≤ 1 ∧ Tests a (m k) w ε r) ∧
    ∀ x, m k x ≠ 0 → ∀ i, u x i = screen (s k) c a x i

lemma Splice.bound [DecidableEq I] {s : K → Sites I Ω} {u : α → I → ℝ}
    (h : Splice s c a u ε r) (he : 0 ≤ ε) (hc : ∀ p, 1 ≤ c p) :
    (𝔼 x, ∏ i, (u x i-1)) ≤ ∑ k, (|𝔼 z, mixed (s k) c z| + errorTerm I Ω c ε r) := by
  obtain ⟨m,hm,g⟩ := h
  have eq : (𝔼 x, ∏ i, (u x i-1)) = ∑ k, full (m k) u := by
    unfold full
    rw [←joint_sum]
    simp_rw [←sum_mul,hm,one_mul]
  rw [eq]
  apply sum_le_sum
  intro k _
  obtain ⟨p,⟨y,l,v,t⟩,e⟩ := g k
  rw [on_window e]
  exact (le_abs_self _).trans (t.through p l v he (s k) hc)


end
end Linnik2.Sieve

end

/- MomentCombine -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Model
variable {ι G P K : Type*} [Nonempty ι] [Fintype ι] [Fintype G] [AddCommGroup G]
variable [Fintype P] [LinearOrder P] [Fintype K] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, DecidableEq (Ω p)] [∀ p, AddCommGroup (Ω p)]
variable {a : ι → G} {b : (p : P) → ι → Ω p} {c : P → ℝ} {Y : G → ℝ} {η ε : ℝ} {m r : ℕ}

def ceilingBound (K : Type*) [Fintype K] (Ω : P → Type*) [∀ p, Fintype (Ω p)]
    (c : P → ℝ) (m r : ℕ) (η ε : ℝ) :=
  Fintype.card K * (volume (Fin m) (Fin 4) Ω c η + errorTerm (Chart m) Ω c ε r)

theorem combine (hn : 0 ≤ η) (hb : η ≤ 1) (he : 0 ≤ ε)
    (hr : ∀ p, root (Ω p) ≤ η^3) (ha : ∀ p, Diffuse (b p) (η^3))
    (hc : ∀ p, 1 ≤ c p) (hform : ∀ p, c p*(1-rate (Ω p))=1)
    (o : K → Sites (Chart m) Ω) (g : G → Space Ω)
    (h : ∀ x : Fin m → Quad ι, Splice (fun k => orbit b (o k) x) c g
      (fun z i => Y (z-table a x i)) ε r) :
    moment a (Y-1) m ≤ ceilingBound K Ω c m r η ε := by
  rw [expansion]
  apply (expect_le_expect (s:=univ) fun x _ => (h x).bound he hc).trans
  rw [joint_sum]
  unfold ceilingBound
  rw [←card_univ,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add_left (orbit_bound hn hb hr ha hc hform (o k)) _


end
end Linnik2.Sieve

end

/- StepAlgebra -/
section
/-! A finite Abel bound for sums with a slowly varying coefficient. -/
namespace Linnik2.Step
open Finset

theorem abel_bound (u w v : ℕ → ℝ) {H : ℕ}
    (uz : u 0 = 0) (vz : v 0 = 0) (p : 0 < H)
    (bd : ∀ j < H, |w j| ≤ 1)
    (ch : ∀ j, j+1 < H → |w (j+1) - w j| ≤ 1 / H)
    (up : ∀ j < H, v (j+1) - v j = w j * (u (j+1) - u j)) :
    |v H| ≤ |u H| + (1/(H:ℝ)) * ∑ j ∈ range H, |u j| := by
  have ext (x : ℕ) (h : x ≤ H) :
      |v x - w (x-1) * u x| ≤ (1/(H:ℝ)) * ∑ j ∈ range x, |u j| := by
    induction x with
    | zero => simp [uz,vz]
    | succ x ih =>
      have z := up x h
      have t := ih (by omega)
      have J : |w x - w (x-1)| ≤ 1 / (H : ℝ) := by
        cases x with
        | zero => simp
        | succ j => exact ch j h
      rw [sum_range_succ, mul_add]
      have e : v (x+1) - w (x+1-1) * u (x+1) =
          (v x - w (x-1) * u x) - (w x - w (x-1)) * u x := by
        rw [Nat.add_sub_cancel]
        linarith only [z]
      rw [e]
      exact (abs_sub _ _).trans (add_le_add t
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right J (abs_nonneg _))))
  have b : |w (H-1) * u H| ≤ |u H| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bd _ (by omega))
  calc
    _ = |w (H-1) * u H + (v H - w (H-1) * u H)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add b (ext H le_rfl))

theorem abel_square (u w v : ℕ → ℝ) {H : ℕ}
    (uz : u 0 = 0) (vz : v 0 = 0) (p : 0 < H)
    (bd : ∀ j < H, |w j| ≤ 1)
    (ch : ∀ j, j+1 < H → |w (j+1) - w j| ≤ 1 / H)
    (up : ∀ j < H, v (j+1) - v j = w j * (u (j+1) - u j)) :
    v H ^ 2 ≤ 2 * u H ^ 2 + 2 / (H:ℝ) * ∑ j ∈ range H, u j ^ 2 := by
  have nn : 0 < (H:ℝ) := by positivity
  let b := 1 / (H:ℝ) * ∑ j ∈ range H, |u j|
  have J : b ^ 2 ≤ (1/(H:ℝ)) * ∑ j ∈ range H, u j ^ 2 := by
    have cs : (∑ j ∈ range H, |u j|)^2 ≤ ((range H).card : ℝ) * ∑ j ∈ range H, |u j|^2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [card_range,sq_abs] at cs
    rw [show b ^ 2 = (1/(H:ℝ))^2 * (∑ j ∈ range H, |u j|)^2 from mul_pow _ _ _]
    refine (mul_le_mul_of_nonneg_left cs (by positivity : (0:ℝ) ≤ (1/H)^2)).trans_eq ?_
    field_simp
  have e := pow_le_pow_left₀ (abs_nonneg _) (abel_bound u w v uz vz p bd ch up) 2
  change |v H|^2 ≤ (|u H| + b)^2 at e
  rw [← sq_abs (u H),← sq_abs (v H)]
  rw [show 2 / (H:ℝ) = 2 * (1/H) by ring]
  linarith only [e, J, sq_nonneg (|u H| - b)]

end Linnik2.Step

end

/- StepWindow -/
section
/-! Interior residue windows with a slowly varying cutoff. -/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance

theorem point_index {d s j n : ℕ} [NeZero d] (r : ZMod d) (a : n + d*j ≤ s)
    (b : s < n + d*(j+1)) (e : (n : ZMod d) = r) :
    n = s - d*j - ((s:ZMod d)-r).val := by
  have m : ((s:ZMod d)-r) = ((s - (n + d*j) : ℕ) : ZMod d) := by
    rw [Nat.cast_sub a,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,e]
  have h : s - (n + d*j) < d := by rw [Nat.mul_succ] at b; omega
  rw [m,ZMod.val_natCast_of_lt h]
  omega

theorem window_zero (N d s : ℕ) (f : ℕ → ℝ) (r : ZMod d) :
    window N d 0 f s r = 0 := by
  apply sum_eq_zero
  intro n _
  simp only [Nat.mul_zero,Nat.add_zero,ite_eq_right_iff]
  rintro ⟨a,b,_⟩
  omega

theorem window_next (N d s j : ℕ) [NeZero d] (w f : ℕ → ℝ) (r : ZMod d) :
    window N d (j+1) (w*f) s r - window N d j (w*f) s r =
      w (s - d*j - ((s:ZMod d)-r).val) *
        (window N d (j+1) f s r - window N d j f s r) := by
  unfold window
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro n _
  by_cases a : n ≤ s ∧ s < n + d*(j+1) ∧ (n:ZMod d)=r
  · by_cases b : n ≤ s ∧ s < n + d*j ∧ (n:ZMod d)=r
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_left b,ite_eq_left b,sub_self,sub_self,mul_zero]
    have h : n + d*j ≤ s := le_of_not_gt fun h => b ⟨a.1,h,a.2.2⟩
    rw [ite_eq_left a,ite_eq_left a,ite_eq_right b,ite_eq_right b,sub_zero,sub_zero,
      ← point_index r h a.2.1 a.2.2]
    rfl
  have b : ¬ (n ≤ s ∧ s < n + d*j ∧ (n:ZMod d)=r) := by
    intro g
    apply a
    rw [Nat.mul_succ]
    exact ⟨g.1,by omega,g.2.2⟩
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right b,ite_eq_right b,sub_zero,mul_zero]

def Taper (X : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, |w n| ≤ 1) ∧ (∀ n, w n ≠ 0 → X ≤ n ∧ 2*n ≤ 3*X) ∧
  ∀ n m, n ≤ m → |w n - w m| * (X:ℝ) ≤ 100 * ((m:ℝ) - n)

theorem window_sq {X d H : ℕ} [NeZero d] (pos : 0 < H) (fit : 100*(d*H) ≤ X)
    {w : ℕ → ℝ} (hw : Taper X w) (f : ℕ → ℝ) (s : ℕ) (r : ZMod d) :
    window (2*X) d H (w*f) s r ^ 2 ≤ 2 * window (2*X) d H f s r ^ 2 +
      2/(H:ℝ) * ∑ j ∈ range H, window (2*X) d j f s r ^ 2 := by
  let k (j : ℕ) := s - d*j - ((s:ZMod d) - r).val
  have a (j : ℕ) (_h : j+1 < H) : |w (k (j+1)) - w (k j)| ≤ 1 / (H:ℝ) := by
    have v : k (j+1) ≤ k j ∧ k j ≤ k (j+1) + d := by
      unfold k
      rw [Nat.mul_succ]
      omega
    have b := hw.2.2 _ _ v.1
    have t : (k j:ℝ) ≤ k (j+1) + (d:ℝ) := by exact_mod_cast v.2
    have p : (0:ℝ)<d := Nat.cast_pos.mpr (NeZero.pos d)
    have l : 100*((d:ℝ)*H) ≤ X := by exact_mod_cast fit
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<100*d by positivity)
    linarith only [t,b,mul_le_mul_of_nonneg_left l (abs_nonneg (w (k (j+1))-w (k j)))]
  exact abel_square (fun j => window (2*X) d j f s r) (fun j => w (k j))
    (fun j => window (2*X) d j (w*f) s r) (window_zero ..) (window_zero ..) pos
    (fun j _ => hw.1 _) a (fun j _ => window_next ..)

end Linnik2.Step

end

/- StepCenter -/
section
/-!
Interior character windows. The four private discretization lemmas below
are adapted from LinnikK3GrhOutsideL2Mass.CharacterWindows, lines 200–312.
We use a single block, retaining the two logarithms in the local estimate.
-/
namespace Linnik2.Step
open LinnikK3Outside.SteppedVariance GoldbachProgression GoldbachSmoothing Finset MeasureTheory
open scoped Interval
noncomputable section

private def selbergWindow {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (z : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + (h : ℝ) then centered χ n else 0

private lemma selbergWindow_int {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖selbergWindow χ X h z‖ ^ 2) volume a b := by
  have hm : Measurable (selbergWindow χ X h) := by
    unfold selbergWindow
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const)))
        measurable_const measurable_const
  refine (intervalIntegrable_const (c := (∑ n ∈ Icc 1 (4 * X), ‖centered χ n‖) ^ 2)).mono_fun'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by split_ifs <;> simp)

private lemma selbergWindow_cell {d : ℕ} (χ : DirichletCharacter ℂ d) {N X h s : ℕ}
    (hhs : h ≤ s) (hsN : s ≤ N) (hsX : s ≤ 4 * X)
    {z : ℝ} (hz : z ∈ Set.Ico ((s : ℝ) - h) ((s : ℝ) - h + 1)) :
    selbergWindow χ X h z = charWindow χ N h s := by
  unfold selbergWindow charWindow
  rw [min_eq_left hsN, ← sum_filter]
  congr 1
  ext n
  have hcast : ((s - h : ℕ) : ℝ) = (s : ℝ) - h := Nat.cast_sub hhs
  have hlow : z < (n : ℝ) ↔ s - h < n := by
    constructor
    · intro hn
      have hr : ((s - h : ℕ) : ℝ) < n := by rw [hcast]; linarith [hz.1]
      exact_mod_cast hr
    · intro hn
      have hs : s - h + 1 ≤ n := by omega
      have hr : (s : ℝ) - h + 1 ≤ n := by
        rw [← hcast, ← Nat.cast_add_one]
        exact_mod_cast hs
      linarith [hz.2]
  have hhi : (n : ℝ) ≤ z + h ↔ n ≤ s := by
    constructor
    · intro hn
      have ht : (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith [hz.2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast ht)
    · intro hn
      have ht : (n : ℝ) ≤ s := by exact_mod_cast hn
      linarith [hz.1]
  simp only [mem_filter, mem_Icc, mem_Ioc, hlow, hhi]
  omega

private lemma discrete_block {C : ℝ} (hC : 0 < C) {N X h U d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hXN : X ≤ N) (hXU : X ≤ U)
    (hUN : U ≤ N + 1) (hUX : U ≤ 2 * X) (hh : 0 < h) (hhX : 100 * h ≤ X)
    (hSel : (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
      C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2) :
    ∑ s ∈ Ico X U, ‖charWindow χ N h s‖ ^ 2 ≤
      C * (h : ℝ) * (N : ℝ) * logScale N ^ 2 := by
  have hXpos : 0 < X := by omega
  let a (s : ℕ) : ℝ := (s : ℝ) - h
  let f (z : ℝ) : ℝ := ‖selbergWindow χ X h z‖ ^ 2
  have hcell : ∀ s ∈ Ico X U, (∫ z in a s..a (s + 1), f z) = ‖charWindow χ N h s‖ ^ 2 := by
    intro s hs
    have ⟨h1, h2⟩ := mem_Ico.mp hs
    have ha : a s ≤ a (s + 1) := by dsimp [a]; push_cast; linarith
    rw [intervalIntegral.integral_of_le ha, ← integral_Ico_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => ‖charWindow χ N h s‖ ^ 2) (fun z hz => ?_)]
    · rw [setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ha), smul_eq_mul]
      have he : a (s + 1) - a s = 1 := by dsimp [a]; push_cast; ring
      rw [he, one_mul]
    · change ‖selbergWindow χ X h z‖ ^ 2 = _
      apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
      refine selbergWindow_cell χ (by omega) (by omega) (by omega) ?_
      simpa only [a, Nat.cast_add, Nat.cast_one, add_sub_right_comm] using hz
  calc
    _ = ∑ s ∈ Ico X U, ∫ z in a s..a (s + 1), f z := sum_congr rfl fun s hs => (hcell s hs).symm
    _ = ∫ z in a X..a U, f z :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hXU (fun _ _ => selbergWindow_int χ X h _ _)
    _ ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), f z := by
      have h1 : (X : ℝ) / 8 ≤ a X := by
        have ht : 100 * (h : ℝ) ≤ X := by exact_mod_cast hhX
        dsimp [a]
        linarith
      have h2 : a U ≤ 2 * (X : ℝ) := by
        have ht : (U : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hUX
        dsimp [a]
        linarith [Nat.cast_nonneg (α := ℝ) h]
      have ha : a X ≤ a U := by dsimp [a]; exact sub_le_sub_right (by exact_mod_cast hXU) _
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) X] : (X : ℝ) / 8 ≤ 2 * (X : ℝ))]
      exact setIntegral_mono_set (selbergWindow_int χ X h _ _).1
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => ⟨h1.trans_lt ht.1, ht.2.trans h2⟩)
    _ ≤ _ := hSel.trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hXN) (by positivity))
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hXpos)) (log_le_logScale hXpos hXN) 2)
      (sq_nonneg _) (by positivity)

private lemma localSelberg (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1000 ≤ X → d ≤ X → 0 < h → 100 * h ≤ X →
      (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
        C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := selberg_imprimitive_unweighted_L2 hGRH
  refine ⟨C, hC, ?_⟩
  intro X d H _ χ hX hd hH hHX
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHX' : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have hh' : 100 * (H : ℝ) ≤ X := by exact_mod_cast hHX
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have he := h X d χ (H : ℝ) (H : ℝ) hX hd hH' hHX' (Nat.cast_nonneg _) le_rfl
  by_cases hc : χ = 1
  · simpa only [selbergWindow, centered, ite_eq_left hc] using he
  · simpa only [selbergWindow, centered, ite_eq_right hc] using he

theorem interior (g : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X d h : ℕ, ∀ [NeZero d] (χ : DirichletCharacter ℂ d),
      1000 ≤ X → d ≤ X → 0 < h → 100*h ≤ X →
      ∑ s ∈ Ico X (2*X), ‖charWindow χ (2*X) h s‖ ^ 2 ≤
        C * (h:ℝ) * ((2*X:ℕ):ℝ) * logScale (2*X) ^ 2 := by
  obtain ⟨C, c, t⟩ := localSelberg g
  refine ⟨C, c, ?_⟩
  intro X d h _ χ hx hd hp hh
  exact discrete_block c χ (by omega) (by omega) (by omega) le_rfl hp hh
    (t X d h χ hx hd hp hh)

end
end Linnik2.Step

end

/- StepPay -/
section
/-! Charge the complete interior windows at every sublength to a common budget.
The character projection is the one in K3's stepped variance proof. -/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def tile (X d j : ℕ) [NeZero d] (f : ℕ → ℝ) :=
  ∑ s ∈ Ico X (2*X), ∑ r : ZMod d, window (2*X) d j f s r ^ 2

theorem payoff {C L X d H r w W : ℝ}
    (x : 0 < X) (p : 0 < d) (h : 1 ≤ H) (l : L^2 ≤ d*H)
    (rr : 0 ≤ r) (lr : r ≤ 2*L) (nw : 0 ≤ w) (up : w ≤ L)
    (a : W ≤ 3 * (C * (d*H) * (2*X) * L^2) +
      X * (3*d*r^2 + 48*w^4)) :
    W ≤ (6*C+60)*X*(d*H)*L^2 := by
  have r2 := pow_le_pow_left₀ rr lr 2
  have v : w^4 ≤ d*H*L^2 := by
    refine (pow_le_pow_left₀ nw up 4).trans ?_
    rw [show L^4 = L^2*L^2 by ring]
    exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  have r3 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ X*d by positivity)
  have t : X*d*L^2 ≤ X*d*H*L^2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h) (sq_nonneg _)
  linarith only [a,r3,t,mul_le_mul_of_nonneg_left v x.le]

theorem ratio {X d : ℕ} (hd : 0 < d) (dx : d ≤ 2*X) :
    (d:ℝ)/(d.totient:ℝ) ≤ 2*logScale (2*X) := by
  have a : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have b : 1 + Real.log (d:ℝ) ≤ logScale (2*X) := by
    have x : (1:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast hd.trans_le dx
    have z : (d:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast dx
    unfold logScale
    exact add_le_add_right (Real.log_le_log (by positivity) (by nlinarith)) _
  have y : Real.log (d:ℝ) / Real.log 2 ≤ 2 * Real.log d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left a (Real.log_natCast_nonneg d)]
  exact (totient_ratio_le d hd).trans (by linarith)

theorem tile_control (g : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d H : ℕ) [NeZero d],
      1000 ≤ X → 0 < H → 100*(d*H) ≤ X → logScale (2*X)^2 ≤ (d:ℝ)*H →
      ∀ j ≤ H, tile X d j (errorCoeff d) ≤ C * X * ((d:ℝ)*H) * logScale (2*X)^2 := by
  obtain ⟨C,c,t⟩ := interior g
  refine ⟨6*C+60,by positivity,?_⟩
  intro X d H _ x p fit l j y
  have dp : 0 < d := NeZero.pos d
  have v := Nat.mul_le_mul_left d y
  have dx : d ≤ X := by have := Nat.le_mul_of_pos_right d p; omega
  by_cases zp : j = 0
  · simp only [zp,tile,window_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero]
    positivity
  have a := Nat.pos_of_ne_zero zp
  let L := logScale (2*X)
  let P := (d.totient:ℝ)
  have pp : 0 < P := Nat.cast_pos.mpr (Nat.totient_pos.mpr dp)
  have h : tile X d j (errorCoeff d) ≤ 3/P *
      (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ Ico X (2*X),
        ‖charWindow χ (2*X) (d*j) s‖^2) +
      X*(3*(d:ℝ)*((d:ℝ)/P)^2 + 48*Real.log ((2*X:ℕ):ℝ)^4) := by
    have q := sum_le_sum (s := Ico X (2*X)) (fun s hs =>
      window_energy (2*X) d j s (by omega) (by omega) a (by have := mem_Ico.mp hs; omega))
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ico,
      show 2*X-X=X by omega] at q
    rw [sum_comm (s:=Ico X (2*X)) (t:=(univ : Finset (DirichletCharacter ℂ d)))] at q
    unfold tile
    refine q.trans_eq ?_
    unfold P
    ring
  have u : ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ Ico X (2*X),
      ‖charWindow χ (2*X) (d*j) s‖^2 ≤ P * (C*((d:ℝ)*H)*(2*(X:ℝ))*L^2) := by
    have vv : ((d*j:ℕ):ℝ) ≤ d*(H:ℝ) := by exact_mod_cast v
    have q := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ d)))
      (fun χ _ => t X d (d*j) χ x dx (Nat.mul_pos dp a) (by omega))
    have z : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [Fintype.card_eq_nat_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    rw [sum_const,card_univ,z,nsmul_eq_mul,Nat.cast_mul (α:=ℝ) 2 X,Nat.cast_ofNat] at q
    refine q.trans ?_
    gcongr
  refine payoff (by positivity) (by positivity) (by exact_mod_cast p)
    l (by positivity) (ratio dp (by omega)) (Real.log_natCast_nonneg (2*X))
    (log_le_logScale (by omega) le_rfl) ?_
  refine h.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 3/P)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ pp.ne']

end
end Linnik2.Step

end

/- BlockRank -/
section
/-! A simple rank bound for primes. The map p ↦ p/3 is injective above 3. -/
namespace Linnik2.Block
open Finset
noncomputable section

def quotient (p : ℕ) := (p:ℝ)/(p-1)

lemma off_three {p : ℕ} (e : p.Prime) (h : 3 < p) :
    p % 3 ≠ 0 ∧ p % 2 ≠ 0 := by
  have a : ¬3 ∣ p := by
    intro v
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three e).mp v
    omega
  have b := e.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at b
  exact ⟨fun v => a (Nat.dvd_of_mod_eq_zero v),by omega⟩

lemma rank {S : Finset ℕ} {m : ℕ} (hm : m ∈ S)
    (p : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) (e : ∀ r ∈ S, r ≤ m) : 3*S.card+1 ≤ m := by
  have a : S.card ≤ (Icc 1 (m/3)).card := by
    apply card_le_card_of_injOn (fun k => k/3)
    · intro k h
      have := (p k h).2
      have := e k h
      exact mem_Icc.mpr (show 1 ≤ k/3 ∧ k/3 ≤ m/3 by omega)
    · intro i hi j hj u
      have := off_three (p _ hi).1 (p _ hi).2
      have := off_three (p _ hj).1 (p _ hj).2
      change i/3=j/3 at u
      omega
  rw [Nat.card_Icc] at a
  have := off_three (p _ hm).1 (p _ hm).2
  omega

lemma cube {m c : ℝ} (h : 3*c+1 ≤ m) (p : 1 ≤ c) :
    (m/(m-1))^3*(3*(c-1)+1) ≤ 3*c+1 := by
  have a : 3 < m := by linarith
  have e : (m/(m-1))^3 ≤ m/(m-3) := by
    rw [div_pow,div_le_div_iff₀ (by exact pow_pos (by linarith : 0 < m-1) 3) (by linarith)]
    nlinarith [mul_pos (show 0 < m by linarith) (show 0 < 3*m-1 by linarith)]
  refine (mul_le_mul_of_nonneg_right e (show 0 ≤ 3*(c-1)+1 by linarith)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  linarith

lemma cube_product (S : Finset ℕ) (p : ∀ r ∈ S, Nat.Prime r ∧ 3 < r) :
    (∏ r ∈ S, quotient r)^3 ≤ 3*(S.card:ℝ)+1 := by
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    let m := S.max' ne
    have hm : m ∈ S := max'_mem _ _
    have b := rank hm p (fun r hr => le_max' S r hr)
    have q : 1 ≤ S.card := one_le_card.mpr ne
    have t := IH _ (erase_ssubset hm) (fun _ h => p _ (mem_of_mem_erase h))
    rw [card_erase_of_mem hm,Nat.cast_sub q,Nat.cast_one] at t
    have u : (3:ℝ)*S.card+1 ≤ m := by exact_mod_cast b
    have v : (1:ℝ) ≤ S.card := by exact_mod_cast q
    have nn : 0 ≤ quotient m := div_nonneg (by positivity) (by linarith)
    rw [← mul_prod_erase S quotient hm,mul_pow]
    exact (mul_le_mul_of_nonneg_left t (pow_nonneg nn 3)).trans (cube u v)

end
end Linnik2.Block

end

/- APLocal -/
section
/-! A uniform lower bound for the number of complementary unit classes.
Use the registered local count, then telescope over all integers at least three. -/
namespace Linnik2.Progression
open Finset
open scoped Classical
noncomputable section

def eligible (d N : ℕ) [NeZero d] :=
  univ.filter fun r : ZMod d => IsUnit r ∧ IsUnit ((N:ZMod d)-r)

def lane (p : ℕ) : ℝ := if p < 3 then 1 else p*((p:ℝ)-2)/(p-1 : ℝ)^2

lemma lane_range (p : ℕ) : 0 ≤ lane p ∧ lane p ≤ 1 := by
  unfold lane
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have b : (3:ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
    exact ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _),
      (div_le_iff₀ (pow_pos (by linarith : (0:ℝ) < p-1) 2 : 0 < ((p:ℝ)-1)^2)).mpr (by nlinarith)⟩

lemma lane_telescope (n : ℕ) :
    (∏ p ∈ range (n+3), lane p) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [prod_range_succ,lane]
  | succ n ih =>
    rw [Nat.succ_add,prod_range_succ,ih,lane,ite_eq_right (by omega)]
    push_cast
    rw [show (n:ℝ)+3-2 = n+1 by ring,show (n:ℝ)+3-1=n+2 by ring]
    field_simp
    ring

lemma lane_lower (n : ℕ) : 1/2 ≤ ∏ p ∈ n.primeFactors, lane p := by
  have sub : n.primeFactors ⊆ range (n+3) := fun p hp =>
    mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega)
  refine le_trans (b:=∏ p ∈ range (n+3), lane p) ?_
    (prod_le_prod_of_subset_of_le_one₀ sub (fun p _ => (lane_range p).1)
      (fun p _ _ => (lane_range p).2))
  rw [lane_telescope]
  exact (le_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))).mpr (by linarith)

lemma eligible_eq (n N : ℕ) [NeZero n] :
    (eligible n N).card =
      ∏ p ∈ n.primeFactors, p^(n.factorization p-1) *
        (if (p : ZMod n) ∣ (N:ZMod n) then p-1 else p-2) := by
  simpa only [eligible,← Fintype.card_subtype,← Nat.card_eq_fintype_card,
    Nat.card_congr (upc2NS.pairEquiv n (N:ZMod n))] using
      Conjectures.Goldbach.R20ZmodUnitPairCountGlobal n (N:ZMod n)

end
end Linnik2.Progression

end

/- APOverlap -/
section
/-! Convert the local factors into a bound in the normalization d / φ(d). -/
namespace Linnik2.Progression
open Finset
open scoped Classical
noncomputable section

lemma ratio_bound {p v : ℕ} (hp : 2 ≤ p) (hv : p-2 ≤ v) (he : p=2 → 1 ≤ v) :
    ((↑(p-1 : ℕ):ℝ))^2 * lane p ≤ (v:ℝ)*p := by
  by_cases e : p = 2
  · have h : (1:ℝ) ≤ v := by exact_mod_cast he e
    norm_num [e,lane]
    linarith
  have a : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have q : (p:ℝ)-2 ≤ v := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_sub hp]
    exact_mod_cast hv
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,lane,ite_eq_right (by omega),
    mul_div_cancel₀ _ (pow_ne_zero 2 (by linarith : (p:ℝ)-1 ≠ 0)),mul_comm]
  exact mul_le_mul_of_nonneg_right q (by positivity)

lemma term_bound {n p N : ℕ} [NeZero n] (hp : p ∈ n.primeFactors) (ev : Even N) :
    (↑(p^(n.factorization p-1) * (p-1) : ℕ) : ℝ)^2 * lane p ≤
      (↑(p^(n.factorization p-1) *
        (if (p : ZMod n) ∣ (N:ZMod n) then p-1 else p-2) : ℕ) : ℝ) *
        ↑(p^n.factorization p : ℕ) := by
  obtain ⟨pr,pd,pn⟩ := Nat.mem_primeFactors.mp hp
  let v := if (p : ZMod n) ∣ (N:ZMod n) then p-1 else p-2
  have he : p=2 → 1 ≤ v := by
    intro e
    have d : (p : ZMod n) ∣ (N:ZMod n) := by
      apply Nat.cast_dvd_cast
      rw [e]
      exact even_iff_two_dvd.mp ev
    rw [show v = p-1 from ite_eq_left d]
    omega
  have a : p-2 ≤ v := by unfold v; split <;> omega
  have r := ratio_bound pr.two_le a he
  have pe : p^n.factorization p = p^(n.factorization p-1)*p := by
    rw [← pow_succ,Nat.sub_add_cancel (pr.factorization_pos_of_dvd pn pd)]
  rw [pe,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  exact (le_of_eq (by ring : (_ * _)^2 * lane p =
    (↑(p^(n.factorization p-1) : ℕ) : ℝ)^2 * ((↑(p-1 : ℕ):ℝ)^2 * lane p))).trans
      ((mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans_eq (by unfold v; ring))

theorem overlap (n N : ℕ) [NeZero n] (ev : Even N) :
    (n:ℝ)/2 ≤ (eligible n N).card * ((n:ℝ)/n.totient)^2 := by
  have t : (n.totient:ℝ) =
      ∏ p ∈ n.primeFactors, (↑(p^(n.factorization p-1) * (p-1) : ℕ) : ℝ) := by
    rw [Nat.totient_eq_prod_factorization (NeZero.ne n),Finsupp.prod,Nat.cast_prod]
    rfl
  have e : (n:ℝ) = ∏ p ∈ n.primeFactors, (↑(p^n.factorization p : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast (Nat.prod_factorization_pow_eq_self (NeZero.ne n)).symm
  have a : (n.totient:ℝ)^2 * (∏ p ∈ n.primeFactors, lane p) ≤
      ((eligible n N).card:ℝ)*n := by
    rw [t,←prod_pow,←prod_mul_distrib,eligible_eq,Nat.cast_prod]
    conv_rhs => rhs; rw [e]
    rw [←prod_mul_distrib]
    exact prod_le_prod₀ (fun p _ => mul_nonneg (sq_nonneg _) (lane_range p).1)
      (fun _ h => term_bound h ev)
  have b := (mul_le_mul_of_nonneg_left (lane_lower n) (sq_nonneg (n.totient:ℝ))).trans a
  have p : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))
  rw [div_pow,← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<(n.totient:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end
end Linnik2.Progression

end
