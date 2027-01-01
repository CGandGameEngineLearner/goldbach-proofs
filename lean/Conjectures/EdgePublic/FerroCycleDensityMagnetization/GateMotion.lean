import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateProject
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Operators
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

open scoped Matrix.Norms.L2Operator
variable {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l)


def Fits (ρ : J → Perm (X l)) (p : J → Perm I) : Prop :=
  ∀ j i, ρ j (e j i) = e j (p j i)

def Outside (ρ : J → Perm (X l)) : Prop :=
  ∀ j x, x ∉ Set.range (e j) → ρ j x = x

omit [Fintype J] in
lemma choose_inside (he : Function.Injective (Function.uncurry e))
    (ρ : J → Perm (X l)) (hh : Outside e ρ) : ∃ p, Fits e ρ p := by
  have hs (j : J) (i : I) : ρ j (e j i) ∈ Set.range (e j) := by
    by_contra h
    have h' := (ρ j).injective (hh j _ h)
    exact h ⟨i,h'.symm⟩
  choose p hp using show ∀ j i, ∃ a, e j a = ρ j (e j i) from hs
  have hinj (j : J) : Function.Injective (p j) := by
    intro i a ha
    have h := (ρ j).injective (show ρ j (e j i) = ρ j (e j a) by rw [← hp, ← hp, ha])
    exact congrArg Prod.snd (he (a₁:=(j,i)) (a₂:=(j,a)) h)
  exact ⟨fun j => Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (p j)).mpr ⟨hinj j,rfl⟩),
    fun j i => (hp j i).symm⟩

omit [Fintype J] [Fintype I] in
lemma outside_inv {ρ : J → Perm (X l)} (hh : Outside e ρ) :
    Outside e (fun j => (ρ j).symm) := by
  intro j x hx
  exact (ρ j).symm_apply_eq.mpr (hh j x hx).symm

omit [Fintype J] [Fintype I] in
lemma fits_inv {ρ : J → Perm (X l)} {p : J → Perm I} (hp : Fits e ρ p) :
    Fits e (fun j => (ρ j).symm) (fun j => (p j).symm) := by
  intro j i
  apply (ρ j).symm_apply_eq.mpr
  rw [hp j,Equiv.apply_symm_apply]

def restVec (p : J → Perm I) (k : Outcome e) (x : Col l) (j : J) :=
  if k.1 = side e x then ∏ i ∈ univ.erase j, amp (p i) (k.2 i) (bits e x i) else 0

lemma vec_eq (p : J → Perm I) (k : Outcome e) (x : Col l) (j : J) :
    vec e p k x = restVec e p k x j * amp (p j) (k.2 j) (bits e x j) := by
  rw [vec,restVec,← prod_erase_mul _ _ (mem_univ j), ite_mul, zero_mul]

lemma moved_vec (he : Function.Injective (Function.uncurry e))
    {ρ : J → Perm (X l)} (hh : Outside e ρ)
    {p : J → Perm I} (hp : Fits e ρ p)
    (p' : J → Perm I) (k : Outcome e) (x : Col l) (j : J) :
    vec e p' k (x ∘ ρ j) = restVec e p' k x j * amp (p' j) (k.2 j) (bits e x j ∘ p j) := by
  have h0 : side e (x ∘ ρ j) = side e x := by
    funext i
    have hi : i.val ∉ Set.range (e j) := by
      rintro ⟨a,ha⟩
      exact i.property ⟨(j,a),ha⟩
    exact congrArg x (hh j _ hi)
  have h1 : bits e (x ∘ ρ j) j = bits e x j ∘ p j := by
    funext i
    exact congrArg x (hp j i)
  have h2 (i : J) (hi : i ≠ j) : bits e (x ∘ ρ j) i = bits e x i := by
    funext a
    have hna : e i a ∉ Set.range (e j) := by
      rintro ⟨z,hz⟩
      exact hi (congrArg Prod.fst (he (a₁:=(i,a)) (a₂:=(j,z)) hz.symm))
    exact congrArg x (hh j _ hna)
  have hr : restVec e p' k (x ∘ ρ j) j = restVec e p' k x j := by
    rw [restVec,restVec,h0]
    exact if_congr Iff.rfl (prod_congr rfl fun i hi => by rw [h2 i (mem_erase.mp hi).1]) rfl
  rw [vec_eq e p' k _ j, hr,h1]

lemma trans_perm (σ : Perm (X l)) :
    (FSM.T σ)ᵀ = FSM.T σ.symm := by
  ext x y
  have h : x = y ∘ σ ↔ y = x ∘ σ.symm := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  simp only [transpose_apply,FSM.T,h]

variable {n : Type} [Fintype n] [DecidableEq n]

lemma op_iff (M : Matrix n n ℝ) (v : n → ℝ) (r : ℝ) :
    Pack.op M ((EuclideanSpace.equiv n ℝ).symm v) =
      r • (EuclideanSpace.equiv n ℝ).symm v ↔
    ∀ x, (∑ y, M x y * v y) = r * v x := by
  constructor
  · exact fun h x => congrArg (fun z : Pack.Vec n => z x) h
  · intro h
    ext x
    exact h x

def wave (p : J → Perm I) (k : Outcome e) : Pack.Vec (Col l) :=
  (EuclideanSpace.equiv (Col l) ℝ).symm (vec e p k)

theorem op_vec (he : Function.Injective (Function.uncurry e)) {ρ : J → Perm (X l)}
    (hh : Outside e ρ) {p : J → Perm I} (hp : Fits e ρ p) (k : Outcome e) (j : J) :
    Pack.op (CD.sym (ρ j)) (wave e p k) = score e p k j • wave e p k := by
  unfold wave
  apply (op_iff _ _ _).mpr
  intro x
  simp only [CD.sym,trans_perm,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    mul_assoc, ← mul_sum,add_mul,sum_add_distrib,FSM.T,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,↓reduceIte]
  rw [moved_vec e he hh hp,moved_vec e he (outside_inv e hh) (fits_inv e hp),
    vec_eq e p k x j, score]
  linear_combination restVec e p k x j * amp_eig (p j) (k.2 j) (bits e x j)

theorem op_kernel (he : Function.Injective (Function.uncurry e)) {ρ : J → Perm (X l)}
    (hh : Outside e ρ) {p : J → Perm I} (hp : Fits e ρ p)
    (v : ℝ) (k : Outcome e) (x y : Col l) :
    ∑ z, exp (v • ∑ j, CD.sym (ρ j)) x z * wt e p k y z =
      wt e p k y x * Real.exp (v * ∑ j, score e p k j) := by
  have h := Pack.op_exp_sum (Q:=fun j => CD.sym (ρ j))
    (χ:=score e p k) (x:=wave e p k) (op_vec e he hh hp k) univ v
  have hx := (op_iff _ (vec e p k) _).mp h x
  unfold wt
  calc
    _ = vec e p k y * (∑ z, exp (v • ∑ j, CD.sym (ρ j)) x z * vec e p k z) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [hx]; ring

theorem exp_kernel (he : Function.Injective (Function.uncurry e)) {ρ : J → Perm (X l)}
    (hh : Outside e ρ) {p : J → Perm I} (hp : Fits e ρ p)
    (v : ℝ) (x y : Col l) :
    exp (v • ∑ j, CD.sym (ρ j)) x y =
      ∑ k, wt e p k y x * Real.exp (v * ∑ j, score e p k j) := by
  simp_rw [← op_kernel e he hh hp v _ x y]
  rw [sum_comm]
  simp only [← mul_sum,outcome_one e he,mul_ite,mul_one,mul_zero]
  simp

end FTOD.CD.Gate
