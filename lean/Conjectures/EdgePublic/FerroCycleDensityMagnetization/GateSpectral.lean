import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateTile
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical


variable {B : Type} [Fintype B]

def symmStep (p : Perm B) : Matrix B B ℝ :=
  Matrix.of fun x y => ((if p x = y then (1:ℝ) else 0) +
    (if p.symm x = y then 1 else 0))/2

omit [Fintype B] in
lemma hermitian (p : Perm B) : (symmStep p).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  simp only [conjTranspose_apply,symmStep,of_apply,star_trivial]
  rw [← p.eq_symm_apply,p.symm_apply_eq,eq_comm (a:=y),
    eq_comm (a:=y),add_comm]

def eig (p : Perm B) (k : B) : ℝ := (hermitian p).eigenvalues k

def entry (p : Perm B) (k x : B) : ℝ :=
  ((hermitian p).eigenvectorUnitary : Matrix B B ℝ) x k

lemma complete (p : Perm B) (x y : B) :
    ∑ k, entry p k x * entry p k y = if x = y then 1 else 0 := by
  let U : Matrix B B ℝ := (hermitian p).eigenvectorUnitary
  have h : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self (hermitian p).eigenvectorUnitary
    simpa [star_eq_conjTranspose, U] using this
  change (U * Uᵀ) x y = _
  rw [h,Matrix.one_apply]

lemma entry_norm (p : Perm B) (k : B) :
    (∑ x, entry p k x * entry p k x) = 1 := by
  let U : Matrix B B ℝ := (hermitian p).eigenvectorUnitary
  have h : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self (hermitian p).eigenvectorUnitary
    simpa [star_eq_conjTranspose, U] using this
  change (Uᵀ * U) k k = _
  rw [h,Matrix.one_apply_eq]

lemma entry_eig (p : Perm B) (k x : B) :
    (entry p k (p x) + entry p k (p.symm x))/2 = eig p k * entry p k x := by
  have h : symmStep p *ᵥ (entry p k) = eig p k • entry p k :=
    (hermitian p).mulVec_eigenvectorBasis k
  have hx := congrFun h x
  rw [mulVec,Pi.smul_apply,smul_eq_mul,dotProduct] at hx
  simpa [symmStep,div_mul_eq_mul_div, ← sum_div,add_mul,sum_add_distrib,ite_mul] using hx

lemma abs_eig (p : Perm B) (k : B) : |eig p k| ≤ 1 := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun x => |entry p k x|)
    (show (univ : Finset B).Nonempty from ⟨k,mem_univ _⟩)
  have hp : 0 < |entry p k i| := by
    by_contra! hn
    have hz (x : B) : entry p k x = 0 :=
      abs_nonpos_iff.mp ((hi x (mem_univ _)).trans hn)
    simpa [hz] using entry_norm p k
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul, ← abs_mul, ← entry_eig, abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hi _ (mem_univ _)) (hi _ (mem_univ _)))

variable {I : Type} [Fintype I]

def num (u : I → Bool) := (univ.filter fun i => u i = true).card

def tagNum (u : I → Bool) : Fin (Fintype.card I + 1) :=
  ⟨num u, Nat.lt_succ_of_le (by unfold num; exact card_le_univ _)⟩

lemma num_perm (p : Perm I) (u : I → Bool) : tagNum (u ∘ p) = tagNum u := by
  apply Fin.ext
  simp only [tagNum,num, card_filter]
  exact Equiv.sum_comp p (fun i => if u i = true then (1:ℕ) else 0)

def shift (p : Perm I) : Perm (I → Bool) :=
  p.symm.arrowCongr (Equiv.refl Bool)

omit [Fintype I] in
lemma shift_eq (p : Perm I) (u : I → Bool) : shift p u = u ∘ p := rfl

omit [Fintype I] in
lemma shift_inv (p : Perm I) (u : I → Bool) : (shift p).symm u = u ∘ p.symm := rfl

abbrev Result (I : Type) [Fintype I] := Fin (Fintype.card I + 1) × (I → Bool)

def amp (p : Perm I) (k : Result I) (u : I → Bool) : ℝ :=
  if tagNum u = k.1 then entry (shift p) k.2 u else 0

def chi (p : Perm I) (k : Result I) : ℝ := eig (shift p) k.2

def label (k : Result I) : I → Bool :=
  if h : ∃ u : I → Bool, tagNum u = k.1 then Classical.choose h else fun _ => false

lemma label_spec (p : Perm I) {k : Result I} {u : I → Bool}
    (h : amp p k u ≠ 0) : num (label k) = num u := by
  have hn : tagNum u = k.1 := by
    by_contra hh
    exact h (by simp [amp,hh])
  have he : ∃ v : I → Bool, tagNum v = k.1 := ⟨u,hn⟩
  rw [label,dite_eq_left he]
  exact congrArg Fin.val ((Classical.choose_spec he).trans hn.symm)

lemma amp_resolve (p : Perm I) (u v : I → Bool) :
    ∑ k, amp p k u * amp p k v = if u = v then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [amp,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,↓reduceIte]
  by_cases he : tagNum v = tagNum u
  · simp only [he,↓reduceIte,complete]; split <;> simp_all
  have hv : u ≠ v := fun h => he (congrArg tagNum h.symm)
  simp [he,hv]

lemma amp_eig (p : Perm I) (k : Result I) (u : I → Bool) :
    (amp p k (u ∘ p) + amp p k (u ∘ p.symm))/2 = chi p k * amp p k u := by
  simp only [amp,num_perm,chi]
  split
  · exact entry_eig (shift p) k.2 u
  · ring

end FTOD.CD.Gate
