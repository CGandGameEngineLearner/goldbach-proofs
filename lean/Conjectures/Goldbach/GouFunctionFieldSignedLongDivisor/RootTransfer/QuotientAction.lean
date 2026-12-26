import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Compounds

/-!
# Substitution on a monic quotient and the mixed matrices

The two kinds of columns are substitution X ↦ X^m and multiplication
by its derivative. The transition to the next quotient is justified by
divisibility. Everything here is over a field.
-/

noncomputable section
open scoped Classical BigOperators
open Matrix Finset Polynomial

namespace RootTransfer

variable {K : Type} [Field K] {n : ℕ}

def vecPoly (v : Fin n → K) : K[X] := ∑ i, C (v i) * X^(i.val)

def vecOf (n : ℕ) (g : K[X]) : Fin n → K := fun i => g.coeff i.val

def monicPoly (v : Fin n → K) : K[X] := X^n + vecPoly v

@[simp] theorem coeff_vecPoly (v : Fin n → K) (i : Fin n) :
    (vecPoly v).coeff i.val = v i := by
  simp only [vecPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Fin.val_inj]

theorem coeff_vecPoly_high (v : Fin n → K) {i : ℕ} (hi : n ≤ i) :
    (vecPoly v).coeff i = 0 := by
  rw [vecPoly,finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow]; split <;> first | rfl | omega

theorem vecPoly_deg (v : Fin n → K) : (vecPoly v).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  exact coeff_vecPoly_high v (by exact_mod_cast hi)

theorem monicPoly_deg (v : Fin n → K) : (monicPoly v).IsMonicOfDegree n := by
  have h : (vecPoly v).degree < (X^n : K[X]).degree := by simpa using vecPoly_deg v
  refine ⟨?_,?_⟩
  · rw [monicPoly,natDegree_add_eq_left_of_degree_lt h,natDegree_X_pow]
  · rw [monicPoly,Monic,add_comm,leadingCoeff_add_of_degree_lt h,leadingCoeff_X_pow]

@[simp] theorem vecOf_vecPoly (v : Fin n → K) : vecOf n (vecPoly v) = v := by
  ext i
  exact coeff_vecPoly v i

@[simp] theorem vecOf_monicPoly (v : Fin n → K) : vecOf n (monicPoly v) = v := by
  ext i
  simp [vecOf,monicPoly,coeff_X_pow,ne_of_lt i.isLt]

theorem monicPoly_vecOf {g : K[X]} (hg : g.IsMonicOfDegree n) :
    monicPoly (vecOf n g) = g := by
  ext i
  by_cases hi : i < n
  · exact congrFun (vecOf_monicPoly (vecOf n g)) ⟨i,hi⟩
  · exact (monicPoly_deg _).coeff_eq hg (le_of_not_gt hi)

theorem vecPoly_vecOf {g : K[X]} (hg : g.degree < n) : vecPoly (vecOf n g) = g := by
  ext i
  by_cases hi : i < n
  · exact coeff_vecPoly (vecOf n g) ⟨i,hi⟩
  · rw [coeff_vecPoly_high _ (le_of_not_gt hi),
      coeff_eq_zero_of_degree_lt (hg.trans_le (by exact_mod_cast (le_of_not_gt hi)))]

theorem vecPoly_sub (a b : Fin n → K) : vecPoly (a-b) = vecPoly a - vecPoly b := by
  simp [vecPoly,sub_mul,sum_sub_distrib]

@[simp] theorem vecPoly_zero : vecPoly (0 : Fin n → K) = 0 := by simp [vecPoly]

theorem vecPoly_inj : Function.Injective (vecPoly (n:=n) (K:=K)) :=
  Function.LeftInverse.injective vecOf_vecPoly

theorem rem_low {g : K[X]} (hg : g.IsMonicOfDegree n) (P : K[X]) :
    vecPoly (vecOf n (P %ₘ g)) = P %ₘ g :=
  vecPoly_vecOf ((degree_modByMonic_lt P hg.monic).trans_eq (by
    rw [degree_eq_natDegree hg.monic.ne_zero,hg.natDegree_eq]))

/-- Columns in the quotient basis. -/
def cols (n : ℕ) (g : K[X]) (P : Fin n → K[X]) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (P j %ₘ g).coeff i.val

theorem cols_apply {g : K[X]} (hg : g.IsMonicOfDegree n) (P : Fin n → K[X]) (v : Fin n → K) :
    vecPoly (cols n g P *ᵥ v) = (∑ i, C (v i) * P i) %ₘ g := by
  rw [← rem_low hg]
  congr 1
  ext i
  rw [← modByMonicHom_apply]
  simp only [← smul_eq_C_mul,map_sum,map_smul,modByMonicHom_apply,vecOf,finsetSum_coeff,
    Matrix.mulVec,dotProduct,cols,Matrix.of_apply]
  simp only [smul_eq_C_mul,coeff_C_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

def action (n : ℕ) (g : K[X]) (m : ℕ) (v : K[X]) : Matrix (Fin n) (Fin n) K :=
  cols n g (fun i => v * (X^m)^i.val)

def powerMap (n : ℕ) (g : K[X]) (m : ℕ) := action n g m 1

def dPower (m : ℕ) : K[X] := C (m : K) * X^(m-1)

def diffMap (n : ℕ) (g : K[X]) (m : ℕ) := action n g 1 (dPower m)

theorem action_apply {g : K[X]} (hg : g.IsMonicOfDegree n)
    (m : ℕ) (v : K[X]) (x : Fin n → K) :
    vecPoly (action n g m v *ᵥ x) = (v * (vecPoly x).comp (X^m)) %ₘ g := by
  rw [action,cols_apply hg,vecPoly,Polynomial.sum_comp,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comp,C_comp,pow_comp,X_comp]
  ring

theorem powerMap_apply {g : K[X]} (hg : g.IsMonicOfDegree n)
    (m : ℕ) (x : Fin n → K) :
    vecPoly (powerMap n g m *ᵥ x) = (vecPoly x).comp (X^m) %ₘ g := by
  rw [powerMap, action_apply hg,one_mul]

theorem diffMap_apply {g : K[X]} (hg : g.IsMonicOfDegree n)
    (m : ℕ) (x : Fin n → K) :
    vecPoly (diffMap n g m *ᵥ x) = (dPower m * vecPoly x) %ₘ g := by
  rw [diffMap, action_apply hg,pow_one,comp_X]

theorem action_mul {g h : K[X]} (hg : g.IsMonicOfDegree n) (hh : h.IsMonicOfDegree n)
    {r : ℕ} (hgh : g ∣ h.comp (X^r)) (s : ℕ) (a b : K[X]) :
    action n g r a * action n h s b = action n g (r*s) (a * b.comp (X^r)) := by
  refine Matrix.ext_of_mulVec_single fun i => vecPoly_inj ?_
  rw [← Matrix.mulVec_mulVec,action_apply hg,action_apply hh,action_apply hg]
  generalize vecPoly (Pi.single i (1:K)) = v
  rw [show (X^(r*s) : K[X]) = (X^s).comp (X^r) by rw [pow_comp,X_comp,pow_mul],
      ← Polynomial.comp_assoc,
      mul_assoc,← mul_comp]
  apply modByMonic_eq_of_dvd_sub hg.monic
  rw [← mul_sub, ← sub_comp]
  apply dvd_mul_of_dvd_right
  refine hgh.trans ?_
  obtain ⟨c,hc⟩ := dvd_modByMonic_sub (b * v.comp (X^s)) h
  rw [hc,mul_comp]
  exact dvd_mul_right _ _

theorem powerMap_mul {g h : K[X]} (hg : g.IsMonicOfDegree n) (hh : h.IsMonicOfDegree n)
    {r : ℕ} (hgh : g ∣ h.comp (X^r)) (s : ℕ) :
    powerMap n g r * powerMap n h s = powerMap n g (r*s) := by
  simp only [powerMap,action_mul hg hh hgh,one_mul,one_comp]

theorem dPower_chain {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (dPower s : K[X]).comp (X^r) * dPower r = dPower (r*s) := by
  have hpow : r*(s-1) + (r-1) = r*s-1 := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right r hs
    omega
  rw [dPower,dPower,dPower,mul_comp,C_comp,pow_comp,X_comp,mul_mul_mul_comm,
    ← pow_mul,← pow_add,hpow,← map_mul,Nat.cast_mul,mul_comm (s:K)]

def step (n k : ℕ) (g : K[X]) (r : ℕ) : Matrix (Pick (Fin n) k) (Pick (Fin n) k) K :=
  mixed k (powerMap n g r) (diffMap n g r)

theorem step_mul {g h : K[X]} (hg : g.IsMonicOfDegree n) (hh : h.IsMonicOfDegree n)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hgh : g ∣ h.comp (X^r))
    (hu : IsUnit (powerMap n g r).det) (hv : IsUnit (powerMap n h s).det) (k : ℕ) :
    step n k h s * step n k g r = step n k g (r*s) := by
  let w := (dPower s : K[X]).comp (X^r)
  have hd : g ∣ g.comp (X^1) := by simp
  have he : powerMap n g r * diffMap n h s = action n g 1 w * powerMap n g r := by
    unfold powerMap diffMap
    rw [action_mul hg hh hgh,action_mul hg hg hd]
    simp [w]
  have hw : action n g 1 w * diffMap n g r = diffMap n g (r*s) := by
    unfold diffMap
    rw [action_mul hg hg hd]
    simp [w,dPower_chain hr hs]
  rw [step,step,step,mixed_comp hu hv he,powerMap_mul hg hh hgh,hw]

theorem step_trace (g : K[X]) (n r : ℕ) :
    (∑ k ∈ range (n+1), (-1:K)^k * (step n k g r).trace) =
      (powerMap n g r - diffMap n g r).det := by
  rw [det_sub_mixed,Fintype.card_fin]
  rfl

end RootTransfer
