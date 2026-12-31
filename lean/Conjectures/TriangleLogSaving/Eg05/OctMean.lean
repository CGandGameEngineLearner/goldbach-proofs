import Conjectures.TriangleLogSaving.Eg05.Window

open Finset Conjectures.Goldbach.Ogp07.Peluse
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def segment (M : ℕ) := Icc (1:ℤ) M
lemma segment_ne {M : ℕ} (hm : 1 ≤ M) : (segment M).Nonempty :=
  ⟨1,mem_Icc.mpr (by omega)⟩
lemma segment_card (M : ℕ) : (segment M).card = M := by rw [segment,Int.card_Icc]; omega

def cf (f : ℤ → ℝ) (n : ℤ) := (f n:ℂ)
def lines (f : ℤ → ℝ) (α : Fin 4 → ℤ) (u z : ℤ) :=
  ∏ i, f (u+α i*z)
def test (M : ℕ) (f : ℤ → ℝ) (α : Fin 4 → ℤ) (u : ℤ) :=
  𝔼 z ∈ segment M, lines f α u z
def score (N M : ℕ) (f : ℤ → ℝ) (α : Fin 4 → ℤ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ u ∈ sym (M^3), test M f α u ^ 2

lemma score_nonneg (N M : ℕ) (f : ℤ → ℝ) (α : Fin 4 → ℤ) : 0 ≤ score N M f α :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

variable {M N L : ℕ} {f : ℤ → ℝ}

lemma test_bdd (hm : 1 ≤ M) (hf : SuppTriple N 4 (cf f)) (α : Fin 4 → ℤ) (u : ℤ) :
    |test M f α u| ≤ 1 := by
  apply (abs_expect_le _ _).trans (expect_le (segment_ne hm) (fun z _ => ?_))
  rw [lines,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ =>
    by simpa [cf] using hf.1 (u+α i*z)

def restricted (M : ℕ) (f : ℤ → ℝ) (α : Fin 4 → ℤ) (u : ℤ) : ℂ :=
  if u ∈ sym (M^3) then test M f α u else 0

lemma restricted_supp (hm : 1 ≤ M) (hn : 2*M^3+1 ≤ N)
    (hf : SuppTriple N 4 (cf f)) (α : Fin 4 → ℤ) :
    SuppBounded N (restricted M f α) := by
  refine ⟨?_,sym (M^3),(sym_card _).trans_le hn,?_⟩
  · intro x
    unfold restricted
    split_ifs
    · simpa using test_bdd hm hf α x
    · simp
  · exact fun u hu => if_neg hu

lemma test_formula (α : Fin 4 → ℤ) (u : ℤ) :
    (M:ℂ)⁻¹ * (∑ z ∈ Icc (1:ℤ) M, ∏ j : Fin 4, cf f (u+α j*z)) =
      (test M f α u:ℂ) := by
  rw [test,expect_eq_sum_div_card,segment_card,div_eq_inv_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    lines,Complex.ofReal_prod,cf,segment]

lemma restricted_score (α : Fin 4 → ℤ) :
    (N:ℝ)⁻¹ * ‖∑' u : ℤ, restricted M f α u *
       ((M:ℂ)⁻¹ * ∑ z ∈ Icc (1:ℤ) M, ∏ j : Fin 4, cf f (u+α j*z))‖ = score N M f α := by
  simp only [test_formula]
  rw [tsum_eq_sum (s:=sym (M^3)) (fun u hu => by simp [restricted,hu])]
  have he : (∑ u ∈ sym (M^3), restricted M f α u * (test M f α u:ℂ)) =
      ((∑ u ∈ sym (M^3), test M f α u ^ 2:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun u hu => by simp [restricted,hu,sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] <;> rfl

lemma score_box (hm : 1 ≤ M) (hn : 2*M^3+1 ≤ N) (hl : 2*L+1 ≤ M)
    (hf : SuppTriple N 4 (cf f)) (x y r t : ℤ) :
    (score N M f (quad x y r t))^16 ≤
      linBoxC 3 * normBox N L (dirs x y r t) (cf f) +
      linBoxD 3 * (↑(2*L+1:ℕ)/(M:ℝ)) := by
  have h := linear_averages_box 3 (by omega : 1 ≤ N) hm (by omega) hl
    (quad x y r t) (restricted_supp hm hn hf (quad x y r t)) (f:=fun _ => cf f) (fun _ => plain hf)
  rw [restricted_score,boxPowR_unifIcc_odd_eq_unifSymm] at h
  exact h

lemma Plane.score {d E T H D : ℕ} (pl : Plane 4 d E T)
    (hm : 1 ≤ M) (hn : 2*M^3+1 ≤ N) (hl : 2*L+1 ≤ M)
    (ht : T ≤ D) (hd : D^E ≤ H) (hw : 2*H ≤ L)
    (hf : SuppTriple N 4 (cf f))
    (hb : normBox N (6*H*(6*H*L)) (fun _ : Fin d => 1) (cf f) ≤ ((D:ℝ)^E)⁻¹)
    (r t : ℤ) :
    (𝔼 y ∈ sym M, 𝔼 x ∈ sym M, score N M f (quad x y r t))^16 ≤
      linBoxC 3 * (4*(D:ℝ)⁻¹) + linBoxD 3 * (↑(2*L+1:ℕ)/(M:ℝ)) := by
  refine (mean_pow sym_ne (fun _ _ => expect_nonneg fun _ _ => score_nonneg ..) 16).trans ?_
  have h := expect_le_expect (s:=sym M) fun y _ =>
    (mean_pow (sym_ne (H:=M)) (fun x _ => score_nonneg N M f (quad x y r t)) 16).trans
      (expect_le_expect (fun x _ => score_box hm hn hl hf x y r t))
  simp only [expect_add_distrib,←mul_expect,expect_const sym_ne] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (pl.average (by omega) ht hd hw (by omega) hf hb r t) (linBoxC_pos 3).le) _)

end EG05.Uniform
end
