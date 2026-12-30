import WeilUnit
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration Matrix.SpecialLinearGroup
noncomputable section
abbrev AxisChar := ℂˣ →* ℂ
def chars := Submodule.span ℂ (Set.range fun a : AxisChar => (a : ℂˣ → ℂ))

theorem char_mem (a : AxisChar) : (a : ℂˣ → ℂ) ∈ chars :=
  Submodule.subset_span (Set.mem_range_self a)

theorem times_char {f : ℂˣ → ℂ} (hf : f ∈ chars) (a : AxisChar) :
    (fun t => f t * a t) ∈ chars := by
  unfold chars at hf
  induction hf using Submodule.span_induction with
  | mem y hy => obtain ⟨b,rfl⟩ := hy;exact char_mem (b*a)
  | zero => simp only [Pi.zero_apply,zero_mul];exact chars.zero_mem
  | add x y _ _ hx hy => simpa only [Pi.add_def,add_mul] using chars.add_mem hx hy
  | smul c x _ hx => simpa only [Pi.smul_def,smul_eq_mul,mul_assoc] using chars.smul_mem c hx

theorem poly_chars (p : Integration.Poly) :
    (fun t => MvPolynomial.eval (entries (diagonal t)) p) ∈ chars := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [Pi.smul_def] using chars.smul_mem c (char_mem 1)
  | add p q hp hq => simpa [Pi.add_def] using chars.add_mem hp hq
  | mul_X p i hp =>
    rcases i with ⟨i,j⟩
    have h := times_char hp (Units.coeHom ℂ)
    have k := times_char hp ((Units.coeHom ℂ).comp (invMonoidHom (α := ℂˣ)))
    have hd (t : ℂˣ) : diagonal t = diag2 (t : ℂ) (Units.ne_zero t) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [entries,hd,diag2_coe] at h k ⊢
    all_goals first | exact h | exact k | exact chars.zero_mem
