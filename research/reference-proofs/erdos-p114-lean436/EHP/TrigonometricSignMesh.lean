module

public import EHP.PolynomialSignMesh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal

namespace EHP

/-- Multiplication by the d-th power of the circle coordinate removes the
negative frequencies of a trigonometric polynomial of degree at most d. -/
def TrigDegreeLE (d : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ 2*d ∧ ∀ t : ℝ,
    P.eval (Complex.exp ((t:ℂ)*Complex.I)) =
      Complex.exp ((t:ℂ)*Complex.I)^d * (F t:ℂ)

namespace TrigDegreeLE

variable {d e : ℕ} {F G : ℝ → ℝ}

theorem const (c : ℝ) : TrigDegreeLE 0 (fun _ => c) :=
  ⟨C (c:ℂ), by simp, by simp⟩

theorem mono (hF : TrigDegreeLE d F) (h : d ≤ e) : TrigDegreeLE e F := by
  obtain ⟨P,hd,hP⟩ := hF
  refine ⟨X^(e-d)*P, ?_, ?_⟩
  · exact (natDegree_mul_le_of_le (natDegree_X_pow_le ..) hd).trans (by omega)
  · intro t
    simp only [eval_mul,eval_pow,eval_X,hP,←mul_assoc,←pow_add,Nat.sub_add_cancel h]

theorem add (hF : TrigDegreeLE d F) (hG : TrigDegreeLE d G) :
    TrigDegreeLE d (fun t => F t + G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P+Q, natDegree_add_le_of_degree_le hd he, fun t => by
    simp only [eval_add,hP,hQ,Complex.ofReal_add,mul_add]⟩

theorem sub (hF : TrigDegreeLE d F) (hG : TrigDegreeLE d G) :
    TrigDegreeLE d (fun t => F t - G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P-Q, (natDegree_sub_le P Q).trans (max_le hd he), fun t => by
    simp only [eval_sub,hP,hQ,Complex.ofReal_sub,mul_sub]⟩

theorem mul (hF : TrigDegreeLE d F) (hG : TrigDegreeLE e G) :
    TrigDegreeLE (d+e) (fun t => F t * G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P*Q, (natDegree_mul_le_of_le hd he).trans (by omega), fun t => by
    simp only [eval_mul,hP,hQ,Complex.ofReal_mul,pow_add]; ring⟩

theorem pow (hF : TrigDegreeLE d F) (j : ℕ) :
    TrigDegreeLE (d*j) (fun t => F t ^ j) := by
  obtain ⟨P,hd,hP⟩ := hF
  refine ⟨P^j, (natDegree_pow_le_of_le j hd).trans ?_, fun t => ?_⟩
  · simp only [Nat.mul_comm j (2*d),Nat.mul_assoc]
    exact le_rfl
  · simp only [eval_pow,hP,mul_pow,Complex.ofReal_pow,pow_mul]

theorem const_mul (hF : TrigDegreeLE d F) (c : ℝ) :
    TrigDegreeLE d (fun t => c * F t) := by
  simpa only [Nat.zero_add] using (const c).mul hF

private def phase (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

private theorem phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  simp [phase,add_mul,Complex.exp_add]

private theorem phase_multiple (d : ℕ) (t : ℝ) : phase ((d:ℝ)*t)=phase t^d := by
  simpa [phase,mul_assoc] using Complex.exp_nat_mul ((t:ℂ)*Complex.I) d

private theorem wave (d : ℕ) (φ : ℝ) (A B : ℂ) (F : ℝ → ℝ)
    (h : ∀ t, (F t:ℂ) = A*phase ((d:ℝ)*t+φ) + B*phase (-((d:ℝ)*t+φ))) :
    TrigDegreeLE d F := by
  refine ⟨C (A*phase φ)*X^(2*d) + C (B*phase (-φ)),
    natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le ..) (by rw [natDegree_C]; exact Nat.zero_le _), ?_⟩
  intro t
  have pos : phase t^d * phase ((d:ℝ)*t+φ) = phase φ * phase t^(2*d) := by
    rw [phase_add,phase_multiple,two_mul,pow_add]
    ring
  have neg : phase t^d * phase (-((d:ℝ)*t+φ)) = phase (-φ) := by
    rw [←phase_multiple,←phase_add]
    congr 1
    ring
  change (C (A*phase φ)*X^(2*d) + C (B*phase (-φ))).eval (phase t) = phase t^d * (F t:ℂ)
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,h]
  calc
    _ = A*(phase t^d * phase ((d:ℝ)*t+φ)) + B*(phase t^d * phase (-((d:ℝ)*t+φ))) := by
      rw [pos,neg]; ring
    _ = _ := by ring

theorem cos (d : ℕ) (φ : ℝ) :
    TrigDegreeLE d (fun t => Real.cos ((d:ℝ)*t+φ)) := by
  apply wave d φ (1/2) (1/2)
  intro t
  let u := (d:ℝ)*t+φ
  change (Real.cos u:ℂ) = (1/2)*phase u+(1/2)*phase (-u)
  have h := Complex.two_cos (u:ℂ)
  simp only [phase,Complex.ofReal_cos,Complex.ofReal_neg]
  linear_combination (1/2:ℂ)*h

theorem sin (d : ℕ) (φ : ℝ) :
    TrigDegreeLE d (fun t => Real.sin ((d:ℝ)*t+φ)) := by
  apply wave d φ (-(Complex.I/2)) (Complex.I/2)
  intro t
  let u := (d:ℝ)*t+φ
  change (Real.sin u:ℂ) = -(Complex.I/2)*phase u+(Complex.I/2)*phase (-u)
  have h := Complex.two_sin (u:ℂ)
  simp only [phase,Complex.ofReal_sin,Complex.ofReal_neg]
  linear_combination (1/2:ℂ)*h

/-- Principal arguments of the roots of the representing polynomial cover
every zero on one complete turn, with one endpoint omitted. -/
theorem zero_or_root_cover (hF : TrigDegreeLE d F) :
    (∀ t, F t=0) ∨ ∃ Z : Finset ℝ, Z.card≤2*d ∧
      ∀ t ∈ Ioc (-Real.pi) Real.pi, F t=0 → t∈Z := by
  classical
  obtain ⟨P,hd,hP⟩ := hF
  by_cases hz : P=0
  · subst P
    left
    intro t
    have he := (hP t).symm
    simp only [eval_zero] at he
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (pow_ne_zero _ (Complex.exp_ne_zero _)))
  right
  refine ⟨P.roots.toFinset.image Complex.arg, Finset.card_image_le.trans
    (P.roots.toFinset_card_le.trans ((card_roots' P).trans hd)), ?_⟩
  intro t ht hzero
  have hr : Complex.exp ((t:ℂ)*Complex.I) ∈ P.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hz).mpr
    simp [hP,hzero]
  refine Finset.mem_image.mpr ⟨_,hr,?_⟩
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  exact ⟨ht.1, by simpa [two_mul] using ht.2⟩

/-- At most 2d positive mesh cells can be lost to zeros on an interval
of principal arguments. The zero polynomial has no positive samples. -/
theorem sampled_positive_measure (hF : TrigDegreeLE d F) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m : ℕ) (ha : -Real.pi ≤ a)
    (hb : a+(m:ℝ)*w ≤ Real.pi) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k∈s, 0<F (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-2*d:ℕ):ℝ)*w) ≤
      volume ({t : ℝ | 0<F t} ∩ Ioc a (a+(m:ℝ)*w)) := by
  rcases hF.zero_or_root_cover with zero | ⟨roots,hcard,hzeros⟩
  · have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := hp k hk; rw [zero] at h; exact h.false)
    simp [he]
  have hz : ∀ t ∈ Ioc a (a+(m:ℝ)*w), F t=0 → t∈roots :=
    fun t ht => hzeros t ⟨ha.trans_lt ht.1,ht.2.trans hb⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le))
    (positive_samples_measure_lower F hc a w hw m s hs roots hz hp)
  exact_mod_cast (show s.card-2*d ≤ s.card-roots.card by omega)

end TrigDegreeLE
end EHP
