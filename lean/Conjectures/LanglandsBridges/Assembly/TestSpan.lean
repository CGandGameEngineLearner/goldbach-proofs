import Conjectures.LanglandsBridges.Assembly.CoverTest
namespace V1Assembly.TraceRoute
variable {I E H R : Type} [Fintype I] [Group E] [Group H] {G : I → Type} [∀ i, Group (G i)]
    (p : E →* (∀ i, G i)) (π : E →* H) (χ : E →* ℂˣ) (f : ∀ i, G i → ℂ)
    (J : Subgroup H)
noncomputable def testSum {m : ℕ} (r : Fin m → H) (c : Fin m → ℂ) : (H ⧸ J →₀ ℂ) :=
  ∑ i, Finsupp.single (QuotientGroup.mk (r i)) (c i)

variable (n : R → ℕ) (reps : ∀ i, Fin (n i) → E) (coeff : ∀ i, Fin (n i) → ℂ) (val : R → ℂ)
noncomputable def testSpan : Submodule ℂ ((H ⧸ J →₀ ℂ) × ℂ) :=
  Submodule.span ℂ
    (Set.range (fun i => (testSum J (fun j => π (reps i j)) (coeff i),val i)) ∪
      {a | ∃ (m : ℕ) (s : Fin m → H) (b : ℂ), CoverTest p π χ f J s b ∧
        a = (testSum J s (fun _ => 1), b)})

theorem testSpan.scalar (h : H → ℂ) (onto : Function.Surjective π)
    (fix : ∀ k ∈ J, ∀ x, h (x*k) = h x)
    (pull : ∀ x, h (π x) = (χ x : ℂ) * ∏ i, f i (p x i))
    (aux : ∀ i x, ∑ j, coeff i j * h (x*π (reps i j)) = val i * h x)
    {m : ℕ} (r : Fin m → H) (b : ℂ)
    (mem : (testSum J r (fun _ => 1),b) ∈ testSpan p π χ f J n reps coeff val) :
    ∀ x, ∑ j, h (x * r j) = b * h x := by
  classical
  intro x
  let ev := Finsupp.linearCombination ℂ (fun a : H ⧸ J => h (x*a.out))
  have calcSum {l : ℕ} (q : Fin l → H) (c : Fin l → ℂ) :
      ev (testSum J q c) = ∑ j, c j * h (x*q j) := by
    rw [testSum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul J (q j)
    simp only [ev,Finsupp.linearCombination_single,smul_eq_mul,hu,← mul_assoc,fix _ u.property]
  have law (a : (H ⧸ J →₀ ℂ) × ℂ) (ha : a ∈ testSpan p π χ f J n reps coeff val) :
      ev a.1 = a.2 * h x := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i,rfl⟩ | ⟨l,s,t,d,rfl⟩
      · exact (calcSum _ _).trans (aux i x)
      · simpa only [calcSum,one_mul] using (show ev (testSum J s (fun _ => 1)) = t * h x by
          rw [calcSum];simpa using d.transfer fix pull onto x)
    | zero => simp
    | add _ _ _ _ u v => simp [u,v,add_mul]
    | smul c _ _ u => simp [u,mul_assoc]
  simpa only [calcSum,one_mul] using law _ mem
#print axioms testSpan.scalar
end V1Assembly.TraceRoute
