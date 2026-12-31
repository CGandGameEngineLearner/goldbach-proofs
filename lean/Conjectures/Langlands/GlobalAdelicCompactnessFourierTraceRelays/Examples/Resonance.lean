import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.TranslatedRays

namespace LanglandsBCKit.GlobalInterfaces

/-! One diagonal ray does not determine the constant term.
A nontrivial character of the grid restricts to the constant one. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur.Chamber

def parity (x : ℕ × ℕ) : ℂ := (-1) ^ (x.1 + x.2)

theorem resonance :
    Oscillatory parity ∧ parity (1,0) ≠ 1 ∧
    (∀ n : ℕ, parity (n,n) = 1) ∧
    Asymptotic (fun n => parity (n,n)) (Polynomial.C 1) := by
  have h (n : ℕ) : parity (n,n) = 1 := by
    change (-1 : ℂ) ^ (n+n) = 1
    rw [← two_mul,pow_mul]
    simp
  refine ⟨Oscillatory.character (v := (1,0)) (r := -1) (by norm_num) ?_,
    by norm_num [parity],h,Asymptotic.exactExpansion Modes.zero ?_⟩
  · intro x
    change (-1 : ℂ) ^ (x.1+1+(x.2+0)) = -1 * (-1)^(x.1+x.2)
    rw [add_zero,add_right_comm,pow_succ']
  · exact Filter.Eventually.of_forall fun n => by simp [h]

end LanglandsBCGlobal.Arthur.Chamber
end

end LanglandsBCKit.GlobalInterfaces
