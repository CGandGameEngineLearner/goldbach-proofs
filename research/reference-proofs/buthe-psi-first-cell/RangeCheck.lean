import QuadraticLog

namespace ButheAnchor.Seven

def checkRun (p : ℕ→Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,start => p start && checkRun p n (start+1)

theorem checkRun_spec {p : ℕ→Bool} {n start : ℕ} :
    checkRun p n start=true ↔ ∀ i, start ≤ i → i < start+n → p i=true := by
  induction n generalizing start with
  | zero => simp [checkRun]; omega
  | succ n ih =>
    rw [checkRun,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ha,hw⟩ i hl hh
      by_cases h : i=start
      · simpa [h] using ha
      · exact hw i (by omega) (by omega)
    · intro h
      exact ⟨h start (by omega) (by omega),fun i l r => h i (by omega) (by omega)⟩

theorem checkRun_join {p : ℕ→Bool} {n m s : ℕ}
    (a : checkRun p n s=true) (b : checkRun p m (s+n)=true) :
    checkRun p (n+m) s=true := by
  apply checkRun_spec.mpr
  intro i l r
  by_cases h : i < s+n
  · exact checkRun_spec.mp a i l h
  · exact checkRun_spec.mp b i (by omega) (by omega)

end ButheAnchor.Seven
