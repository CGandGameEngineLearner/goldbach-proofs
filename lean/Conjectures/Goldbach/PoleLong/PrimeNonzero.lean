import Conjectures.Goldbach.PoleLong.PrimeSquares

/-! Exact nonvanishing on a fixed progression, including every prime in it. -/
noncomputable section
namespace HeckeShadow.Jacobi
open MetaMathlibExt PowerSeries Finset

theorem jacobi_support {i : ℕ} (hi : coeff i jacobiCubeSeries ≠ 0) :
    ∃ t, tri t = i := by
  by_contra! h
  exact hi (coeff_jacobiCubeSeries_eq_zero h)

theorem only_two {n r s i j : ℕ} (hp : (4*n+1).Prime)
    (hrs : s < r) (hr : tri r + tri s = n) (hij : i+j=n)
    (hi : coeff i jacobiCubeSeries ≠ 0) (hj : coeff j jacobiCubeSeries ≠ 0) :
    (i,j) = (tri r,tri s) ∨ (i,j) = (tri s,tri r) := by
  obtain ⟨u,rfl⟩ := jacobi_support hi
  obtain ⟨v,rfl⟩ := jacobi_support hj
  rcases le_total v u with h|h
  · obtain ⟨rfl,rfl⟩ := unique_tri hp hr hij hrs.le h
    exact Or.inl rfl
  · rw [add_comm] at hij
    obtain ⟨rfl,rfl⟩ := unique_tri hp hr hij hrs.le h
    exact Or.inr rfl

theorem jacobi_square {n r s : ℕ} (hp : (4*n+1).Prime)
    (hrs : s < r) (hr : tri r + tri s = n) :
    coeff n (jacobiCubeSeries^2) =
      2*(coeff (tri r) jacobiCubeSeries * coeff (tri s) jacobiCubeSeries) := by
  let T := Finset.HasAntidiagonal.antidiagonal n
  have h₁ : (tri r,tri s) ∈ T := by simpa [T] using hr
  have hne : tri s ≠ tri r := by
    have hl : tri s < tri r := by nlinarith [twice_tri s,twice_tri r]
    exact hl.ne
  have h₂ : (tri s,tri r) ∈ T.erase (tri r,tri s) :=
    mem_erase.mpr ⟨fun he => hne (congrArg Prod.fst he),by simpa [T,add_comm] using hr⟩
  rw [sq,coeff_mul,← add_sum_erase _ _ h₁,sum_eq_single_of_mem _ h₂]
  · dsimp only
    ring
  · rintro ⟨i,j⟩ hij h
    obtain ⟨hn,ht⟩ := mem_erase.mp hij
    have ht' : i+j=n := by simpa [T] using ht
    by_contra he
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he
    exact (only_two hp hrs hr ht' hu hv).elim hn h

theorem prime_mod_four {p : ℕ} (hp : p.Prime) (h : p%4=1) :
    coeffTau p ≡ 2 [ZMOD 4] := by
  obtain ⟨n,rfl⟩ : ∃ n, p = 4*n+1 := ⟨p/4,by omega⟩
  obtain ⟨r,s,hrs,hr⟩ := prime_tri hp
  apply (tau_mod_four n).trans
  rw [jacobi_square hp hrs hr]
  simpa using (Int.ModEq.refl (n:=4) (2:ℤ)).mul ((odd_sign r).mul (odd_sign s))

theorem prime_nonzero {p : ℕ} (hp : p.Prime) (h : p%4=1) : coeffTau p ≠ 0 := by
  intro he
  have hm := prime_mod_four hp h
  rw [he] at hm
  exact (by decide : ¬ (0:ℤ) ≡ 2 [ZMOD 4]) hm

end HeckeShadow.Jacobi
