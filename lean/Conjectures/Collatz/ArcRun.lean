import Mathlib

namespace OddRun

private lemma telescope {d : ℕ} (f : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, d*f (i+1) = 3*f i) :
    d^n*f n = 3^n*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    rw [pow_succ,mul_assoc,step n (by omega),pow_succ]
    nlinarith

/-- Interpolate a rational geometric progression by even positive integers. -/
private lemma interpolate {d x y n : ℕ} (hd : 0 < d) (hc : d.Coprime 3)
    (e : d^n * y = 3^n * x) (hy : 0 < y) (ey : 2 ∣ y) :
    ∃ f : ℕ → ℕ, f 0 = x ∧ f n = y ∧ (∀ i, 0 < f i ∧ 2 ∣ f i) ∧
      (∀ i < n, d*f (i+1) = 3*f i) := by
  obtain ⟨a,ha⟩ := ((hc.pow_left n).pow_right n).dvd_of_dvd_mul_left
    (show d^n ∣ 3^n*x from ⟨y,e.symm⟩)
  have he : y = 3^n*a := by
    apply Nat.mul_left_cancel (pow_pos hd n)
    rw [e,ha]; ring
  rw [he] at hy ey
  have pa := Nat.pos_of_mul_pos_left hy
  have da := ((by decide : Nat.Coprime 2 3).pow_right n).dvd_of_dvd_mul_left ey
  refine ⟨fun i => 3^i*d^(n-i)*a,by simpa using ha.symm,by simpa using he.symm,
    fun i => ⟨by positivity,dvd_mul_of_dvd_right da _⟩,?_⟩
  intro i hi
  dsimp only
  rw [show n-i=n-(i+1)+1 by omega,pow_succ d,pow_succ]
  ring

end OddRun
open OddRun

theorem Conjectures.Collatz.ArcRun : (by
  classical
  exact (let run : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q p z u v =>
      0 < u ∧ 0 < v ∧ q % 4 = 3 ∧ p % 8 = 1 ∧ 1 < p ∧ z % 4 = 3 ∧
      2 ^ u * (p + 1) = 3 ^ u * (q + 1) ∧
      4 ^ v * (z - 1) = 3 ^ v * (p - 1); (∀ q p z u v : ℕ, run q p z u v ↔
      (0 < u ∧ 0 < v ∧ q % 4 = 3 ∧ z % 4 = 3 ∧
      ∃ x : ℕ → ℕ, x 0 = q ∧ x u = p ∧ x (u + v) = z ∧
        (∀ i : ℕ, i ≤ u + v → 1 < x i ∧ x i % 2 = 1) ∧
        (∀ i : ℕ, i < u → 2 * x (i + 1) = 3 * x i + 1) ∧
        (∀ j : ℕ, j < v → 4 * x (u + j + 1) = 3 * x (u + j) + 1))))) := by
  intro run q p z u v
  constructor
  · rintro ⟨hu,hv,hq,hp,bp,hz,rise,fall⟩
    obtain ⟨f,f0,fu,fg,fr⟩ := interpolate (by decide : 0 < 2) (by decide)
      rise (by omega) (by omega)
    obtain ⟨g,g0,gv,gg,gr⟩ := interpolate (by decide : 0 < 4) (by decide)
      fall (by omega) (by omega)
    have fbig (i) (hi : i ≤ u) : 4 ≤ f i := by
      induction i with
      | zero => omega
      | succ i ih => have := ih (by omega); have := fr i hi; omega
    let x (i : ℕ) := if i ≤ u then f i - 1 else g (i-u)+1
    have left (i) (hi : i ≤ u) : x i = f i - 1 := ite_eq_left hi
    have right (j) : x (u+j) = g j + 1 := by
      unfold x
      rw [Nat.add_sub_cancel_left]
      split
      · have : j=0 := by omega
        subst j; simp only [add_zero]; omega
      · rfl
    refine ⟨hu,hv,hq,hz,x,by rw [left _ (by omega),f0]; omega,
      by rw [left _ le_rfl,fu]; omega,by rw [right,gv]; omega,?_,?_,?_⟩
    · intro i hi
      by_cases h : i ≤ u
      · rw [left i h]
        have := fbig i h
        have := fg i
        omega
      · have hh := gg (i-u)
        simp only [x,ite_eq_right h]; omega
    · intro i hi
      rw [left (i+1) hi,left i (by omega)]
      have eq := fr i hi
      have h1 := fbig (i+1) hi
      have h2 := fbig i (by omega)
      clear * - eq h1 h2
      omega
    · intro j hj
      rw [Nat.add_assoc,right,right]
      have := gr j hj
      omega
  · rintro ⟨hu,hv,hq,hz,x,f0,fu,gv,hx,fr,gr⟩
    have peak := hx u (by omega)
    have odd := hx (u+1) (by omega)
    have e := gr 0 hv
    rw [add_zero] at e
    refine ⟨hu,hv,hq,by omega,by omega,hz,?_,?_⟩
    · have h := telescope (d := 2) (fun i => x i + 1) u (by
        intro i hi; have := fr i hi; omega)
      simpa only [fu,f0] using h
    · have h := telescope (d := 4) (fun j => x (u+j) - 1) v (by
        intro j hj
        have a := hx (u+j) (by omega)
        have b := hx (u+j+1) (by omega)
        have := gr j hj
        rw [← Nat.add_assoc]; omega)
      simpa only [gv,add_zero,fu] using h
