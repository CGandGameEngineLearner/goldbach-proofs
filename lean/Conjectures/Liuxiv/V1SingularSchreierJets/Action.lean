import Conjectures.Liuxiv.V1SingularSchreierJets.Jets

namespace SJet
noncomputable section
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]

def S (e : ℕ) (y : PowerSeries k) := y^2 + X^e*y

lemma S_sub (e : ℕ) (x y : PowerSeries k) : S e (x-y) = S e x - S e y := by
  unfold S
  rw [sq_sub, mul_sub]
  abel

lemma S_eq (e n : ℕ) (x y : PowerSeries k) (h : X^n ∣ x - y) :
    cut n (S e x) = cut n (S e y) := by
  rw [cut_iff, ← S_sub, S, sq]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h _)

def action (k : Type) [Field k] [CharP k 2] (n e : ℕ) :
    (Fin n → k) →+ (Fin n → k) :=
  AddMonoidHom.mk' (fun x => cut n (S e (jet x))) (by
    intro x y
    haveI : CharP (PowerSeries k) 2 := charP_of_injective_ringHom C_injective 2
    have hd : X^n ∣ jet (x+y) - (jet x + jet y) := by
      rw [← cut_iff,cut_add,cut_jet,cut_jet,cut_jet]
    rw [S_eq e n _ _ hd, ← cut_add]
    unfold S
    rw [CharTwo.add_sq, mul_add]
    congr 1
    abel)

lemma rel_iff (n e : ℕ) (u v : PowerSeries k) :
    (∃ y, X^n ∣ u - v - S e y) ↔ cut n u - cut n v ∈ (action k n e).range := by
  rw [← cut_sub]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨cut n y, (S_eq e n _ _ (trunc n y)).symm.trans ((cut_iff ..).mpr hy).symm⟩
  · rintro ⟨x,hx⟩
    exact ⟨jet x,(cut_iff ..).mp hx.symm⟩

abbrev D (n e : ℕ) := min e (n / 2)
abbrev T (n e : ℕ) := if 2 * e < n then 2 else 1
abbrev Params (k : Type) (n e : ℕ) := (Fin (D n e) → k) × Fin (T n e)
def R (n e : ℕ) (h : PowerSeries k) (a : k) (p : Params k n e) :=
  h * (jet p.1)^2 + X^(2*e) * C ((p.2.val:k)*a)

lemma low (n e : ℕ) (h x y z : PowerSeries k) (hh : coeff 1 h ≠ 0)
    (h0 : constantCoeff h = 0)
    (hd : X^n ∣ h*x^2 + X^(2*e)*z - S e y) :
    X^(D n e) ∣ x ∧ X^(D n e) ∣ y := by
  haveI : CharP (PowerSeries k) 2 := charP_of_injective_ringHom C_injective 2
  have ha : 2 * D n e ≤ n := by unfold D; omega
  have hb : D n e ≤ e := min_le_left _ _
  have H := (pow_dvd_pow X ha).trans hd
  rw [CharTwo.sub_eq_add, add_right_comm] at H
  have hz : X^(2 * D n e) ∣ X^(2*e)*z :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hx := (dvd_add_left hz).mp H
  refine peel h hh (X^(e-D n e)) (Or.inr h0) (D n e) x y ?_
  rw [← pow_add, Nat.add_sub_of_le hb]
  exact hx

lemma scale (e : ℕ) (z : PowerSeries k) :
    S e (X^e*z) = X^(2*e) * (z^2 + z) := by
  rw [S, mul_pow, mul_comm 2 e, pow_mul]
  ring

lemma cancel (n e : ℕ) (h : 2*e < n) (z : PowerSeries k)
    (hz : X^n ∣ X^(2*e)*z) : X^(n-2*e) ∣ z := by
  have H : X^(2*e) * X^(n-2*e) ∣ X^(2*e)*z := by
    rw [← pow_add, Nat.add_sub_of_le h.le]; exact hz
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp H

lemma separate (n e : ℕ) (h : PowerSeries k) (a : k)
    (hh : coeff 1 h ≠ 0) (h0 : constantCoeff h = 0) (ha : ∀ b : k, b^2+b ≠ a)
    (p q : Params k n e)
    (he : cut n (R n e h a p) - cut n (R n e h a q) ∈ (action k n e).range) : p = q := by
  obtain ⟨y, hy⟩ := (rel_iff ..).mpr he
  unfold R at hy
  rw [add_sub_add_comm, ← mul_sub, ← sq_sub, ← mul_sub] at hy
  obtain ⟨hx,hz⟩ := low n e h _ _ _ hh h0 hy
  have eq := jet_eq hx
  refine Prod.ext eq (Fin.ext ?_)
  by_cases hn : 2*e < n
  · have hd : D n e = e := by unfold D; omega
    rw [hd] at hz
    obtain ⟨z,rfl⟩ := hz
    rw [eq, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add, scale, ← mul_sub] at hy
    have H := X_pow_dvd_iff.mp (cancel n e hn _ hy) 0 (by omega)
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_sub, constantCoeff_C, constantCoeff_C,
      map_add,map_pow,sub_eq_zero] at H
    have hp : p.2.val < T n e := p.2.isLt
    have hq : q.2.val < T n e := q.2.isLt
    simp only [T,hn,↓reduceIte] at hp hq
    by_contra hne
    apply ha (constantCoeff z)
    rw [← H]
    rcases (show (p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0) by omega) with
      ⟨hp',hq'⟩|⟨hp',hq'⟩ <;> simp [hp',hq',CharTwo.neg_eq]
  · have hp : p.2.val < T n e := p.2.isLt
    have hq : q.2.val < T n e := q.2.isLt
    simp only [T,hn,↓reduceIte] at hp hq
    omega

end
end SJet

namespace SJet
noncomputable section
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]

lemma ker_shape (n e : ℕ) (y : PowerSeries k) (hy : X^n ∣ S e y) :
    ∃ j : Fin (T n e), X^(n-D n e) ∣ y - X^e * C (j.val:k) := by
  have h : X^(D n e) ∣ y := by
    apply (low n e X 0 y 0 (by simp) (by simp) ?_).2
    simpa using hy
  by_cases hn : 2*e < n
  · have hd : D n e = e := by unfold D; omega
    rw [hd] at h ⊢
    obtain ⟨z, rfl⟩ := h
    rw [scale] at hy
    have H := cancel n e hn _ hy
    rw [show z^2+z = z * (z+1) by ring] at H
    rw [show n-e = e+(n-2*e) by omega, pow_add]
    by_cases hz : constantCoeff z = 0
    · have un : IsUnit (z+1) := isUnit_iff_constantCoeff.mpr (by simp [hz])
      refine ⟨⟨0,by simp [T,hn]⟩, ?_⟩
      simp only [Nat.cast_zero, map_zero, mul_zero,sub_zero]
      exact mul_dvd_mul_left _ (un.dvd_mul_right.mp H)
    · have un : IsUnit z := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hz)
      refine ⟨⟨1,by simp [T,hn]⟩, ?_⟩
      haveI : CharP (PowerSeries k) 2 := charP_of_injective_ringHom C_injective 2
      rw [← mul_sub, Nat.cast_one, map_one, CharTwo.sub_eq_add]
      exact mul_dvd_mul_left _ (un.dvd_mul_left.mp H)
  · have hd : D n e = n/2 := by unfold D; omega
    rw [hd] at h ⊢
    have hxy : X^n ∣ X^e * y :=
      (pow_dvd_pow X (show n ≤ e+n/2 by omega)).trans (by
        rw [pow_add]; exact mul_dvd_mul_left _ h)
    have hh := high n y ((dvd_add_left hxy).mp hy)
    refine ⟨⟨0,by simp [T,hn]⟩, ?_⟩
    simp only [Nat.cast_zero, map_zero, mul_zero,sub_zero]
    rw [show n-n/2 = (n+1)/2 by omega]
    exact hh

lemma ker_bound (k : Type) [Field k] [Fintype k] [CharP k 2] (n e : ℕ) :
    Nat.card (action k n e).ker ≤ Nat.card (Params k n e) := by
  classical
  let f : Params k n e → (Fin n → k) := fun p =>
    cut n (X^(n-D n e) * jet p.1 + X^e * C (p.2.val : k))
  have all (x : (action k n e).ker) : ∃ p, f p = x.val := by
    have hx : cut n (S e (jet x.val)) = 0 := x.property
    obtain ⟨j, y, hy⟩ := ker_shape n e _ ((cut_zero ..).mp hx)
    refine ⟨(cut (D n e) y,j), ?_⟩
    apply Eq.symm
    refine (cut_jet x.val).symm.trans ?_
    change cut n (jet x.val) =
      cut n (X^(n-D n e) * jet (cut (D n e) y) + X^e * C (j.val : k))
    rw [cut_iff, add_comm (_ * jet _), sub_add_eq_sub_sub,hy,← mul_sub]
    have hp := mul_dvd_mul_left ((X : PowerSeries k)^(n-D n e)) (trunc (D n e) y)
    rw [← pow_add,Nat.sub_add_cancel (show D n e ≤ n by unfold D; omega)] at hp
    exact hp
  choose g hg using all
  apply Nat.card_le_card_of_injective g
  intro x y he
  exact Subtype.ext ((hg x).symm.trans ((congrArg f he).trans (hg y)))

end
end SJet
