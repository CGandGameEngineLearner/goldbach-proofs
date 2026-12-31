import Mathlib

namespace SJet
noncomputable section
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]

def jet {m : ℕ} (b : Fin m → k) : PowerSeries k :=
  ∑ i, C (b i) * X ^ i.val

def cut (n : ℕ) (u : PowerSeries k) : Fin n → k := fun i => coeff i.val u

lemma cut_jet {m : ℕ} (b : Fin m → k) : cut m (jet b) = b := by
  funext i
  simp only [cut, jet, map_sum, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h.symm))]
  · simp

lemma cut_iff (n : ℕ) (u v : PowerSeries k) :
    cut n u = cut n v ↔ X ^ n ∣ u - v := by
  rw [X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.isLt⟩

lemma cut_add (n : ℕ) (u v : PowerSeries k) : cut n (u + v) = cut n u + cut n v := by
  ext i; simp [cut]

lemma cut_sub (n : ℕ) (u v : PowerSeries k) : cut n (u - v) = cut n u - cut n v := by
  ext i; simp [cut]

lemma cut_zero (n : ℕ) (u : PowerSeries k) : cut n u = 0 ↔ X ^ n ∣ u := by
  simpa [show cut n (0 : PowerSeries k) = 0 by ext i; simp [cut]] using cut_iff n u 0

lemma trunc (n : ℕ) (u : PowerSeries k) : X ^ n ∣ u - jet (cut n u) :=
  (cut_iff ..).mp (cut_jet _).symm

lemma jet_eq {n : ℕ} {u v : Fin n → k} (h : X ^ n ∣ jet u - jet v) : u = v := by
  simpa only [cut_jet] using (cut_iff ..).mpr h

lemma sq_sub (x y : PowerSeries k) : (x - y)^2 = x^2 - y^2 := by
  haveI : CharP (PowerSeries k) 2 := charP_of_injective_ringHom C_injective 2
  rw [CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.sub_eq_add]

lemma peel (h : PowerSeries k) (hh : coeff 1 h ≠ 0) (m : PowerSeries k)
    (hm : m = 0 ∨ constantCoeff h = 0) (d : ℕ) (x y : PowerSeries k)
    (H : X ^ (2*d) ∣ h*x^2 + (y^2 + X^d*m*y)) : X ^ d ∣ x ∧ X ^ d ∣ y := by
  induction d generalizing x y with
  | zero => simp
  | succ d ih =>
    have h0 := X_pow_dvd_iff.mp H 0 (by omega)
    have h1 := X_pow_dvd_iff.mp H 1 (by omega)
    have two : (2:k) = 0 := CharTwo.two_eq_zero
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    simp only [map_add, map_mul, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero d),
      zero_mul, add_zero] at h0
    have he : coeff 1 (X ^ (d + 1) * m * y) = 0 := by
      rcases hm with rfl|hm
      · simp
      · have hy : constantCoeff y = 0 := by simpa [hm] using h0
        rw [coeff_one_mul]
        simp [hy]
    rw [map_add, map_add, he, coeff_one_mul, coeff_one_pow, coeff_one_pow] at h1
    have hx : constantCoeff x = 0 := by simpa [two, hh] using h1
    have hy : constantCoeff y = 0 := by simpa [hx] using h0
    obtain ⟨x,rfl⟩ := X_dvd_iff.mpr hx
    obtain ⟨y,rfl⟩ := X_dvd_iff.mpr hy
    rw [show 2 * (d + 1) = 2 + 2*d by omega, pow_add,
      show h * (X * x)^2 + ((X * y)^2 + X^(d+1)*m*(X*y)) =
        X^2 * (h*x^2 + (y^2 + X^d*m*y)) by rw [pow_succ]; ring,
      mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)] at H
    obtain ⟨hx',hy'⟩ := ih x y H
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ hx',mul_dvd_mul_left _ hy'⟩

lemma high (n : ℕ) (y : PowerSeries k) (H : X^n ∣ y^2) : X ^ ((n+1)/2) ∣ y := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp
    have he := X_pow_dvd_iff.mp H 0 (by omega)
    have hy : constantCoeff y = 0 := by simpa [coeff_zero_eq_constantCoeff_apply] using he
    obtain ⟨y,rfl⟩ := X_dvd_iff.mpr hy
    by_cases hn' : n = 1
    · subst n; simp
    rw [show n = 2 + (n-2) by omega, pow_add, mul_pow,
       mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)] at H
    rw [show (n+1)/2 = (n-2+1)/2 + 1 by omega, pow_succ']
    exact mul_dvd_mul_left _ (ih (n-2) (by omega) _ H)

lemma coords [Fintype k] (n : ℕ) (h : PowerSeries k) (hh : coeff 1 h ≠ 0)
    (u : PowerSeries k) : ∃! p : (Fin ((n + 1) / 2) → k) × (Fin (n / 2) → k),
      X ^ n ∣ u - ((jet p.1)^2 + h*(jet p.2)^2) := by
  let f := fun p : (Fin ((n + 1) / 2) → k) × (Fin (n / 2) → k) =>
    cut n ((jet p.1)^2 + h*(jet p.2)^2)
  have inj : Function.Injective f := by
    intro p q he
    have hd := (cut_iff ..).mp he
    rw [add_sub_add_comm, ← mul_sub, ← sq_sub, ← sq_sub] at hd
    have H := (pow_dvd_pow X (show 2*(n/2) ≤ n by omega)).trans hd
    rw [add_comm] at H
    have hx := (peel h hh 0 (Or.inl rfl) (n/2) (jet p.2 - jet q.2)
      (jet p.1 - jet q.1) (by simpa using H)).1
    have heq := jet_eq hx
    rw [heq,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero] at hd
    exact Prod.ext (jet_eq (high n _ hd)) heq
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨inj, ?_⟩
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin, ← pow_add]
    rw [show (n+1)/2 + n/2 = n by omega]
  obtain ⟨p,hp⟩ := bij.2 (cut n u)
  exact ⟨p,(cut_iff ..).mp hp.symm,fun q hq => inj (((cut_iff ..).mpr hq).symm.trans hp.symm)⟩
end
end SJet
