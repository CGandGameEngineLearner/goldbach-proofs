import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


private theorem cube_sep {a b : ℤ} (hc : IsCoprime a b) {t : ℚ} (ht : t ^ 3 = (↑(a*b) : ℚ)) :
    ∃ d : ℤ, a = d^3 := by
  have hd := congrArg Rat.den ht
  rw [Rat.den_pow, Rat.den_intCast] at hd
  have hone : t.den = 1 := by
    by_contra hn
    have hn' : 1 < t.den := by have := t.den_nz; omega
    have hh := Nat.pow_lt_pow_left hn' (by decide : 3 ≠ 0)
    simp [hd] at hh
  rw [← (Rat.den_eq_one_iff t).mp hone] at ht
  have hi : a*b = t.num^3 := by exact_mod_cast ht.symm
  have h := congrArg Int.natAbs hi
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  have hk : IsUnit (gcd a.natAbs b.natAbs) := by
    change IsUnit (Nat.gcd _ _)
    rw [(Int.isCoprime_iff_nat_coprime.mp hc).gcd_eq_one]
    exact isUnit_one
  obtain ⟨d,he⟩ := exists_eq_pow_of_mul_eq_pow hk h
  have hd' : (a.natAbs:ℤ) = (d:ℤ)^3 := by exact_mod_cast he
  rcases le_total 0 a with ha|ha
  · exact ⟨d, by simpa [Int.natCast_natAbs, abs_of_nonneg ha] using hd'⟩
  · refine ⟨-(d:ℤ), ?_⟩
    rw [Int.natCast_natAbs,abs_of_nonpos ha] at hd'
    rw [show (-(d:ℤ))^3 = -((d:ℤ)^3) by ring, ← hd', neg_neg]

private theorem switch26 : (by
  classical
  exact (∀ z h : ℚ, h*(h+1)=z^3 → z=0 ∧ (h=0 ∨ h= -1))) := by
  intro z h he
  have hz : z = 0 := by
    by_contra hne
    let a := h.num
    let b := (h.den:ℤ)
    let t := z * (h.den:ℚ)
    have hb : b ≠ 0 := by unfold b; exact_mod_cast h.den_nz
    have ht : t ≠ 0 := mul_ne_zero hne (by exact_mod_cast h.den_nz)
    have hcop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using h.reduced)
    have hx : IsCoprime a (a+b) := by simpa using hcop.mul_add_left_right 1
    have hy : IsCoprime (a+b) b := by simpa using hcop.add_mul_left_left 1
    have hh : t^3 = (↑(a*(b*(a+b))) : ℚ) := by
      unfold t a b
      push_cast
      rw [← Rat.mul_den_eq_num h, mul_pow, ← he]
      ring
    obtain ⟨u,hu⟩ := cube_sep (hcop.mul_right hx) hh
    obtain ⟨v,hv⟩ := cube_sep (hcop.symm.mul_right hy.symm) (t := t) (by rw [hh]; congr 1; ring)
    obtain ⟨w,hw⟩ := cube_sep (hx.symm.mul_right hy) (t := t) (by rw [hh]; congr 1; ring)
    have hprod : a*(b*(a+b)) ≠ 0 := by
      intro hm
      rw [hm, Int.cast_zero] at hh
      exact pow_ne_zero 3 ht hh
    have hu0 : u ≠ 0 := by intro h0; apply hprod; simp [hu,h0]
    have hv0 : v ≠ 0 := by intro h0; apply hb; simp [hv,h0]
    have hw0 : w ≠ 0 := by intro h0; apply hprod; rw [hw,h0]; simp
    exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree u v w hu0 hv0 hw0
      (by rw [← hu, ← hv, ← hw])
  refine ⟨hz, ?_⟩
  rw [hz,zero_pow (by decide : 3 ≠ 0),mul_eq_zero] at he
  exact he.imp_right (fun he => eq_neg_of_add_eq_zero_left he)


private theorem sel26 : (by
  classical
  exact ∀ n m D : ℕ, ∀ P : Fin m → MvPolynomial (Fin n) ℤ, (∀ i, (P i).totalDegree ≤ D) → ∃ H : MvPolynomial (Option (Fin n)) ℤ, H.totalDegree ≤ max (4*D+2*(m-1)) (3*m) ∧ ∀ z : ℚ, ∀ x : (Fin n → ℚ), (MvPolynomial.aeval (fun i : Option (Fin n) => i.elim z x) H = 0 ↔ ∃ i : Fin m, z = 2*((i.val:ℚ)+1) ∧ MvPolynomial.aeval x (P i) = 0)) := by
  classical
  intro n m D P hP
  let A : Fin m → MvPolynomial (Option (Fin n)) ℤ := fun i =>
    MvPolynomial.X none - MvPolynomial.C (2*((i.val:ℤ)+1))
  let F := fun s : Finset (Fin m) => ∏ i ∈ s, A i
  let R := fun i => MvPolynomial.rename (@some (Fin n)) (P i)
  let U := (Finset.univ : Finset (Fin m))
  have hF (s : Finset (Fin m)) : (F s).totalDegree ≤ s.card := by
    apply (MvPolynomial.totalDegree_finsetProd s A).trans
    calc
      _ ≤ ∑ _i ∈ s, 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact (MvPolynomial.totalDegree_sub_C_le _ _).trans
          (MvPolynomial.totalDegree_X none).le
      _ = _ := by simp
  refine ⟨F U ^ 2 + ∑ i : Fin m, (R i * F (U.erase i)) ^ 2, ?_, ?_⟩
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_pow _ _).trans
      have hb := hF U
      simp only [U, Finset.card_univ, Fintype.card_fin] at hb
      unfold U
      omega
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      apply (MvPolynomial.totalDegree_pow _ _).trans
      have hr : (R i).totalDegree ≤ D := (MvPolynomial.totalDegree_rename_le _ _).trans (hP i)
      have hb := hF (U.erase i)
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hb
      have ht := MvPolynomial.totalDegree_mul (R i) (F (U.erase i))
      omega
  intro z x
  let ev := MvPolynomial.aeval (R := ℤ) (fun i : Option (Fin n) => i.elim z x)
  have hf (s : Finset (Fin m)) :
      ev (F s) = 0 ↔ ∃ i ∈ s, z = 2*((i.val:ℚ)+1) := by
    simp [ev, F, A, map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hr (i : Fin m) : ev (R i) = MvPolynomial.aeval x (P i) := by
    exact MvPolynomial.aeval_rename _ _ _
  change ev _ = 0 ↔ _
  rw [map_add, map_pow, map_sum]
  simp only [map_pow, map_mul, hr]
  constructor
  · intro h
    have h₁ : ev (F U) = 0 := by
      have hn := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin m) _ =>
        sq_nonneg (MvPolynomial.aeval x (P i) * ev (F (U.erase i)))
      nlinarith [sq_nonneg (ev (F U))]
    obtain ⟨i,_,hi⟩ := (hf U).mp h₁
    refine ⟨i,hi,?_⟩
    rw [h₁, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i
      (Finset.mem_univ i)
    have hz : ev (F (U.erase i)) ≠ 0 := by
      intro he'
      obtain ⟨j,hj,hj'⟩ := (hf _).mp he'
      have hv : (j.val:ℚ) = i.val := by linarith
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast hv))
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_right hz
  · rintro ⟨i,hi,hp⟩
    rw [(hf U).mpr ⟨i,Finset.mem_univ i,hi⟩, zero_pow (by decide : 2 ≠ 0), zero_add]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji : j = i
    · simp [hji,hp]
    · have hz := (hf (U.erase j)).mpr ⟨i,Finset.mem_erase.mpr
        ⟨Ne.symm hji,Finset.mem_univ i⟩,hi⟩
      simp [hz]

theorem Conjectures.CenterManuscripts.HqqEllipticSelector : (by
  classical
  exact ∀ n m : ℕ, ∀ P : Fin m → MvPolynomial (Fin n) ℤ, ∃ H : MvPolynomial (Option (Fin n)) ℤ, ∀ z : ℚ, ∀ x : (Fin n → ℚ), let h : ℚ := MvPolynomial.aeval (fun i : Option (Fin n) => i.elim z x) H; let g := ∏ i : Fin m, (z-2*((i.val:ℚ)+1)); 0 ≤ h ∧ (h*(h+1)=g^3 ↔ ∃ i : Fin m, z = 2*((i.val:ℚ)+1) ∧ MvPolynomial.aeval x (P i) = 0)) := by
  classical
  intro n m P
  let D := Finset.univ.sup fun i => (P i).totalDegree
  obtain ⟨H,_,hh⟩ := sel26 n m D P (fun i => Finset.le_sup (f := fun j => (P j).totalDegree) (Finset.mem_univ i))
  refine ⟨H^2,?_⟩
  intro z x h g
  have h0 : 0 ≤ h := by unfold h; rw [map_pow]; exact sq_nonneg _
  have ha : h = 0 ↔ ∃ i : Fin m, z = 2*((i.val:ℚ)+1) ∧ MvPolynomial.aeval x (P i) = 0 := by
    unfold h
    rw [map_pow, sq_eq_zero_iff]
    exact hh z x
  refine ⟨h0,?_,?_⟩
  · intro he
    apply ha.mp
    rcases (switch26 g h he).2 with hr | hr
    · exact hr
    · linarith
  · intro hb
    have hz := ha.mpr hb
    obtain ⟨i,hi,_⟩ := hb
    have hg : g = 0 := by
      unfold g
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi,sub_self]
    simp [hz,hg]
