import Conjectures.ArxivProblems.HoweRigidTwo.Short

/-! Complementary divisors. Fixing factors on a−1 and a+1 confines a
to a single arithmetic progression, long enough for a second moment estimate
with a different choice of parameters. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {ι : Type*} [Fintype ι] {X P Y T b u v : ℕ}
    {p : ι → ℕ} [∀ i, Fact (p i).Prime] {w : ι → ℝ}

theorem near_lcm {a : ℕ} (ha : 1 ≤ a) (hu : u ∣ a-1) (hv : v ∣ a+1) :
    u*v ≤ 2*Nat.lcm u v := by
  have hg : Nat.gcd u v ∣ 2 := by
    have hd := Nat.dvd_sub ((Nat.gcd_dvd_right u v).trans hv)
      ((Nat.gcd_dvd_left u v).trans hu)
    rwa [show a+1-(a-1) = 2 by omega] at hd
  rw [← Nat.gcd_mul_lcm u v]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) hg)

def Along (p : ι → ℕ) [∀ i, Fact (p i).Prime] (w : ι → ℝ) (T Y u v a : ℕ) : Prop :=
  T * (u*v) ≤ Y ∧ u ∣ a-1 ∧ v ∣ a+1 ∧
    ∃ D : ℕ, a^2-1 = D*(u*v) ∧ Large p w D

theorem progression (d : Data X p w)
    (hw : Periods.Window X (Fintype.card ι) P T)
    (ht : 1 ≤ T) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Y ∧ ∀ i, ¬p i ∣ a^2-1)
    (h : ∀ a ∈ A, Along p w T Y u v a) :
    u*v*(A.card*P) ≤ 8*Y := by
  by_cases hA : A.Nonempty
  · obtain ⟨x,hx⟩ := hA
    obtain ⟨hm,hux,hvx,D,hD,_⟩ := h x hx
    let t := Nat.lcm u v
    have ht0 : 0 < t := Nat.lcm_pos hu hv
    have htm : t ≤ u*v := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul _ _)
    have hty : T*t ≤ Y := (Nat.mul_le_mul_left T htm).trans hm
    have htY : t ≤ Y := (Nat.le_mul_of_pos_left t ht).trans hty
    have htn : T ≤ Y/t+1 := ((Nat.le_div_iff_mul_le ht0).mpr hty).trans (by omega)
    have hc (i : ι) : ¬ p i ∣ u*v := by
      intro hi
      apply (ha x hx).2.2 i
      rw [hD]
      exact hi.trans (Nat.dvd_mul_left _ _)
    have hct (i : ι) : (p i).Coprime t :=
      Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime (p i)) |>.mpr
        fun hi => hc i (hi.trans (Nat.lcm_dvd_mul _ _))
    have he (a : ℕ) (ha' : a ∈ A) : a ≡ x [MOD t] :=
      Nat.mod_lcm (same_left (ha _ ha').1 (ha _ hx).1 (h a ha').2.1 hux)
        (same_right (h a ha').2.2.1 hvx)
    let J := A.image (· / t)
    have hinj : J.card = A.card := card_image_iff.mpr
      fun a ha' b hb' => same_div ((he a ha').trans (he b hb').symm)
    have hsub : J ⊆ range (Y/t+1) := by
      intro j hj
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha _ ha').2.1))
    have hlarge (j : ℕ) (hj : j ∈ J) :
        0 < x % t+j*t ∧ ∃ D : ℕ, (x % t+j*t)^2-1 = D*(u*v) ∧ Large p w D := by
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hj
      rw [← show a % t = x % t from he a ha',mul_comm (a/t),Nat.mod_add_div]
      exact ⟨(ha _ ha').1,(h a ha').2.2.2⟩
    have bound := indirect d (hw.extend le_rfl htn) (u*v) (x % t) t hct hc J hsub hlarge
    rw [hinj] at bound
    have ht' : t*(Y/t+1) ≤ 2*Y := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le Y t
      omega
    calc
      _ ≤ 2*t*(2*(Y/t+1)) := Nat.mul_le_mul (near_lcm (ha _ hx).1 hux hvx) bound
      _ = 4*(t*(Y/t+1)) := by ring
      _ ≤ 4*(2*Y) := Nat.mul_le_mul_left 4 ht'
      _ = 8*Y := by ring
  · simp [not_nonempty_iff_eq_empty.mp hA]

end
end RigidTwo.Symbols
