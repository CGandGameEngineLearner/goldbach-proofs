import Mathlib.Tactic.NormNum.Prime
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Base
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Bound

/- Apache-2.0. The arithmetic reduction uses the community theorem
QuadDujellaCriterion and Taoyu Zhu's ordinary covering chain. -/
namespace OrdinaryQ

theorem test_eq {z g h : ℤ} (he : z^2 = g*h) :
    test z g = g^3*((h-g)*(h-9*g)*(9*h-g)) := by
  unfold test
  rw [he]
  ring

theorem three_unit {z : ℤ} (hn : ¬ (3:ℤ) ∣ z) : (3:ℤ) ∣ z^2-1 := by
  rw [show z^2-1 = (z+1)*(z-1) by ring]
  rcases (show 3 ∣ z+1 ∨ 3 ∣ z-1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right h _

theorem witness (crit : Criterion) {m c d p : ℕ} {z h : ℤ} (hm : 0 < m) (hp : p.Prime) (ho : 2 < p)
    (hc : c = 2 ∨ ¬ 2 ∣ z) (hd : c*d*p ∣ m) (he : z^2 = (d:ℤ)*h)
    (hh : (p:ℤ) ∣ h-d ∨ (5 ≤ p ∧ (p:ℤ) ∣ (h-d)*(h-9*d)*(9*h-d))) :
    Q m (((c:ℤ)*z)^2) := by
  obtain ⟨l,rfl⟩ := hd
  refine (rows crit hm _).mpr ⟨c*d,p*l,c*h,by ring,by push_cast; rw [mul_pow, he]; ring,?_,?_⟩
  · push_cast
    rcases hc with rfl|hc
    · norm_num; omega
    have hx := mt (fun h2 : (2:ℤ) ∣ z^2 => Int.prime_two.dvd_of_dvd_pow h2) hc
    rw [he, Int.prime_two.dvd_mul] at hx
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ h-d) _
  · have hp5 : p = 3 ∨ 5 ≤ p := by
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    push_cast
    rcases hh with h1|⟨h5,h1⟩
    · have h2 : (p:ℤ) ∣ c*h-c*d := by rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _
      rcases hp5 with rfl|h5
      · exact Or.inr (Or.inl ⟨dvd_mul_right _ _,by simpa using h2⟩)
      exact Or.inr (Or.inr (Or.inr ⟨p,hp,h5,dvd_mul_right _ _,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨p,hp,h5,dvd_mul_right _ _,?_⟩))
      convert dvd_mul_of_dvd_right h1 ((c:ℤ)^3) using 1
      ring

theorem win_root (crit : Criterion) {m c B : ℕ} {z : ℤ} (hm : 0 < m) (hw : Win m B)
    (hc : c = 1 ∨ c = 2) (hz : c = 2 ∨ ¬ 2 ∣ z) (hd : c*B ∣ m)
    (hb : (B:ℤ) ∣ z^2) : Q m (((c:ℤ)*z)^2) := by
  have step (A p : ℕ) (hp : p.Prime) (ho : 2 < p) (hf : ¬ p ∣ A) (hv : Covered A p)
      (ha : c*A ∣ m) (ha' : (A:ℤ) ∣ z^2) (hp' : p ∣ m) :
      (c*(A*p) ∣ m) ∧ (¬ (p:ℤ) ∣ z → Q m (((c:ℤ)*z)^2)) := by
    have hpc : ¬ p ∣ c := by
      intro h
      have := Nat.le_of_dvd (by omega : 0 < c) h
      omega
    have hcat := (hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul hpc hf)).symm.mul_dvd_of_dvd_of_dvd ha hp'
    refine ⟨by rwa [← mul_assoc], ?_⟩
    intro hn
    by_cases hp3 : p = 3
    · subst p
      refine witness crit (d:=1) (h:=z^2) hm hp ho hz ?_ (by simp) (Or.inl ?_)
      · exact dvd_trans (by simpa using mul_dvd_mul_right (mul_dvd_mul_left c (one_dvd A)) 3) hcat
      · norm_num at hn ⊢
        exact three_unit hn
    obtain ⟨d, hda, ht⟩ := hv.resolve_left hp3 z hn
    obtain ⟨h,he⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hda) ha'
    have h5 : 5 ≤ p := by
      by_contra! hlt
      rcases (show p = 3 ∨ p = 4 by omega) with rfl|rfl
      · exact hp3 rfl
      · norm_num at hp
    refine witness crit hm hp ho hz (dvd_trans (mul_dvd_mul_right (mul_dvd_mul_left c hda) p) hcat)
      he (Or.inr ⟨h5,?_⟩)
    rw [test_eq he] at ht
    have pi := Nat.prime_iff_prime_int.mp hp
    exact (pi.dvd_mul.mp ht).resolve_left fun h3 =>
      hf (dvd_trans (Int.natCast_dvd_natCast.mp (pi.dvd_of_dvd_pow h3)) hda)
  induction hw with
  | @finish A p hp ho hf hv hs =>
    obtain ⟨_,hq⟩ := step A p hp ho hf hv hd hb (dvd_trans (dvd_mul_right _ _) hs)
    by_cases h : (p:ℤ) ∣ z
    · obtain ⟨u,rfl⟩ := h
      have hcp : ¬ p ∣ c := fun e => by
        have := Nat.le_of_dvd (by omega : 0 < c) e
        omega
      have hd' := ((hp.coprime_iff_not_dvd.mpr hcp).symm.pow_right 2).mul_dvd_of_dvd_of_dvd
        (dvd_trans (dvd_mul_right _ _) hd) (by simpa [sq] using hs)
      refine witness crit (d:=p) (h:=p*u^2) hm hp ho hz (by rwa [mul_assoc, ← sq]) (by ring) ?_
      exact Or.inl (dvd_sub (dvd_mul_right _ _) (dvd_refl _))
    exact hq h
  | @more A p hp ho hf hv hp' _ ih =>
    obtain ⟨hm',hq⟩ := step A p hp ho hf hv hd hb hp'
    by_cases h : (p:ℤ) ∣ z
    · apply ih hm'
      rw [Nat.cast_mul]
      have hco := Int.isCoprime_iff_nat_coprime.mpr
        (by simpa using (hp.coprime_iff_not_dvd.mpr hf).symm : Nat.Coprime (A:ℤ).natAbs (p:ℤ).natAbs)
      exact hco.mul_dvd hb (dvd_pow h (by decide : 2 ≠ 0))
    exact hq h

end OrdinaryQ


/- Apache-2.0. The six layers follow Taoyu Zhu's ordinary covering chain.
Arithmetic input via QuadDujellaCriterion. -/
namespace OrdinaryQ

inductive Layer : ℕ → ℕ → ℕ → Prop
  | a1 : Layer 2 2 1
  | a2 : Layer 4 2 1
  | a3 : Layer 8 2 1
  | a4 : Layer 16 4 4
  | a5 : Layer 32 8 16
  | a6 : Layer 64 16 32

variable {A R T m : ℕ}

theorem Layer.win (crit : Criterion) (hl : Layer A R T) (hm : 0 < m) (ha : A ∣ m) (hw : Win m T) :
    V m := by
  intro z
  by_cases hz : 2 ∣ z
  · by_cases hr : (R:ℤ) ∣ z
    · obtain ⟨y,rfl⟩ := hz
      have hy : (T:ℤ) ∣ y^2 := by
        have : ∃ k : ℤ, (k ∣ y) ∧ (T:ℤ) ∣ k^2 := by
          cases hl
          · exact ⟨1,one_dvd _,by simp⟩
          · exact ⟨1,one_dvd _,by simp⟩
          · exact ⟨1,one_dvd _,by simp⟩
          · exact ⟨2,by norm_num at hr; omega,by norm_num⟩
          · exact ⟨4,by norm_num at hr; omega,by norm_num⟩
          · exact ⟨8,by norm_num at hr; omega,by norm_num⟩
        obtain ⟨k,hk,ht⟩ := this
        exact dvd_trans ht (pow_dvd_pow_of_dvd hk _)
      exact win_root crit (c:=2) hm hw (Or.inr rfl) (Or.inl rfl)
        (dvd_trans (by cases hl <;> decide : 2*T ∣ A) ha) hy
    apply easy_root crit hm hz
    cases hl <;> norm_num at hr <;> omega
  by_cases h8 : 8 ∣ m
  · exact odd_root crit hm h8 hz
  have ht : T = 1 := by cases hl <;> omega
  simpa using win_root crit (c:=1) (z:=z) hm hw (Or.inl rfl) (Or.inr hz)
    (by simp [ht]) (by simp [ht])

theorem Layer.dvd128 (hl : Layer A R T) : A ∣ 128 ∧ R ∣ 128 ∧ T ∣ 128 ∧ 2 ∣ R := by
  cases hl <;> decide

theorem two_force {g h z : ℤ} (he : z^2 = g*h) {k : ℕ}
    (hz : (2:ℤ)^k ∣ z) (hh : (2:ℤ)^k ∣ h-g) : (2:ℤ)^k ∣ g := by
  induction k generalizing z g h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hz hh ⊢
    have h2 : (2:ℤ) ∣ z := dvd_trans (dvd_mul_right _ _) hz
    have h3 : (2:ℤ) ∣ h-g := dvd_trans (dvd_mul_right _ _) hh
    have h4 : (2:ℤ) ∣ g*h := he ▸ dvd_pow h2 (by decide : 2 ≠ 0)
    have h5 := Int.prime_two.dvd_mul.mp h4
    obtain ⟨x,rfl⟩ := h2
    obtain ⟨u,rfl⟩ := (show (2:ℤ) ∣ g by omega)
    obtain ⟨v,rfl⟩ := (show (2:ℤ) ∣ h by omega)
    rw [← mul_sub] at hh
    rw [mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)] at hz hh ⊢
    exact ih (show x^2 = u*v by nlinarith) hz hh

theorem Layer.no_two (hl : Layer A R T) {g l : ℕ} {h z : ℤ}
    (hm : ¬ 2*A ∣ g*l) (hz : (R:ℤ) ∣ z) (he : z^2 = g*h) (hg : 2 ∣ g)
    (hl8 : 8 ∣ l) (h16 : (16:ℤ) ∣ h-g ∨ 16 ∣ h-9*g) : False := by
  have hh : (16:ℤ) ∣ h-g := by omega
  have hr : (R:ℤ) ∣ h-g := dvd_trans (by cases hl <;> norm_num : (R:ℤ) ∣ 16) hh
  have hr' : R ∣ g := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, R = 2^k := by
      cases hl
      · exact ⟨1,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    rw [hk] at hz hr ⊢
    push_cast at hz hr
    exact_mod_cast two_force he hz hr
  exact hm (dvd_trans (by cases hl <;> decide : 2*A ∣ R*8) (mul_dvd_mul hr' hl8))

theorem Layer.cap (hl : Layer A R T) {g P z w : ℕ}
    (hg : g ∣ A*P) (hz : z = R*w) (hw : ¬ 2 ∣ w)
    (hd : 2*g ∣ z^2) : g ∣ 2*T*P := by
  by_cases h : A ∣ 2*T
  · exact dvd_trans hg (mul_dvd_mul_right h P)
  have hR : R^2 ∣ 2*(2*T) := by cases hl <;> norm_num at *
  rw [hz,mul_pow] at hd
  have h1 : g ∣ 2*T*w^2 := by
    have h2 := dvd_trans hd (mul_dvd_mul_right hR (w^2))
    rw [mul_assoc 2, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
    exact h2
  have hc : Nat.Coprime A (w^2) :=
    (((Nat.prime_two.coprime_iff_not_dvd.mpr hw).pow_left 7).of_dvd_left hl.dvd128.1).pow_right _
  have h2 : g ∣ (2*T*P)*A := dvd_trans hg ⟨2*T,by ring⟩
  have h3 : g ∣ (2*T*P)*w^2 := dvd_trans h1 ⟨P,by ring⟩
  have hh := Nat.dvd_gcd h2 h3
  rwa [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hh

end OrdinaryQ


/- Apache-2.0. The obstruction uses the CRT argument of Taoyu Zhu, revision
cb90d9b7bb, with the community QuadDujellaCriterion as arithmetic input. -/
namespace OrdinaryQ

theorem avoid {n B N : ℕ} (hn : n ≠ 0) (hN : 0 < N) (hco : Nat.Coprime (2*N) n)
    (hstop : ∀ p : ℕ, p.Prime → p ∣ n → ¬ Covered B p) :
    ∃ y k : ℕ, y = N*(1+2*k) ∧ Nat.Coprime y n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → ∀ d : ℕ, d ∣ B → ¬ (p:ℤ) ∣ test y d := by
  classical
  have hx (p : ℕ) (hp : p ∈ n.primeFactors) :
      ∃ x : ℤ, ¬ (p:ℤ) ∣ x ∧ ∀ d : ℕ, d ∣ B → ¬ (p:ℤ) ∣ test x d := by
    have hh := hstop p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    unfold Covered at hh
    push Not at hh
    exact hh.2
  choose! x h1 h2 using hx
  let a := fun p : ℕ => (Int.emod (x p) p).toNat
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset a id n.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ hi _ hj he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr he)
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hco N b
  have hc (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : (y:ℤ) ≡ x p [ZMOD p] := by
    have ht : y ≡ a p [MOD p] := (Nat.ModEq.of_dvd hd hy').trans (hb p (hp.mem_primeFactors hd hn))
    apply (Int.natCast_modEq_iff.mpr ht).trans
    unfold a
    erw [Int.toNat_of_nonneg (Int.emod_nonneg (x p) (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))]
    exact Int.mod_modEq _ _
  refine ⟨y,y/(2*N),?_,?_,?_⟩
  · have ht := Nat.mod_add_div y (2*N)
    unfold Nat.ModEq at hy
    rw [hy, Nat.mod_eq_of_lt (by omega : N < 2*N)] at ht
    refine ht.symm.trans ?_
    ring
  · by_contra h
    obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact h1 p (hp.mem_primeFactors hd' hn) ((hc p hp hd').dvd_iff.mp (by exact_mod_cast hd))
  · intro p hp hd d hd'
    have h := (hc p hp hd).pow 2
    exact mt ((((h.sub_right ((d:ℤ)^2)).mul (h.sub_right (9*(d:ℤ)^2))).mul
      ((h.mul_left 9).sub_right ((d:ℤ)^2))).dvd_iff.mp) (h2 p (hp.mem_primeFactors hd hn) d hd')

end OrdinaryQ

namespace OrdinaryQ

theorem bad_used {p g : ℕ} {h z : ℤ} (hp : p.Prime) (_ho : 2 < p)
    (hg : ¬ p ∣ g) (he : z^2 = g*h) (hz : (p:ℤ) ∣ z) :
    ¬ (p:ℤ) ∣ h-g ∧ (5 ≤ p → ¬ (p:ℤ) ∣ (h-g)*(h-9*g)*(9*h-g)) := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : ¬ (p:ℤ) ∣ (g:ℤ) := by exact_mod_cast hg
  have hh := (hi.dvd_mul.mp (show (p:ℤ) ∣ g*h from he ▸ dvd_pow hz (by decide : 2 ≠ 0))).resolve_left hn
  have aux (a b : ℤ) (ha : (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) : ¬ (p:ℤ) ∣ a-b :=
    fun h1 => hb (by simpa using dvd_sub ha h1)
  refine ⟨aux _ _ hh hn, fun h5 => ?_⟩
  have h9 : ¬ (p:ℤ) ∣ 9 := by
    intro h
    have h3 := hi.dvd_of_dvd_pow (show (p:ℤ) ∣ (3:ℤ)^2 by norm_num; exact h)
    have h3' : p ∣ 3 := by exact_mod_cast h3
    have := Nat.le_of_dvd (by decide : 0 < 3) h3'
    omega
  rw [hi.dvd_mul, hi.dvd_mul]
  exact fun h1 => h1.elim (fun e => e.elim (aux _ _ hh hn)
    (aux _ _ hh (fun h2 => hn ((hi.dvd_mul.mp h2).resolve_left h9))))
    (aux _ _ (dvd_mul_of_dvd_right hh _) hn)

end OrdinaryQ

namespace OrdinaryQ

theorem Layer.stuck (crit : Criterion) {A R T m P n : ℕ} (hl : Layer A R T) (hm : 0 < m)
    (heq : m = A*P*n) (hP : ¬ 2 ∣ P) (hn : ¬ 2 ∣ n)
    (hu : ∀ p : ℕ, p.Prime → p ∣ P → ¬ p*p ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → ¬ Covered (T*P) p) : ¬ V m := by
  intro hv
  have hpn : Nat.Coprime P n := by
    by_contra hc
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hu p hp h1 (heq.symm ▸ mul_dvd_mul (dvd_mul_of_dvd_right h1 A) h2)
  have hpn2 := Nat.prime_two.not_dvd_mul hP hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hp0 : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at hP)
  obtain ⟨D,hD⟩ := hl.dvd128.2.2.2
  have hd0 : 0 < D := by
    have : 0 < R := by cases hl <;> decide
    omega
  have hc : Nat.Coprime (2*(D*P)) n := by
    rw [← mul_assoc, ← hD]
    exact (((Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 7).of_dvd_left
      hl.dvd128.2.1).mul_left hpn
  obtain ⟨y,k,hy,hyc,hbad⟩ := avoid hn0 (Nat.mul_pos hd0 hp0) hc hs
  have hy2 : 2*y = R*(P*(1+2*k)) := by rw [hy,hD]; ring
  have hyP : P ∣ 2*y := by rw [hy2]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have ho : ¬ 2 ∣ P*(1+2*k) := Nat.prime_two.not_dvd_mul hP (by omega)
  obtain ⟨g,l,h,hm',he,hr⟩ := (rows crit hm _).mp (hv (↑(2*y : ℕ)))
  have h2 : (2:ℤ) ∣ (↑(2*y : ℕ):ℤ) := by simp
  obtain ⟨hg,hh⟩ := even_row h2 he hr.1
  have hgz : 2*g ∣ (2*y)^2 := by
    have hh' : (↑(2*g : ℕ):ℤ) ∣ (↑(2*y : ℕ):ℤ)^2 := by
      rw [he, Nat.cast_mul,mul_comm (↑(2:ℕ):ℤ)]
      exact mul_dvd_mul (dvd_refl _) (by simpa using hh)
    exact_mod_cast hh'
  have hgn : Nat.Coprime g n :=
    (((Nat.prime_two.coprime_iff_not_dvd.mpr hn).mul_left hyc).pow_left 2).of_dvd_left
      (dvd_trans (dvd_mul_left _ _) hgz)
  have hga : g ∣ A*P :=
    hgn.dvd_of_dvd_mul_right (by rw [← heq, hm']; exact dvd_mul_right _ _)
  have hgt := hl.cap hga hy2 ho hgz
  have hodd : ¬ 2*A ∣ g*l := by
    rw [← hm',heq,mul_assoc,mul_comm 2 A,Nat.mul_dvd_mul_iff_left (by cases hl <;> decide : 0 < A)]
    exact hpn2
  have primeCase (p : ℕ) (hp : p.Prime) (hpo : 2 < p) (hpl : p ∣ l) :
      (p ∣ P ∧ ¬ p ∣ g ∧ (p:ℤ) ∣ (↑(2*y : ℕ):ℤ)) ∨ p ∣ n := by
    have hpa : ¬ p ∣ A := by
      intro h1
      have h2' := hp.dvd_of_dvd_pow (show p ∣ 2^7 from dvd_trans h1 hl.dvd128.1)
      have := Nat.le_of_dvd (by decide : 0 < 2) h2'
      omega
    have hpm : p ∣ A*P*n := by rw [← heq,hm']; exact dvd_mul_of_dvd_right hpl _
    rcases hp.dvd_mul.mp hpm with h1|h1
    · have hpp := (hp.dvd_mul.mp h1).resolve_left hpa
      exact Or.inl ⟨hpp,fun hpg => hu p hp hpp (by rw [hm']; exact mul_dvd_mul hpg hpl),
        Int.natCast_dvd_natCast.mpr (dvd_trans hpp hyP)⟩
    exact Or.inr h1
  have h3n : ¬ 3 ∣ n := fun h => hs 3 Nat.prime_three h (Or.inl rfl)
  rcases hr.2 with ⟨h8,hh'⟩|⟨h3,hh'⟩|⟨h9,_⟩|⟨p,hp,h5,hd,ht⟩
  · exact hl.no_two hodd (Int.natCast_dvd_natCast.mpr ⟨_,hy2⟩) he hg h8 hh'
  · obtain ⟨_,hng,hz⟩ := (primeCase 3 Nat.prime_three (by decide) h3).resolve_right h3n
    exact (bad_used Nat.prime_three (by decide) hng he hz).1 (by simpa using hh')
  · obtain ⟨h3,_,_⟩ := (primeCase 3 Nat.prime_three (by decide) (by omega)).resolve_right h3n
    exact hu 3 Nat.prime_three h3 (by rw [hm']; exact dvd_mul_of_dvd_right h9 _)
  · rcases primeCase p hp (by omega) hd with ⟨_,hng,hz⟩|hd'
    · exact (bad_used hp (by omega) hng he hz).2 h5 ht
    have he' : (p:ℤ) ∣ test (↑(2*y : ℕ)) g := by
      rw [test_eq he]
      exact dvd_mul_of_dvd_right ht _
    obtain ⟨d,rfl⟩ := hg
    rw [mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hgt
    apply hbad p hp hd' d hgt
    have hte : test (↑(2*y : ℕ)) (↑(2*d : ℕ)) = (2:ℤ)^6 * test y d := by
      unfold test
      push_cast
      ring
    rw [hte] at he'
    have hpi := Nat.prime_iff_prime_int.mp hp
    refine (hpi.dvd_mul.mp he').resolve_left fun h6 => ?_
    have hp2 : p ∣ 2 := by exact_mod_cast hpi.dvd_of_dvd_pow h6
    have := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
end OrdinaryQ

namespace OrdinaryQ

theorem Layer.necessary (crit : Criterion) {A R T m : ℕ} (hl : Layer A R T) (hm : 0 < m) (hv : V m)
    (n P : ℕ) (he : m = A*P*n) (hP : ¬ 2 ∣ P) (hn : ¬ 2 ∣ n)
    (hu : ∀ p : ℕ, p.Prime → p ∣ P → ¬ p*p ∣ m) : Win m (T*P) := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    have hh : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Covered (T*P) p := by
      by_contra! hs
      exact hl.stuck crit hm he hP hn hu hs hv
    obtain ⟨p,hp,hpn,hc⟩ := hh
    have hp2 : p ≠ 2 := by rintro rfl; exact hn hpn
    have hpo : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
    have hpt : ¬ p ∣ T := by
      intro h
      have hp' := hp.dvd_of_dvd_pow (show p ∣ 2^7 from dvd_trans h hl.dvd128.2.2.1)
      exact (not_le_of_gt hpo) (Nat.le_of_dvd (by decide : 0 < 2) hp')
    have hf : ¬ p ∣ P := fun h => hu p hp h (by rw [he]; exact mul_dvd_mul (dvd_mul_of_dvd_right h A) hpn)
    have hf' := hp.not_dvd_mul hpt hf
    by_cases hs : p*p ∣ m
    · exact Win.finish hp hpo hf' hc hs
    apply Win.more hp hpo hf' hc (by rw [he]; exact dvd_mul_of_dvd_right hpn _)
    obtain ⟨k,rfl⟩ := hpn
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hpk : k < p*k := by nlinarith
    rw [mul_assoc]
    refine ih k hpk (P*p) (by rw [he]; ring) (Nat.prime_two.not_dvd_mul hP
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm))
      (fun h => hn (dvd_mul_of_dvd_right h _)) ?_
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact hu q hq hd
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
    exact hs

theorem Layer.iff_win (crit : Criterion) {A R T m : ℕ} (hl : Layer A R T) (hm : 0 < m)
    (ha : A ∣ m) (ha' : ¬ 2*A ∣ m) : V m ↔ Win m T := by
  refine ⟨?_,hl.win crit hm ha⟩
  intro hv
  obtain ⟨n,rfl⟩ := ha
  have hn : ¬ 2 ∣ n := fun h => ha' (by rw [mul_comm 2]; exact mul_dvd_mul_left A h)
  simpa using hl.necessary crit hm hv n 1 (by simp) (by decide) hn
    (fun _ hp hd => (hp.not_dvd_one hd).elim)

theorem classify (crit : Criterion) {m : ℕ} (hm : 0 < m) :
    V m ↔ (2 ∣ m ∧ ¬ 16 ∣ m ∧ Win m 1) ∨
      (16 ∣ m ∧ ¬ 32 ∣ m ∧ Win m 4) ∨ (32 ∣ m ∧ ¬ 64 ∣ m ∧ Win m 16) ∨
      (64 ∣ m ∧ ¬ 128 ∣ m ∧ Win m 32) ∨ 128 ∣ m := by
  by_cases h : 128 ∣ m
  · exact iff_of_true (high crit hm h) (by tauto)
  by_cases h6 : 64 ∣ m
  · rw [Layer.a6.iff_win crit hm h6 h]
    grind
  by_cases h5 : 32 ∣ m
  · rw [Layer.a5.iff_win crit hm h5 h6]
    grind
  by_cases h4 : 16 ∣ m
  · rw [Layer.a4.iff_win crit hm h4 h5]
    grind
  by_cases h3 : 8 ∣ m
  · rw [Layer.a3.iff_win crit hm h3 h4]
    grind
  by_cases h2 : 4 ∣ m
  · rw [Layer.a2.iff_win crit hm h2 h3]
    grind
  by_cases h1 : 2 ∣ m
  · rw [Layer.a1.iff_win crit hm h1 h2]
    grind
  exact iff_of_false (fun hv => h1 (odd_fail crit hm hv)) (by tauto)

end OrdinaryQ
