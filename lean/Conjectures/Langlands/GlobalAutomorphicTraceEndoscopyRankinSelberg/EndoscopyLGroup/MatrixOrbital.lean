
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.LatticeTest
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SL2FundamentalLemma

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace MatrixOrbital
open Local Local.RegularElement Matrix LanglandsGroups.EndoscopyLGroup.Tree Finset

variable {F : Type} [Field F] {E : UnramifiedQuad F}
  {q : ℕ} (D : Digits E q) (z : RegularElement E)

def complement : ∀ r, Sphere q r → F × F
  | 0, _ => (0,1)
  | _+1, .inl _ => (0,1)
  | _+1, .inr _ => (-1,0)

theorem adapted (r : ℕ) (p : Sphere q r) :
    (line D r p).1 * (complement (F := F) r p).2 -
      (line D r p).2 * (complement (F := F) r p).1 = (1:F) := by
  cases r with
  | zero => simp [line,complement]
  | succ r =>
    change (Fin (r+1) → Fin q) ⊕ (Fin r → Fin q) at p
    cases p <;> simp [line,complement]

def frame (r : ℕ) (p : Sphere q r) : GLtwo F :=
  GeneralLinearGroup.mkOfDetNeZero
    (lattice (line D r p).1 (line D r p).2 (complement r p).1 (complement r p).2
      (↑(E.pi^r) : F)) (by rw [volume (adapted D r p)];exact (E.pi^r).ne_zero)

theorem frame_parity (r : ℕ) (p : Sphere q r) :
    parity E (frame D r p) = (r : ℤ).negOnePow := by
  have e : GeneralLinearGroup.det (frame D r p) = E.pi^r := Units.ext (volume (adapted D r p))
  rw [parity,e]
  change (E.v (↑(E.pi^r))).negOnePow = _
  rw [← zpow_natCast,E.v_pow]

def cartan (E : UnramifiedQuad F) (m : ℕ) (g : GLtwo F) :=
  bounded E m g.val ∧ ∀ n < m, ¬ bounded E n g.val

theorem threshold (R : IntegralModel z) (m r : ℕ) (p : Sphere q r) :
    bounded E m (z.rep (frame D r p)⁻¹).val ↔ r ≤ z.k+m := by
  have h := inverse (adapted D r p) (E.pi^r).ne_zero
  have h1 : Integral E 1 := Or.inr (le_of_eq E.v_one.symm)
  have h0 : Integral E 0 := Or.inl rfl
  have e : Integral E (complement r p).1 ∧ Integral E (complement r p).2 := by
    cases r with
    | zero => exact ⟨h0,h1⟩
    | succ r =>
      change (Fin (r+1) → Fin q) ⊕ (Fin r → Fin q) at p
      cases p with
      | inl => exact ⟨h0,h1⟩
      | inr => exact ⟨R.neg _ h1,h0⟩
  rw [rep,inv_inv,Units.val_mul,Units.val_mul,GeneralLinearGroup.coe_inv]
  have H : (frame D r p).val⁻¹ = _ := Matrix.inv_eq_left_inv h
  rw [H]
  exact bound_iff z R r m (primitive D _ _) e.1 e.2

theorem double_coset (R : IntegralModel z) (m r : ℕ) (p : Sphere q r) :
    cartan E m (z.rep (frame D r p)⁻¹) ↔ r-z.k = m := by
  simp only [cartan,threshold D z R]
  constructor
  · rintro ⟨a,b⟩
    by_contra h
    exact b (r-z.k) (by omega) (by omega)
  · intro h
    exact ⟨by omega,fun _ h' => by omega⟩

open scoped Classical in
def shellSum (g : GLtwo F) (m r : ℕ) : ℤ :=
  letI := finiteSphere q r
  ∑ p : Sphere q r, if z.rational (frame D r p) g ∧ cartan E m (z.rep (frame D r p)⁻¹)
    then (1 : ℤ) else 0

theorem support (R : IntegralModel z) (g : GLtwo F) (m r : ℕ) (h : z.k+m < r) :
    shellSum D z g m r = 0 := by
  simp [shellSum,double_coset D z R,show r-z.k ≠ m by omega]

def orbitalSum (g : GLtwo F) (m : ℕ) :=
  ∑ r ∈ range (z.k+m+1), shellSum D z g m r

theorem exact_count (R : IntegralModel z) (g : GLtwo F) (c : ℕ)
    (h : ∀ r : ℕ, ((r:ℤ).negOnePow = parity E g ↔ r % 2 = c)) (m : ℕ) :
    orbitalSum D z g m = orbital q z.k m c := by
  apply sum_congr rfl
  intro r _
  simp only [shellSum,classification,frame_parity,h,double_coset D z R]
  split <;> simp_all [size]

theorem even (R : IntegralModel z) (m : ℕ) : orbitalSum D z 1 m = orbital q z.k m 0 := by
  apply exact_count D z R
  intro r
  rw [show parity E 1 = 1 by simp [parity], Int.negOnePow_eq_one_iff,Int.even_iff]
  omega

theorem odd (R : IntegralModel z) (m : ℕ) : orbitalSum D z (other E) m = orbital q z.k m 1 := by
  apply exact_count D z R
  intro r
  rw [other_parity, Int.negOnePow_eq_neg_one_iff,Int.odd_iff]
  omega

theorem stable_count (R : IntegralModel z) (m : ℕ) :
    orbitalSum D z 1 m + orbitalSum D z (other E) m = stable q z.k m := by
  rw [even D z R,odd D z R]
  rfl

theorem transfer (R : IntegralModel z) (hq : 1 < q) (m : ℕ) :
    RankOne.delta q z.k * ((orbitalSum D z 1 m : ℂ) - orbitalSum D z (other E) m) =
      RankOne.transfer (RankOne.basis q m) := by
  rw [even D z R,odd D z R,← Int.cast_sub]
  exact RankOne.fundamental_lemma hq z.k m

end MatrixOrbital

end LanglandsGroups.EndoscopyLGroup
