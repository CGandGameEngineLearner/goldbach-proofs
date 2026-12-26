import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterTrichotomy.AlgPR

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy

def signed (neg : Bool) (t : ℤ) : ℤ := if neg then -t else t

section PR
open Primrec SFB.PR
variable {α : Type} [Primcodable α]
lemma pr_signed {n : α → Bool} {t : α → ℤ} (hn : Primrec n) (ht : Primrec t) :
    Primrec fun a => signed (n a) (t a) := by
  have h : Primrec fun a => -t a := by simpa using SFB.PR.sub (const (0:ℤ)) ht
  exact Primrec.ite (Primrec.eq.comp hn (const true)) h ht

end PR

lemma pair_same {i j : I} (hij : j ≠ i) (D : Data) (u v : Word) (T : Z) :
    duo D T (i::u) (i::v) j = duo D T u v j :=
  Prod.ext (E.other (env D T.1) u hij) (E.other (env D T.2) v hij)

lemma pair_turn (i : I) (D : Data) (u v : Word) (T : Z) :
    duo D T (i::u) (i::v) i =
      pe T D.K * (duo D T u v (i+1) * duo D T u v (i+2)) + pe T (linP D i) - duo D T u v i := by
  obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i : I, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2) i
  exact Prod.ext (eq_sub_of_add_eq (roots h1 h2 h3 D T.1 u).1)
    (eq_sub_of_add_eq (roots h1 h2 h3 D T.2 v).1)

def baseQuad (d : Args) (n : ℕ) : Quad n :=
  ⟨d,1,0,by change (0:ℤ) < 1;decide,by change (0:ℤ) < 1;decide,
    by rw [add_zero];exact Cost.one _ _,by rw [mul_zero];exact Cost.zero _ _⟩

lemma two_var_ok {t z x y : ℤ} {m : ℕ} (ht : (m:ℤ) < t) (hz : (m:ℤ) < z)
    (hx : t^(m+1) < x) (hy : z^(m+1) < y) :
    (Args.mk (t,z) (x,y) (x^(2*m+2),y^(2*m+2))).Ok m := by
  have ht' : 0 < t := by omega
  have hz' : 0 < z := by omega
  have hx' : 0 < x := lt_trans (by positivity) hx
  have hy' : 0 < y := lt_trans (by positivity) hy
  refine ⟨ht,hz,hx',by positivity,hy',by positivity,?_⟩
  intro a b hab hp
  by_cases hb : b = 0
  · subst b
    simp only [Apart,pow_zero,one_mul]
    exact Or.inr ⟨hx.trans_le (le_self_pow₀ (by omega) (by omega)),
      hy.trans_le (le_self_pow₀ (by omega) (by omega))⟩
  have h : a+1 ≤ (2*m+2)*b := (show a+1 ≤ 2*m+2 by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have aux {u v : ℤ} (hu : 0 < u) (hv : v^(m+1) < u) :
      u^a * v^(m+1) < (u^(2*m+2))^b := by
    rw [← pow_mul]
    exact (mul_lt_mul_of_pos_left hv (by positivity : 0 < u^a)).trans_le
      (by rw [← pow_succ];exact pow_le_pow_right₀ (by omega) h)
  exact Or.inl ⟨aux hx' hx,aux hy' hy⟩

lemma alt_big {t : ℤ} {F : E} {J : ℕ} (hf : F.Fit t J) {i j : I} {q m : ℕ}
    {u : Word} (hq : m+2 ≤ q) (hr : Reduced (j :: (alt i j (q-1) ++ u))) :
    t^(m+1) < F.v (j :: (alt i j (q-1) ++ u)) j := by
  have h := ((hf.1.inv hr).2 j _ rfl).2.2
  have ht := hf.2.1
  have hl : m+1 < (j :: (alt i j (q-1) ++ u)).length := by simp [alt_length];omega
  exact (pow_lt_pow_right₀ (by omega : 1 < t) hl).trans_le
    ((pow_le_pow_left₀ (by omega) hf.2.2.1 _).trans h)

end
end SFD
