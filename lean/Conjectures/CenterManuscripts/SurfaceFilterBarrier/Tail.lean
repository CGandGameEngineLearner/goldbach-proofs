import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Digit

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap Polynomial
namespace Setup
variable {W : ℕ → Prop} (S : Setup W) {b e : ℕ} {t : ℤ} {w : Word} {p : Pt} {L : Tests}

def J := 1+(1+2*(2*S.A))*S.D.K.natDegree
def m (b e : ℕ) (L : Tests) := height S.X S.C S.A b e L
def h (b e : ℕ) (L : Tests) := 2*S.m b e L+1
def B (b e : ℕ) (L : Tests) := thick S.J (S.m b e L)
def start (b e : ℕ) (L : Tests) :=
  S.m b e L + 2 + (2*cB S.D.K).natAbs + (b+S.C*(1+e)^S.A)
def group (b e : ℕ) (L : Tests) (t : ℕ) := period S.X (S.T b e t) (modulus L)
lemma start_m {t : ℕ} (ht : S.start b e L ≤ t) : (S.m b e L:ℤ) < t := by unfold start at ht;omega
lemma fit {t : ℕ} (ht : S.start b e L ≤ t) : (env S.D (S.T b e t)).Fit t S.J := by
  unfold start at ht
  have ht2 : (2:ℤ) ≤ t := by omega
  have ht' : (1:ℤ) ≤ t := by omega
  have h1 : (1:ℤ)+(e:ℤ)+(t:ℤ)^2 ≥ t := by nlinarith [Int.natCast_nonneg e]
  have hu := (S.size b e t).T2
  refine ⟨S.env_good _ _ _,ht2,?_,?_⟩
  · have h2 := (S.size b e t).Ks
    rw [← Ks_eq] at h2
    apply le_trans _ h2
    have hc : (1:ℤ) ≤ S.C := by have := S.t2;have := S.leC;omega
    unfold T Tv
    exact h1.trans ((le_self_pow₀ (ht'.trans h1) (by unfold A;omega : S.A ≠ 0)).trans
      ((le_mul_of_one_le_left (by positivity) hc).trans (le_add_of_nonneg_left (by positivity))))
  · have h2 : (b:ℤ)+S.C*(1+(e:ℤ))^S.A ≤ t := by
      exact_mod_cast (by omega : b+S.C*(1+e)^S.A ≤ t)
    have h3 : (t:ℤ)+1 ≤ (t:ℤ)^2 := by nlinarith
    have h4 : S.T b e t ≤ (t:ℤ)^(1+2*(2*S.A)) := by
      rw [pow_add,pow_one,pow_mul]
      exact (Tv_le _ _ _ _ _).trans (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h3 _) (by positivity) (by positivity))
    change 2 * S.D.K.eval (S.T b e t) ≤ (t:ℤ)^S.J
    have hk := (le_abs_self _).trans (abs_eval_le S.D.K (S.T b e t) (by omega))
    apply le_trans (mul_le_mul_of_nonneg_left hk (by decide : (0:ℤ) ≤ 2))
    rw [← mul_assoc,J,pow_add,pow_one,pow_mul]
    exact mul_le_mul (by omega) (pow_le_pow_left₀ (by omega) h4 _) (by positivity) (by positivity)

lemma via {i : I} {a u v : Word} {t z : ℕ} {q : Pt}
    (ht : S.start b e L ≤ t) (hz : S.start b e L ≤ z)
    (ha : a.length = 2*S.m b e L)
    (hu : Tall (S.B b e L) u) (hv : Tall (S.B b e L) v)
    (hr : Reduced (i::(a++u))) (hr' : Reduced (i::(a++v)))
    (hp : link S.X (S.T b e t) e (i::(a++u)) p)
    (hq : link S.X (S.T b e z) e (i::(a++v)) q)
    (htz : (t:ℤ) ≡ z [ZMOD modulus L]) (hpq : ∀ j, p j ≡ q j [ZMOD modulus L]) :
    test L (extend t p) → test L (extend z q) := by
  obtain ⟨j,k,hij,hik,hjk⟩ := (by decide : ∀ i : I, ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) i
  refine (transfer (m:=S.m b e L) (X:=S.X) (C:=S.C) (A:=S.A) (b:=b) (e:=e) rfl
    hij hik hjk (S.start_m ht) (S.start_m hz) (S.size _ _ _) (S.size _ _ _)
    (S.fit ht) (S.fit hz) ha.ge hu hv hr hr' hp hq ?_).mp
  intro r
  fin_cases r
  · exact htz
  · exact hpq 0
  · exact hpq 1
  · exact hpq 2

def pass (b e : ℕ) (L : Tests) (t : ℕ) (w : Word) :=
  Reduced w ∧ Tall (S.B b e L) (w.drop (S.h b e L)) ∧
  S.valid e (S.T b e t) w ∧ test L (extend t (point S.X (S.T b e t) e w))

lemma restore {t : ℕ} (ht : S.start b e L ≤ t)
    (hw : S.pass b e L t w) (x : Word) :
    ∃ y c : Word, S.pass b e L t y ∧ c.length ≤ S.h b e L + span (S.B b e L) (S.group b e L t) ∧
      y.length ≤ S.h b e L + span (S.B b e L) (S.group b e L t) + x.length ∧
      orbAt S.D y (S.T b e t) = orbAt S.D (c++x) (S.T b e t) := by
  obtain ⟨hr,hu,hp,htest⟩ := hw
  obtain ⟨i,a,v,rfl,ha,hv⟩ := tall_cut hu
  let F := env S.D (S.T b e t)
  let M := S.group b e L t
  have : NeZero M := ⟨(period_pos (S.size b e t) (modulus_pos L)).ne'⟩
  have hr0 : Reduced (i::a) := (reduced_iff_chain _).mpr
    ((reduced_iff_chain ((i::a)++v)).mp hr).left_of_append
  obtain ⟨u,c,hr',hu',hc,hl,he,hmod⟩ := correct (M:=M) F (i::a) v x hr0 (S.B b e L)
  have hm : modPt M (F.v ((i::a)++u)) = modPt M (F.v ((i::a)++v)) := by rw [E.mod_app,E.mod_app,hmod]
  obtain ⟨q,hq,hc'⟩ := link.move hp (S.size b e t) hm
  have hh : (i::a).length = S.h b e L := by simp [ha,h]
  refine ⟨(i::a)++u,(i::a)++c,⟨hr',?_,?_,?_⟩,?_,?_,?_⟩
  · rw [← hh,List.drop_left];exact hu'
  · unfold valid; rw [hq.eq (S.size _ _ _)]; exact hq
  · rw [hq.eq (S.size _ _ _)]
    exact S.via ht ht ha hv hu' hr hr' hp hq (Int.ModEq.refl _) hc' htest
  · rw [List.length_append,hh];exact Nat.add_le_add_left hc _
  · rw [List.length_append,hh,add_assoc];exact Nat.add_le_add_left hl _
  · change F.v _ = F.v _
    rw [List.append_assoc,E.app,E.app F (i::a) (c++x),E.app,he]

lemma pass_lower {t : ℕ} (ht : S.start b e L ≤ t) (hw : S.pass b e L t w) :
    ¬ sparse (S.ok b e L t) := by
  apply lower (e:=e) (S.size b e t) (S.env_good b e t) _
    (S.h b e L + span (S.B b e L) (S.group b e L t))
  intro x _
  obtain ⟨y,c,⟨-, -,hy,hq⟩,hc,-,he⟩ := S.restore ht hw x
  refine ⟨⟨c,hc⟩,_,⟨link.ev hy,hq⟩,?_⟩
  change link _ _ _ (c++x) _
  unfold link;rw [← he];exact hy

end Setup

end
end SFB

